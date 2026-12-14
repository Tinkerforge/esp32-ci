#!/usr/bin/env -S uv run --script
#
# /// script
# requires-python = ">=3.12"
# dependencies = [
#     "flask",
#     "Flask-Compress",
#     "GitPython",
#     "tinkerforge_util >= 1.7.0",
#     "ansi2html",
#     "junit2html"
# ]
# ///

"""
Install instructions (assuming Debian >= 13.6)
- install git, curl, uv, 7z
- create ci user
- create 'workspace' directory in /home/ci
- clone gits into the workspace (use ssh to clone!)
  - at least esp32-ci and esp32-firmware
- create a config.jsonc in the workspace (see class Config)
- run esp32-ci.py --workspace /path/to/workspace
  or copy esp32-ci.service to /etc/systemd/system and run
  systemctl daemon-reload && systemctl enable esp32-ci.service

- on each testbox
    - if ESP is warp2-AbCd, set Pi's hostname to warp2-AbCd-pi
    - set password to the one in vaultwarden
    - install raspbian lite 64 bit
    - sudo apt update && sudo apt upgrade
    - install uv
    - install brickd
    - install docker in rootless mode (required for some remote_access tests)
    - install libsodium23 (required for some remote_access tests)
- for each testbox
    - make sure this machine can ssh into the testbox (ssh-copy-id pi@testbox-host)
- if testbox for environment with secure boot and flash encryption:
    - add _ci.overrides.ini in workspace, symlink into esp32-firmware/software
    - add entry such as
        [env:warp4]
        board_build.partitions = default_16MB_encrypted.csv
        custom_fast_flash = off
        upload_protocol = custom
        upload_command = esptool --port $UPLOAD_PORT --baud $UPLOAD_SPEED write-flash 0x1000 build_latest/warp4*_esptool_secure_*.bin
        # Expected format of the custom_secure_boot setting: "<UID/name>,<efuses block3>,<factory MAC>,<optional non-derived flash encryption key (efuses block1)>"
        # Example:
        custom_secure_boot = "8555,0000123456789abcdef0123456789abcdef012345678ab00cdef012345678900,a8:03:2a:12:34:56"
    - non-derived flash encryption is is necessary if esp32/secure_device was called with "deterministic": false while provisioning the ESP. This is the common case!
"""

"""
TODO
- esp-idf-size abs + diff https://docs.espressif.com/projects/esp-idf/en/v5.2/esp32/api-guides/performance/size.html#comparing-two-binaries
    -> per commit would be nice but slow
- local commits are not dropped

"""

import argparse
from collections import deque
from dataclasses import dataclass, asdict, KW_ONLY, field
from datetime import datetime, timedelta
from email.message import EmailMessage
from email.policy import SMTP
import itertools
import json
import os
from pathlib import Path
from queue import Queue, Empty
import re
import subprocess
import smtplib
import sys
from textwrap import dedent, indent
import time
import threading
import typing
import io
import traceback
from tempfile import NamedTemporaryFile, TemporaryDirectory
import signal
from fnmatch import fnmatch
import socket
import random
import shutil

from flask import Flask, Response, redirect, request
from flask_compress import Compress
import git
import tinkerforge_util as tfutil
from ansi2html import Ansi2HTMLConverter
from junit2htmlreport.matrix import TextReportMatrix, HtmlReportMatrix
from junit2htmlreport.case_result import CaseResult

REPO_NAME = 'esp32-ci'


def flatten(list_of_lists):
    return sum(list_of_lists, [])


def read_jsonc(path: Path):
    # Matches /* */ and // comments
    return json.loads(re.sub(r"/\*.*?\*/|//[^\n]*", "", path.read_text(), flags=re.DOTALL))


@dataclass
class CIState:
    next_task_number: int = 1
    next_build_number: int = 1

    @staticmethod
    def read(workspace_dir: Path):
        f = workspace_dir / "ci_state.json"
        if f.exists():
            return CIState(**json.loads(f.read_text()))
        return CIState()

    def write(self, workspace_dir: Path):
        f = workspace_dir / "ci_state.json"
        f.write_text(json.dumps(asdict(self)))


@dataclass
class Config:
    # Fall-back mail address to send mails to when something breaks
    maintainer_mail: str = ""

    # Mails are only sent to those domains
    # Used to not send mails to somebody when accepting pull-requests
    mail_domain_allowlist: list[str] = field(default_factory=list)

    # Hostnames of the ESPs in testboxes
    # We assume that for the ESP 'warp-AbCd',
    # the corresponding RPI has the hostname 'warp-AbCd-pi',
    # the username 'pi' and the machine that this script runs on
    # has ssh keys configured to connect to warp-AbCd-pi.
    testboxes: list[str] = field(default_factory=list)

    # Map of ESP host prefixes to pio environments.
    # By default, we do a prefix-match with the host's [A-Za-z0-9] prefix
    # to the same prefix of the environment to know which firmwares can be flashed on which device.
    # For example the ESP 'warp-AbCd' will be considered for the environments
    # 'warp', 'warp_with_ocpp' and 'warp_signed', but not 'warp2', 'warp2_signed' or 'esp32'
    # To reduce the amount of hardware required, add overrides here:
    # For example if "env_prefix_overrides" is {"esp32": "warp", "esp32_ethernet": "warp2"}
    # will consider the ESP 'warp-AbCd' as a valid target to flash a firmware built from the "esp32_signed" environment.
    env_prefix_overrides: dict[str, str] = field(default_factory=dict)

    smtp_server: str = ""
    smtp_user: str = ""
    smtp_pass: str = ""

    # If true, does not send mails but writes .eml files to /tmp/
    smtp_debug: bool = True

    # How many tasks are allowed to run in parallel
    task_processors: int = field(default_factory=os.cpu_count)

    @staticmethod
    def read(workspace_dir: Path):
        f = workspace_dir / "config.jsonc"
        if f.exists():
            return Config(**read_jsonc(f))
        return Config()


@dataclass
class Environment:
    # Name of the pio environment
    name: str
    # Keep artifacts
    artifacts: bool
    # Build nightly firmware (i.e. with debug module)
    nightly: bool
    # Pass "-e name" to pio
    # Set to false to build default environment
    pass_env: bool
    # Path to run pio in
    working_dir: Path


@dataclass
class Testbox:
    esp_host: str
    type_: str = field(init=False)
    pi_host: str = field(init=False)
    pi_user: str = 'pi'

    def __post_init__(self):
        self.type_ = self.esp_host.split("-")[0]

        if "." in self.esp_host:
            esp_hostname, rest = self.esp_host.split(".", maxsplit=1)
            rest = '.' + rest
        else:
            esp_hostname, rest = self.esp_host, ""

        self.pi_host = f'{esp_hostname}-pi{rest}'


@dataclass
class Resources:
    testboxes: list[Testbox]

    compiler: int = 1

    all_testbox_types: list[str] = field(init=False)

    def __post_init__(self):
        self.all_testbox_types = [t.type_ for t in self.testboxes]


def pretty_timedelta(td):
    if td.days >= 0:
        return str(td)
    return f'-({-td!s})'


def make_fs_safe(name):
    return ''.join([c if (c.lower() >= 'a' and c.lower() <= 'z') or (c >= '0' and c <= '9') else '-' for c in name])


TaskState = typing.Literal[
    'enqueued',  # default state before task.start() was called
    'running',   # set when task.start() is called
    'finished', 'skipped',  # both count as success
    'timed_out', 'failed', 'aborted'  # all count als failure
]

FINAL_TASK_STATES: list[TaskState] = ['finished', 'timed_out', 'failed', 'aborted', 'skipped']


@dataclass(eq=False)
class SerializedTask:
    _: KW_ONLY

    serialized_type: str
    task_type: str

    task_number: int
    build_number: int

    completed_timestamp: float

    state: TaskState

    mail_recipients: list[str]
    mail_subject: str
    mail_body_mail: str
    mail_body_summary: str
    mail_body_details: str
    mail_attachments: dict[str, str]

    def __eq__(self, other):
        return isinstance(other, SerializedTask) and self.task_number == other.task_number

    def __hash__(self):
        return self.task_number

    def mail_body(self, mode: str) -> (str, (str, str), str):
        return getattr(self, 'mail_body_' + mode)


@dataclass(eq=False)
class Task:
    # Back-reference to Main, use to get workspace, task_queue, etc
    m: 'Main'

    _: KW_ONLY

    name: str
    group_name: str = ""

    task_number: int = field(init=False)

    # build that this task is associated to
    build_number: int | None = None

    # Set to false if this task can't be aborted
    abortable: bool = True

    remove_when_skipped: bool = False

    # in seconds. Set to -1 to run without timeout
    timeout: float

    _then: typing.Callable[[typing.Self], typing.Self | list[typing.Self]] = None
    _finally: typing.Callable[[typing.Self], typing.Self | list[typing.Self]] = None

    # head SHA of each managed repo at the time the task was created
    # Initialized in __post_init__. TODO: can we call get_repo_heads as the default factory?
    repo_heads: dict = field(default_factory=dict, init=False)

    __on_state_changed_fns: list[typing.Callable[[typing.Self, TaskState, TaskState], None]] = field(default_factory=list)
    __on_started_fns: list[typing.Callable[[typing.Self], None]] = field(default_factory=list)
    __on_done_fns: list[typing.Callable[[typing.Self], TaskState | None]] = field(default_factory=list)

    # Set when start is called
    start_timestamp: float = None
    start_datetime: datetime = None

    # Set when tick returns != 'running' or when aborted
    end_timestamp: float = None
    end_datetime: datetime = None

    state: TaskState = 'enqueued'
    _log: io.StringIO = field(default_factory=io.StringIO)

    __post_init_called: bool = False

    def __post_init__(self):
        self.repo_heads = self.get_repo_heads()
        self.task_number = self.m.next_task_number()

        self.__post_init_called = True

    def __eq__(self, other):
        return isinstance(other, Task) and self.task_number == other.task_number

    def __hash__(self):
        return self.task_number

    # Called just before this task's tick function will return 'finished' for the first time.
    # This task is passed as parameter as if then is a member function.
    # Return a task or list of tasks to run after this task is finished.
    def then(self, fn: typing.Callable[[typing.Self], typing.Self | list[typing.Self]]) -> typing.Self:
        self._then = fn
        return self

    # Called just before this task's tick function will return something else than 'running' for the first time.
    # This task is passed as parameter as if then is a member function.
    # Return a task or list of tasks to run after this task is done.
    # If tick returned 'finished' and 'then' was called on this task, the then-tasks are created first
    # and finally_ is called on them.
    # In other words: A task with then-tasks does not execute finally-tasks if it finishes, the finally-tasks are
    # pushed to the then-tasks instead.
    # A task without then-tasks or one that did not finish successfully, will execute finally-tasks.
    def finally_(self, fn: typing.Callable[[typing.Self], typing.Self | list[typing.Self]]) -> typing.Self:
        self._finally = fn
        return self

    @staticmethod
    def __verify_state(x):
        if x not in typing.get_args(TaskState):
            raise Exception(f"Unknown state {repr(x)}")
        return x

    def start_datestr(self) -> str:
        return self.start_datetime.isoformat(" ") if self.start_datetime is not None else ""

    def end_datestr(self) -> str:
        return self.end_datetime.isoformat(" ") if self.end_timestamp is not None else ""

    def duration(self) -> str:
        if self.start_timestamp is None:
            return ''

        if self.state == 'running':
            end = time.monotonic()
        elif self.end_timestamp is None:
            return ''
        else:
            end = self.end_timestamp

        return pretty_timedelta(timedelta(seconds=int(end - self.start_timestamp)))

    def took(self) -> str:
        if self.state == 'enqueued':
            return ''

        return f'{self.start_datestr()} {self.duration()}'

    def __set_state(self, new_state: TaskState):
        if new_state == self.state:
            return

        old_state = self.state
        self.state = new_state

        for fn in self.__on_state_changed_fns:
            fn(self, old_state, new_state)

        if old_state == 'enqueued' and new_state == 'running':
            for fn in self.__on_started_fns:
                fn(self, self.m.resources)
            return

        if old_state != 'running':
            return

        self.end_timestamp = time.monotonic()
        self.end_datetime = datetime.now().replace(microsecond=0)

        for fn in self.__on_done_fns:
            new_state = fn(self, self.m.resources)

            if new_state is not None:
                self.state = self.__verify_state(new_state)
                if new_state != 'finished':
                    break

        new_tasks = []

        # then-tasks are only enqueued when this task succeeded
        if self._then is not None and self.state == 'finished':
            try:
                new_tasks = self._then(self)
            except Exception:
                self.log(datetime.now().isoformat(sep=' '), "Failed to create continuation tasks (by calling self._then):\n", traceback.format_exc())
                self.state = 'failed'

            if isinstance(new_tasks, Task):
                new_tasks = [new_tasks]

        # finally-tasks are either chained to the then tasks created above,
        # or are enqueued now if this task failed or there are no then-tasks
        if self._finally is not None:
            if len(new_tasks) > 0:
                for t in new_tasks:
                    if t._finally is not None:
                        raise Exception("More than one finally not supported yet!")
                    t.finally_(self._finally)
            else:
                try:
                    new_tasks = self._finally(self)
                except Exception:
                    self.log(datetime.now().isoformat(sep=' '), "Failed to create continuation tasks (by calling self._finally):\n", traceback.format_exc())
                    self.state = 'failed'

                if isinstance(new_tasks, Task):
                    new_tasks = [new_tasks]

        for t in new_tasks:
            self.m.enqueue(t)

    def can_start(self, resources: Resources) -> bool:
        if not self.__post_init_called:
            self.log("Task.__post_init__ was not called. Was this function overwritten without a super().__post_init__() call?")
            self.__set_state('failed')
            return True

        return self._can_start(resources)

    def start(self):
        new_state = self.state

        if self.state == 'enqueued':
            self.start_timestamp = time.monotonic()
            self.start_datetime = datetime.now().replace(microsecond=0)
            try:
                new_state = self.__verify_state(self._start())
            except Exception:
                self.log(datetime.now().isoformat(sep=' '), "Failed to start task:\n", traceback.format_exc())
                new_state = 'failed'

        self.__set_state(new_state)
        return self.state

    def abort(self, timed_out: bool = False):
        if not self.abortable:
            return self.state

        new_state = self.state

        if self.state == 'running':
            try:
                new_state = self.__verify_state(self._abort())
            except Exception:
                self.log(datetime.now().isoformat(sep=' '), "Failed to abort task:\n", traceback.format_exc())
                new_state = 'failed'
        elif self.state == 'enqueued':
            new_state = 'aborted'

        if new_state == 'aborted' and timed_out:
            new_state = 'timed_out'

        self.__set_state(new_state)
        return self.state

    def tick(self):
        new_state = self.state

        if self.state == 'running':
            if self.timeout > -1 and time.monotonic() - self.start_timestamp > self.timeout:
                self.log(f"{datetime.now().isoformat()} Task timed out; aborting")
                return self.abort(timed_out=True)

            try:
                new_state = self.__verify_state(self._tick())
            except Exception:
                self.log(datetime.now().isoformat(sep=' '), "Failed to tick task:\n", traceback.format_exc())
                new_state = 'failed'

        self.__set_state(new_state)
        return self.state

    def log(self, *args, **kwargs):
        print(*args, **kwargs, file=self._log)

    def get_repo_heads(self):
        result = {}
        for d in self.m.workspace_dir.iterdir():
            if not d.is_dir():
                continue

            if not (d / ".git").is_dir():
                continue

            result[str(d)] = git.Repo(d).head.object.hexsha
        return result

    # Implement/override these methods when writing a task

    # Will only be called when state is 'enqueued' and self._can_start() returned True.
    # Return 'running' when start succeeded.
    # Return something else when not.
    def _start(self) -> TaskState:
        return 'running'

    # Will only be called when state is 'running'.
    # Return 'aborted' when abort succedded.
    # Return something else when not.
    def _abort(self) -> TaskState:
        return 'aborted'

    # Will only be called when state is 'running'.
    # Return 'running' when not done.
    # Return something else when done.
    def _tick(self):
        return 'finished'

    # Called after every self.state change
    def on_state_changed(self, fn: typing.Callable[[typing.Self, TaskState, TaskState], None]):
        self.__on_state_changed_fns.append(fn)

    # Called after self.state transitioned from 'enqueued' to 'running'.
    # Acquire resources here.
    # This is not called if _start returned something else than 'running', i.e. when the start failed.
    def on_started(self, fn: typing.Callable[[typing.Self, Resources], None]):
        self.__on_started_fns.append(fn)

    # Called after self.state transitioned from 'running' to some other state
    # Release resources here.
    # This is not called if _start returned something else than 'running', i.e. when the start failed.
    # Return new state for example if post-processing fails. Return None (= omit return) to leave state as-is.
    def on_done(self, fn: typing.Callable[[typing.Self, Resources], TaskState | None]):
        self.__on_done_fns.append(fn)

    # BEGIN RESOURCE MANAGEMENT

    # Return true if all resources to start are available.
    # Don't acquire them yet!
    def _can_start(self, resources: Resources):
        return True

    # END RESOURCE MANAGEMENT

    def mail_subject(self):
        if len(self.group_name) > 0:
            return f'{self.name} for {self.group_name}'

        return self.name

    def _build_number_html(self):
        if self.build_number != None:
            return f'Build <a href="http://{self.m.get_fqdn()}/#build-{self.build_number}">#{self.build_number}</a>'

        return 'Build #?'

    def _mail_body_html_summary_title(self):
        return dedent(f"""\
            <span class="task-title">
                <b style="width: 200px">{self.name + (":" if len(self.group_name) > 0 else "")}</b>
                <b style="width: 250px">{self.group_name}</b>
                {self._state_html("width: 100px;")}
                <span style="width: 250px">{self.took()}</span>
                Task <a href="http://{self.m.get_fqdn()}/task-{self.task_number}">#{self.task_number}</a>&nbsp;&nbsp;
                {self._build_number_html()}
            </span>
        """)

    def _mail_body_html_details_title(self):
        took = self.took()

        if len(took) > 0:
            took = f'<span>{took}</span>&nbsp;&nbsp;'

        return dedent(f"""\
            <span class="task-title">
                <b>{self.name + ((": " + self.group_name) if len(self.group_name) > 0 else "")}</b>&nbsp;&nbsp;
                {self._state_html("")}&nbsp;&nbsp;
                {took}
                Task <a href="http://{self.m.get_fqdn()}/#task-{self.task_number}">#{self.task_number}</a>&nbsp;&nbsp;
                {self._build_number_html()}
            </span>
        """)

    def _mail_body_html_summary(self, content: str = '', details_open: bool = False):
        if len(content) == 0:
            return dedent(f"""\
                <div class="task task-state-{self.state}" id="task-{self.task_number}">
                    <div class="task-summary">{self._mail_body_html_summary_title()}</div>
                </div>
            """)

        return dedent(f"""\
            <div class="task task-state-{self.state}" id="task-{self.task_number}">
                <details class="task-summary"{" open" if details_open else ""}>
                    <summary>{self._mail_body_html_summary_title()}</summary>
                    <span id="task-{self.task_number}"></span>
                    <div class="task-summary-content">{content}</div>
                </details>
            </div>
        """)

    def _mail_body_html_details(self, content: str = ''):
        return dedent(f"""\
            <div class="task task-state-{self.state}">
                <div class="task-details">{self._mail_body_html_details_title()}</div>
                <div class="task-details-content">{content}</div>
            </div>
        """)

    def _mail_body_html(self, mode: str, content: str = '', details_open: bool = False):
        match mode:
            case 'mail':
                html = self._mail_body_html_summary('')
            case 'summary':
                html = self._mail_body_html_summary(content, details_open=details_open)
            case 'details':
                html = self._mail_body_html_details(content)
            case _:
                print('_mail_body_html', mode)

        return html

    # Return plain text and HTML version
    def mail_body(self, mode: str) -> (str, (str, str), str):
        plain = f"{self.name + ((" for " + self.group_name) if len(self.group_name) > 0 else "")} {self.state} {self.took()} Task #{self.task_number} Build #{self.build_number if self.build_number != None else "?"}"

        if self._log.tell() == 0 or (mode in ['mail', 'summary'] and self.state in ['enqueued', 'running', 'finished']):
            content = ''
        else:
            content = f'<pre class="task-log">{self._log.getvalue().rstrip()}</pre>'

        html = self._mail_body_html(mode, content)

        return plain, ('', ''), html

    def mail_attachments(self) -> dict[str, str]:
        full_name = self.name + ((" for " + self.group_name) if len(self.group_name) > 0 else "")

        return {f"{self.task_number}-{make_fs_safe(full_name)}-log.txt": self._log.getvalue()}

    def mail_recipients(self) -> list[str]:
        if self.state in ['timed_out', 'failed']:
            return [self.m.config.maintainer_mail]

        return []

    def __str__(self):
        align = max(len(x) for x in typing.get_args(TaskState))
        return f"{self.state:>{align}} {self.task_number} {self.build_number} {type(self).__name__}"

    def _state_html(self, style: str):
        match self.state:
            case 'enqueued' | 'running' | 'skipped':
                return f'<span style="{style}color:dimgray">{self.state}</span>'
            case 'finished':
                return f'<span style="{style}color:green">{self.state}</span>'
            case 'timed_out' | 'failed':
                return f'<span style="{style}color:red">{self.state.replace("_", " ")}</span>'
            case 'aborted':
                return f'<span style="{style}color:darkorange">{self.state}</span>'

    def serialize(self, completed_timestamp, serialized_type=SerializedTask, **kwargs):
        if self.state in ['enqueued', 'running']:
            raise Exception(f'Cannot serialize task in incomplete state: {self.state}')

        return serialized_type(serialized_type=serialized_type.__name__,
                               task_type=self.__class__.__name__,
                               task_number=self.task_number,
                               build_number=self.build_number,
                               completed_timestamp=completed_timestamp,
                               state=self.state,
                               mail_recipients=self.mail_recipients(),
                               mail_subject=self.mail_subject(),
                               mail_body_mail=self.mail_body('mail'),
                               mail_body_summary=self.mail_body('summary'),
                               mail_body_details=self.mail_body('details'),
                               mail_attachments=self.mail_attachments(),
                               **kwargs)


@dataclass(eq=False)
class RunProcess(Task):
    _: KW_ONLY

    name: str = "Run process"

    working_dir: Path
    cmd: str | list[str]
    env_vars: dict[str, str] = field(default_factory=lambda: os.environ)
    redirect_stderr_to_stdout: bool = True
    popen_args: dict = field(default_factory=dict)

    proc: subprocess.Popen = None
    stdout: bytes | str = bytes()
    stderr: bytes | str = bytes()

    def __post_init__(self):
        super().__post_init__()

        self.on_done(lambda self, resources: self._log_output())

    def _start(self):
        with tfutil.ChangedDirectory(self.working_dir):
            self.log(f"{datetime.now().isoformat()} Starting {self.name}{(" for " + self.group_name) if len(self.group_name) > 0 else ""} ({self.cmd if isinstance(self.cmd, str) else ' '.join(self.cmd)}) in {self.working_dir.resolve(strict=True)}")

            os_environ_set = set(os.environ.items())
            env_set = set(self.env_vars.items())
            added = env_set - os_environ_set
            removed = os_environ_set - env_set
            if len(added) != 0:
                self.log(f"Environment variables added {added}")
            if len(removed) != 0:
                self.log(f"Environment variables removed {removed}")

            self.proc = subprocess.Popen(self.cmd,
                                         env=self.env_vars,
                                         stdout=subprocess.PIPE,
                                         stderr=subprocess.STDOUT if self.redirect_stderr_to_stdout else subprocess.PIPE,
                                         start_new_session=True,
                                         **self.popen_args)

            os.set_blocking(self.proc.stdout.fileno(), False)
            if not self.redirect_stderr_to_stdout:
                os.set_blocking(self.proc.stderr.fileno(), False)

        return 'running'

    def _kill_pg(self):
        if self.proc.returncode is not None:
            return

        os.killpg(os.getpgid(self.proc.pid), signal.SIGTERM)

        start = time.monotonic()
        while self.proc.returncode is None and (time.monotonic() - start) < 1:
            self._communicate()
            time.sleep(0.1)

        os.killpg(os.getpgid(self.proc.pid), signal.SIGKILL)
        self._communicate()

    def _tick(self):
        self._communicate()

        if self.proc.returncode is None:
            # process still running
            try:
                self.proc.wait(timeout=0.1)
            except subprocess.TimeoutExpired:
                pass

            return 'running'

        # process done
        return 'finished' if self.proc.returncode == 0 else 'failed'

    def _abort(self):
        self._kill_pg()

        return 'aborted'

    def _log_output(self):
        if self.redirect_stderr_to_stdout:
            self.log("=========== Begin output ===========")
            self.log(self.stdout.decode('utf-8'))
            self.log("===========  End output  ===========")
        else:
            self.log("=========== Begin stdout ===========")
            self.log(self.stdout.decode('utf-8'))
            self.log("============ End stdout ============")
            self.log("=========== Begin stderr ===========")
            self.log(self.stderr.decode('utf-8'))
            self.log("============ End stderr ============")

    def _communicate(self):
        output = self.proc.stdout.read()
        if output is not None:
            self.stdout += output

        if not self.redirect_stderr_to_stdout:
            output = self.proc.stderr.read()
            if output is not None:
                self.stderr += output

    def mail_body(self, mode: str):
        if mode in ['mail', 'summary'] and self.state in ['enqueued', 'running', 'finished']:
            return super().mail_body(mode)

        plain = super().mail_body(mode)[0]

        if self.state == 'enqueued':
            content = f'Will run command: {self.cmd if isinstance(self.cmd, str) else ' '.join(self.cmd)}'
        else:
            log = self._log.getvalue().rstrip()

            if len(log) == 0:
                content = f'No output from command: {self.cmd if isinstance(self.cmd, str) else ' '.join(self.cmd)}'
            else:
                content = f"""\
                    <div class="body_foreground body_background" style="font-size: normal; padding: 10px;">
                        <pre class="ansi2html-content">{Ansi2HTMLConverter().convert(log, full=False)}</pre>
                    </div>"""

        html = self._mail_body_html(mode, content)

        return plain, ('run_process', Ansi2HTMLConverter().produce_headers()), html

    def mail_recipients(self):
        return []

    def __str__(self):
        return super().__str__() + f': {self.name}{(" for " + self.group_name) if len(self.group_name) > 0 else ""}'


@dataclass(eq=False)
class CompileFirmware(RunProcess):
    _: KW_ONLY

    env: Environment

    name: str = "Compile firmware"
    working_dir: Path = field(init=False)
    cmd: list[str] = field(init=False)
    timeout: float = 5 * 60

    # Filled when build finishes successfully
    artifacts: list[Path] = field(default_factory=list)

    redirect_stderr_to_stdout: bool = False

    compilers_acquired: int = 0

    def __post_init__(self):
        super().__post_init__()

        self.working_dir = self.env.working_dir
        self.pio_workspace_dir = self.working_dir / f".pio{self.env.name}"

        self.env_vars = os.environ | {
            "PLATFORMIO_WORKSPACE_DIR": f".pio{self.env.name}",
            "PLATFORMIO_CORE_DIR": str(self.m.workspace_dir / ".platformio"),
            "PLATFORMIO_FORCE_ANSI": "true",
            "PLATFORMIO_DISABLE_PROGRESSBAR": "true"
        }

        if self.env.nightly:
            self.env_vars |= {"PLATFORMIO_BUILD_FLAGS": "-DNIGHTLY"}

        self.cmd = ["uv", "run", "pio", "run"]
        if self.env.pass_env:
            self.cmd += ["-e", self.env.name]

        self.on_started(lambda self, resources: self._acquire_compiler(resources))
        self.on_done(lambda self, resources: self._release_compiler(resources))

        self.on_done(lambda self, resources: self._collect_artifacts(resources))

    def _can_start(self, resources: Resources):
        return resources.compiler >= 1

    def _acquire_compiler(self, resources: Resources):
        resources.compiler -= 1
        self.compilers_acquired += 1

    def _release_compiler(self, resources: Resources):
        resources.compiler += self.compilers_acquired
        self.compilers_acquired = 0

    def _kill_pg(self):
        super()._kill_pg()
        # If we kill pio in exactly the right moment, the build cache config stays locked.
        (self.pio_workspace_dir / "build_cache" / "config.lock").unlink(missing_ok=True)

    def _communicate(self):
        result = super()._communicate()

        if self.compilers_acquired > 0 and f"Linking .pio{self.env.name}/build/{self.env.name}/firmware.elf".encode('utf-8') in self.stdout:
            # backup generated files before the next build process regenerates them in a potentially different way
            generated_files_dir = (self.working_dir / f'generated_files_{self.env.name}')

            try:
                shutil.rmtree(str(generated_files_dir))
            except FileNotFoundError:
                pass

            for line in (self.working_dir / 'generated_files_v2').read_text().split('\n'):
                line = line.strip()

                if len(line) == 0:
                    continue

                name = line.split(' ', 1)[-1]

                src_path = self.working_dir / name
                dst_path = generated_files_dir / name
                dst_path.parent.mkdir(parents=True, exist_ok=True)

                shutil.copy(str(src_path), str(dst_path))

            self._release_compiler(self.m.resources)

        return result

    def _collect_artifacts(self, resources: Resources):
        if self.state == 'finished':
            self.artifacts = [f.resolve(strict=True) for f in (self.pio_workspace_dir / f"build/{self.env.name}").glob("firmware*")]
            self.log("Produced artifacts", ", ".join(str(x) for x in self.artifacts))


@dataclass(eq=False)
class AcquireTestbox(Task):
    _: KW_ONLY

    name: str = "Acquire testbox"
    timeout: float = 1
    required_testbox_type: str
    testbox: Testbox | None = None

    def __post_init__(self):
        super().__post_init__()

        self.log(f"Will acquire testbox of type {self.required_testbox_type}")

        self.on_started(lambda self, resources: self._acquire(resources))

    def _can_start(self, resources: Resources):
        return any(t.type_ == self.required_testbox_type for t in resources.testboxes)

    def _acquire(self, resources: Resources):
        self.testbox = next(t for t in resources.testboxes if t.type_ == self.required_testbox_type)
        self.log(f"Acquired {self.testbox.pi_host}")
        resources.testboxes.remove(self.testbox)


@dataclass(eq=False)
class RunOnTestbox(RunProcess):
    _: KW_ONLY

    testbox: Testbox


@dataclass(eq=False)
class ReleaseTestbox(Task):
    _: KW_ONLY

    name: str = "Release testbox"
    timeout: float = 1
    testbox: Testbox

    def __post_init__(self):
        super().__post_init__()

        self.log(f"Will release {self.testbox.pi_host}")

        self.on_done(lambda self, resources: self._release(resources))

    # TODO: Why is this necessary?
    # Sometimes aborting previous tasks results in the ReleaseTestbox task also being aborted?
    # Handle this by releasing on abort.
    def _abort(self):
        self._release(self.m.resources)
        return 'finished'

    def _release(self, resources: Resources):
        if self.testbox is not None:
            resources.testboxes.append(self.testbox)
            self.log(f"Released {self.testbox.pi_host}")
            self.testbox = None


@dataclass(eq=False)
class PrepareRPI(RunOnTestbox):
    _: KW_ONLY

    env: Environment
    timeout: float = 10
    name: str = "Prepare Raspberry Pi"
    working_dir: Path = Path(".")
    cmd: list[str] = field(init=False)

    def __post_init__(self):
        super().__post_init__()
        prefix = 'esp32-ci_' + hex(random.getrandbits(32))[2:]  # drop 0x

        self.cmd = f'git archive --prefix={prefix}/ HEAD . | (cd /tmp/ && tar -xf -) && cp -r generated_files_{self.env.name}/* /tmp/{prefix}/ && rsync --mkpath --inplace --recursive --delete --filter="-r .venv" /tmp/{prefix}/ {self.testbox.pi_user}@{self.testbox.pi_host}:~/tf/esp32-firmware/software; rm -r /tmp/{prefix}'

        self.working_dir = self.env.working_dir.resolve(strict=True)
        self.popen_args = {"shell": True}


@dataclass(eq=False)
class UploadFirmware(RunOnTestbox):
    _: KW_ONLY

    file: Path
    elf: Path
    timeout: float = 30
    name: str = "Upload firmware"
    working_dir: Path = Path(".")
    cmd: list[str] = field(init=False)

    def __post_init__(self):
        super().__post_init__()
        target = f"{self.testbox.pi_user}@{self.testbox.pi_host}"
        self.cmd = f'scp {self.file.resolve(strict=True)} {target}:/tmp/firmware.bin && scp {self.elf.resolve(strict=True)} {target}:/tmp/firmware.elf'
        self.popen_args = {"shell": True}


@dataclass(eq=False)
class FlashFirmware(RunOnTestbox):
    _: KW_ONLY

    timeout: float = 120
    name: str = "Flash firmware"
    working_dir: Path = Path(".")
    cmd: list[str] = field(init=False)

    def __post_init__(self):
        super().__post_init__()
        self.cmd = [
            "ssh",
            f"{self.testbox.pi_user}@{self.testbox.pi_host}",
            "-t",
            "bash -lc \"cd ~/tf/esp32-firmware/software; TTY_COMPATIBLE=0 ./ff --no-serial --port /dev/ttyUSB0 /tmp/firmware.bin --factory-reset --exit-on-network-connected\""
        ]


@dataclass(eq=False)
class RunTests(RunOnTestbox):
    _: KW_ONLY

    test_filter: str = ''

    timeout: float = -1
    name: str = "Run tests"
    working_dir: Path = Path(".")
    cmd: list[str] = field(init=False)

    plain_summary: str = None
    html_summary: str = None
    html_details: str = None

    def __post_init__(self):
        super().__post_init__()

        tf = ""
        if self.test_filter != "":
            tf = f"'{self.test_filter}'"

        self.cmd = [
            "ssh",
            "-q",
            f"{self.testbox.pi_user}@{self.testbox.pi_host}",
            "-t",
            f"bash -lc \"cd ~/tf/esp32-firmware/software; ./test_runner/test_runner.py {tf} --host {self.testbox.esp_host} --brickd localhost --junit-xml --coredump-dir ~/coredumps --firmware-elf /tmp/firmware.elf\""
        ]

        self.on_done(lambda self, _: self._convert_to_html())

    def _convert_to_html(self):
        if self.state != 'finished':
            return

        with TemporaryDirectory() as d:
            plain_matrix = TextReportMatrix()
            html_matrix = HtmlReportMatrix(d)

            with NamedTemporaryFile(dir=d, delete_on_close=False) as f:
                f.write(self.stdout[self.stdout.find(b'<?xml version="1.0" ?>'):])
                f.close()
                try:
                    plain_matrix.add_report(f.name)
                    html_matrix.add_report(f.name, show_toc=False)
                except Exception:
                    self.log(traceback.format_exc())
                    return 'failed'

                self.plain_summary = plain_matrix.summary()
                self.html_summary = html_matrix.summary()
                self.html_details = (Path(d) / (f.name + '.html')).read_text()

        if plain_matrix.result_stats.get(CaseResult.FAILED, 0) != 0:
            return 'failed'

    def mail_body(self, mode: str):
        tests_executed = self.state == 'finished' or self.state == 'failed' and self.html_details is not None
        tests_failed = self.state == 'failed' and self.html_details is not None

        if mode == 'mail' or (mode == 'summary' and not tests_failed) or not tests_executed:
            return super().mail_body(mode)

        style_start = self.html_summary.index('<style type="text/css">')
        style_end = self.html_summary.index('</style>') + len('</style>')

        style = self.html_summary[style_start:style_end]

        # limit this style to only apply in the junit div
        style = re.sub(r"^(.* )\{$", r"div.junit \1{", style, flags=re.MULTILINE)
        style = style.replace(",", ", div.junit ")

        table_start = self.html_summary.index('<table class="mx-table">')
        table_end = self.html_summary.rindex('</table>') + len('</table>')
        table = self.html_summary[table_start:table_end]

        # Inject checkboxes to show/hide by result type
        # Also add script that hides passed tests by default.
        for result in ['passed', 'failed', 'skipped']:
            table = table.replace(
                f'<th class="{result}">{result.title()}</th>',
                dedent(f"""\
                    <td>
                        <input
                            type="checkbox"
                            {'checked=""' if result != 'passed' else ''}
                            onchange="document.querySelectorAll(\'tr:has(td.mx-res-{result})\').forEach(x => x.hidden = !event.target.checked)"
                        >
                    </td>
                    <th class="{result}">{result.title()}</th>
                """)
            )
        style += "<script>window.addEventListener(\"load\", (event) => document.querySelectorAll('tr:has(td.mx-res-passed)').forEach(x => x.hidden = true));</script>"

        if mode == 'summary':
            details = ''
        else:
            details_start = self.html_details.index('</h1>') + len('</h1>')
            details_end = self.html_details.index('<p class="footer">')
            details = self.html_details[details_start:details_end]

        content = f'<div class="junit">{table}{details}</div>'
        content = re.sub(r'(href=")([^"]*)(")', lambda match: f"{match.group(1)}http://{self.m.get_fqdn()}/task-{self.task_number}#{"".join(match.group(2).rsplit('#')[-1])}{match.group(3)}", content)

        plain, _, _ = super().mail_body(mode)
        plain += "\n" + indent(self.plain_summary, "    ")

        html = self._mail_body_html(mode, content)

        return plain, ('run_tests', style), html

    def mail_attachments(self) -> dict[str, str]:
        attachments = super().mail_attachments()
        full_name = self.name + (" for " + self.group_name) if len(self.group_name) > 0 else ""

        attachments[f"{self.task_number}-{make_fs_safe(full_name)}-junit.xml"] = self.stdout[self.stdout.find(b'<?xml version="1.0" ?>'):].decode('utf-8')

        return attachments


@dataclass(eq=False)
class PullRepos(Task):
    _: KW_ONLY

    name: str = 'Pull Repos'

    timeout: float = 30

    remove_when_skipped: bool = True

    thread: threading.Thread = None
    fetch_timeout: float = 10
    pull_timeout: float = 60

    repo_heads_post: dict = field(default_factory=dict)

    def __post_init__(self):
        super().__post_init__()
        self.on_state_changed(lambda self, old_state, new_state: self._ensure_build_number(old_state, new_state))
        self.on_done(lambda self, _: self._update_repos_post_build())

    def _start(self):
        self.log(f"{datetime.now().isoformat()} Starting to pull repos")
        self._q = Queue()
        self._stop_event = threading.Event()
        self.thread = threading.Thread(target=self._pull_repos, args=(self.m.workspace_dir,))
        self.thread.start()
        return 'running'

    def _tick(self):
        if self.thread.is_alive():
            return 'running'

        self.thread.join()
        result = self._q.get()

        if result == 'restart':
            subprocess.run(['sudo', '/usr/bin/systemctl', 'reset-failed', 'esp32-ci.service'])
            # sys.exit only raises an exception, we want to stop all threads.
            os._exit(os.EX_OK)
            return 'skipped'

        if result != 'skipped':
            self.assign_build_number()

        return result

    def _update_repos_post_build(self):
        self.repo_heads_post = self.get_repo_heads()

    def _ensure_build_number(self, old_state: TaskState, new_state: TaskState):
        if new_state in FINAL_TASK_STATES and new_state != 'skipped':
            self.assign_build_number()

    def _abort(self):
        self._stop_event.set()
        self.thread.join()
        return 'aborted'

    def _pull_repo(self, d) -> typing.Literal['error', 'nothing', 'something']:
        if self._stop_event.is_set():
            self._q.put('aborted')
            return 'error'

        if not d.is_dir():
            self.log(f"Skipping {d}: not a directory")
            return 'nothing'

        if not (d / ".git").is_dir():
            self.log(f"Skipping {d}: not a git repository (no .git directory found)")
            return 'nothing'

        repo = git.Repo(d)
        origin = repo.remotes.origin
        origin.fetch(kill_after_timeout=self.fetch_timeout)

        head = repo.head.ref
        tracking = head.tracking_branch()

        c = list(tracking.commit.iter_items(repo, f'{head.path}..{tracking.path}'))

        if len(c) == 0:
            self.log(f"Skipping {d}: Fetch returned no new commits")
            return 'nothing'

        # Check stop_event again in case it was set while fetching.
        if self._stop_event.is_set():
            self._q.put('aborted')
            return 'error'

        self.log(f"Pulling {d}: {head.path}..{tracking.path}")

        info = origin.pull(repo.head.ref, kill_after_timeout=self.pull_timeout)[0]
        if info.flags & (info.ERROR | info.REJECTED) != 0:
            self.log(f"Failed to pull repo: {info.flags=}")
            self._q.put('failed')
            return 'error'

        return 'something'

    def _pull_repos(self, workspace_dir):
        found_commits = False

        try:
            match self._pull_repo(workspace_dir / REPO_NAME):
                case 'error':
                    return
                case 'nothing':
                    pass
                case 'something':
                    self._q.put('restart')
                    return

            for d in workspace_dir.iterdir():
                if d == workspace_dir / REPO_NAME:
                    continue

                match self._pull_repo(d):
                    case 'error':
                        return
                    case 'nothing':
                        pass
                    case 'something':
                        found_commits = True
        except Exception:
            self.log(traceback.format_exc())
            self._q.put('failed')
            return

        self._q.put('finished' if found_commits else 'skipped')

    def read_ci_config(self):
        envs = []

        for d in sorted(self.m.workspace_dir.iterdir()):
            if not d.is_dir():
                continue

            if not (d / "esp32_ci_config.jsonc").is_file():
                continue

            cfg = read_jsonc(d / "esp32_ci_config.jsonc")
            default_defaults = {
                "working_dir": ".",
                "pass_env": False,
                "artifacts": False,
                "nightly": False
            }
            defaults = default_defaults | {k: v for k, v in cfg.items() if k != "environments"}

            new_envs = [Environment(name=k, **(defaults | v)) for k, v in cfg["environments"].items()]
            for n in new_envs:
                n.working_dir = self.m.workspace_dir / d / n.working_dir

            envs += new_envs

        return envs

    def mail_body(self, mode: str):
        if mode == 'mail' or self.state != 'finished':
            return super().mail_body(mode)

        commits_plain, commits_html = self.format_commits(self.get_commits(), details_open=mode == 'details')

        plain = super().mail_body(mode)[0]
        plain += f"\n{indent(commits_plain, "    ")}"

        html = self._mail_body_html(mode, f'<div class="commits">{commits_html}</div>', details_open=True)

        return plain, ('', ''), html

    def mail_recipients(self):
        result = set()

        commits = self.get_commits()
        for k, v in commits.items():
            for c in v:
                if c.author != c.committer:
                    result.add(c.committer.email)
                else:
                    result.add(c.author.email)
                    result.update(x.author.email for x in c.co_authors)

        return list(result)

    def get_commits(self):
        result = {}

        for d in self.m.workspace_dir.iterdir():
            if not d.is_dir():
                continue

            if not (d / ".git").is_dir():
                continue

            d = str(d)
            if d not in self.repo_heads or d not in self.repo_heads_post:
                continue

            repo = git.Repo(d)
            head = repo.head.ref

            result[d] = list(head.tracking_branch().commit.iter_items(repo, f'{self.repo_heads[d]}..{self.repo_heads_post[d]}'))

        return result

    def format_commits(self, commits: dict[str, list[git.Commit]], details_open: bool):
        changes_plain = []
        changes_html = []

        for repo, commit_list in commits.items():
            for c in commit_list:
                actors = [c.author.email] + [a.email for a in c.co_authors]

                if c.author.email != c.committer.email:
                    actors.append("Committer: " + c.committer.email)

                summary = c.summary.strip()
                message = c.message.strip()

                if len(message) > len(summary):
                    message = message.split("\n", maxsplit=1)[1].strip()
                else:
                    message = ""

                if len(summary) > 72:
                    message = summary[72:] + '\n' + message
                    summary = summary[:72] + '…'

                actors = ", ".join(actors)

                plain = f'{summary:<73} {actors} {c.hexsha[:8]} +{c.stats.total['insertions']} -{c.stats.total['deletions']}'
                url = c.repo.remotes[0].url

                if "git@github.com:" in url:
                    repo = url.removeprefix('git@github.com:').removesuffix('.git')
                    link = f'<a href="https://github.com/{repo}/commit/{c.hexsha}">{c.hexsha[:8]}</a>'
                else:
                    link = f'{c.hexsha[:8]}'

                html_summary = f'<code style="height: 1.2rem; display: inline-block; align-content: center;">{summary}{"&nbsp;" * (73 - len(summary))} {actors.rjust(24).replace(" ", "&nbsp;")} {link}&nbsp;</code>'

                if len(message) > 0:
                    html = dedent(f"""\
                        <div><details class="commit"{" open" if details_open else ""}>
                            <summary>
                                {html_summary}
                            </summary>
                            <pre>{message.rstrip()}</pre>
                        </details></div>
                    """)
                else:
                    html = f'<div><div class="commit">{html_summary}</div></div>'

                changes_plain.append(plain)
                changes_html.append(html)

        return "\n".join(changes_plain), "\n".join(changes_html)

    def assign_build_number(self) -> int:
        if self.build_number is None:
            self.build_number = self.m.next_build_number()

        return self.build_number


def format_html(tasks: list[Task | SerializedTask], mode: str, separate_builds: bool = False) -> (str, str, str):
    styles = {
        "base": dedent("""\
            <style>
                :root {
                    --marker-width: 1.25em;
                }
                h3 {
                    margin: 1em 0 0.5em 0;
                }
                form {
                    margin: 0;
                }
                pre.task-log {
                    margin: 0;
                    overflow-x: auto;
                }
                .task-summary .task-title > b {
                    display: inline-block;
                }
                .task-summary .task-title > span {
                    display: inline-block;
                }
                .task-summary > summary {
                    display: list-item;
                    list-style-position: outside;
                }
                .task-summary-content {
                    margin: 0.5em 0 1em 0;
                }
                .task:last-child .task-summary-content {
                    margin-bottom: 0;
                }
                .task-details-content {
                    margin: 0.5em 0 0 0;
                }
                .junit .mx-table {
                    margin-left: 0 !important;
                }
                .task-summary-content .junit {
                    width: 1000px;
                }
                .junit .stats-table td {
                    min-width: unset !important;
                }
                .junit .testsuite {
                    padding-bottom: 0 !important;
                    margin-left: 0 !important;
                }
                .junit .testsuite pre {
                    overflow-x: auto;
                }
                .commits {
                    width: fit-content;
                }
                .commits > div:nth-child(odd) {
                    background: #eeeeee;
                }
                .commit {
                    padding-left: var(--marker-width);
                }
                .commit summary {
                    display: list-item;
                    list-style-position: outside;
                }
                .commit pre {
                    padding: 0.5em 0;
                    margin: 0;
                }
                hr.build-separator {
                    border: none;
                    border-top: 1px solid #333333;
                    color: #333333;
                    overflow: visible;
                    text-align: left;
                    height: 1px;
                    padding: 0 calc(var(--marker-width) - 4px);
                    margin: 1em 0 1em 0;
                    width: 1000px;
                }
                hr.build-separator::after {
                    background: white;
                    content: " Build #" attr(data-build-number) " ";
                    padding: 0 4px;
                    position: relative;
                    top: -0.6em;
                }
            </style>""")
    }

    if mode != 'mail':
        styles['summary'] = dedent("""\
            <style>
                .task-summary {
                    padding-left: var(--marker-width);
                }
                hr.build-separator:first-child {
                    margin-top: 0.5em;
                }
            </style>""")

    plain = ""
    html = ""

    last_build = -1

    if separate_builds:
        tasks = sorted(tasks, key=lambda t: t.build_number if t.build_number != None else 2**32, reverse=True)

    for t in tasks:
        p, s, h = t.mail_body(mode)

        styles[s[0]] = s[1]
        plain += "\n" + p

        if separate_builds and t.build_number != last_build:
            if t.build_number == None:
                build_number_str = '?'
                id_attr = ''
            else:
                id_attr = f' id="build-{t.build_number}"'
                build_number_str = str(t.build_number)

            html += f'<hr class="build-separator" data-build-number="{build_number_str}"{id_attr}>'
            last_build = t.build_number

        html += "\n" + h

    return plain, styles, html


@dataclass(eq=False)
class SerializedSendEmail(SerializedTask):
    _: KW_ONLY

    sent_ci_fixed: bool


@dataclass(eq=False)
class SendEmail(Task):
    _: KW_ONLY

    name: str = 'Send email'
    sent_ci_fixed: bool = True
    timeout: float = -1

    def _start(self):
        return 'running'

    def _tick(self):
        last_fixed_sent = -1
        for i, task in enumerate(self.m.completed_tasks):
            if task.task_type == 'SendEmail' and (task.state == 'skipped' or (task.state == 'finished' and task.sent_ci_fixed)):
                last_fixed_sent = i

        self.log(f"{last_fixed_sent=}")

        last_sent = -1
        for i, task in enumerate(self.m.completed_tasks):
            if task.task_type == 'SendEmail' and task.state in ('skipped', 'finished'):
                last_sent = i

        self.log(f"{last_sent=}")

        def task_succeeded(t: SerializedTask):
            # TODO: is 'aborted' a failure or a success?
            return t.state in ('finished', 'aborted', 'skipped')

        tasks = [t for t in itertools.islice(self.m.completed_tasks, last_sent + 1, None)]

        if any(t.state == 'aborted' for t in tasks):
            self.log("Found aborted tasks; skipping")
            return 'skipped'

        self.log({t.task_number: task_succeeded(t) for t in tasks})

        self.sent_ci_fixed = all(task_succeeded(t) for t in tasks) and any(t.state == 'finished' for t in tasks)

        self.log(f"{self.sent_ci_fixed=}")

        if last_sent != -1 and last_fixed_sent == last_sent and self.sent_ci_fixed:
            self.log("Nothing to send")
            return 'skipped'

        tasks = [t for t in itertools.islice(self.m.completed_tasks, last_fixed_sent + 1, None) if t.state != 'skipped']

        msg = EmailMessage()

        plain, styles, html = format_html(reversed(tasks), 'mail', separate_builds=True)

        html = dedent(f"""\
            <!DOCTYPE html>
            <html>
            <head>
            <meta charset="UTF-8">
            {"\n".join(styles.values())}
            </head>
            <body>
            {html}
            </body>
            </html>
            """)

        msg.set_content(plain)

        Path("/tmp/foo.html").write_text(html)
        msg.add_alternative(html, subtype='html')

        msg['From'] = self.m.config.smtp_user

        recipients = [x for x in set(flatten(t.mail_recipients for t in tasks)) if x.split('@')[1] in self.m.config.mail_domain_allowlist]
        if self.m.config.smtp_debug or len(recipients) == 0:
            msg['To'] = [self.m.config.maintainer_mail]
        else:
            msg['To'] = recipients

        if self.sent_ci_fixed:
            msg['Subject'] = f"ESP32 CI {'(restarted) ' if last_sent == -1 else ''}fixed!"
        else:
            msg['Subject'] = f"ESP32 CI {'(restarted) ' if last_sent == -1 else ''}broken! [{", ".join(sorted(set(x.mail_subject for x in tasks if not task_succeeded(x))))}]"

        with TemporaryDirectory() as d:
            dst_dir = Path(d) / "logs"
            dst_dir.mkdir()

            dst = Path(d) / "logs.7z"

            for t in tasks:
                for n, d in t.mail_attachments.items():
                    (dst_dir / n).write_bytes(d.encode('utf-8'))

            proc = subprocess.run(["7z", "a", "-t7z", "-mx9", str(dst), str(dst_dir / "*")], check=True, capture_output=True, text=True)
            self.log(proc.stdout)
            self.log(proc.stderr)
            msg.add_attachment(dst.read_bytes(), maintype="application", subtype="x-7z-compressed", filename="logs.7z")

        if self.m.config.smtp_debug:
            with open(f"/tmp/{self.task_number}.eml", 'wb') as fp:
                fp.write(msg.as_bytes(policy=SMTP))
        else:
            with smtplib.SMTP_SSL(self.m.config.smtp_server) as smtp:
                smtp.login(self.m.config.smtp_user, self.m.config.smtp_pass)
                smtp.send_message(msg)

        return 'finished'

    def serialize(self, completed_tiemstamp):
        return super().serialize(completed_tiemstamp, serialized_type=SerializedSendEmail, sent_ci_fixed=self.sent_ci_fixed)


def build_pipeline(m: 'Main', env_pattern_globs: tuple[str] = ('*',), force_build=False):
    def env_to_testbox_type(e: Environment, config: Config):
        env_name = e.name

        # Longest replacement prefix first:
        # Fixes replacing energy_manager_v2 with wem.
        for k in sorted(config.env_prefix_overrides.keys(), key=lambda x: len(x), reverse=True):
            v = config.env_prefix_overrides[k]

            if env_name.startswith(k):
                env_name = v + env_name.removeprefix(k)
                break

        return re.split(r"[^A-Za-z0-9]", env_name)[0]

    def artifacts_to_firmware(artifacts: list[Path]):
        try:
            return next(f for f in artifacts if "_esptool_secure_" in str(f) and str(f).endswith(".bin"))
        except StopIteration:
            pass

        return next(f for f in artifacts if str(f).endswith("_merged.bin"))

    def artifacts_to_elf(artifacts: list[Path]):
        return next(f for f in artifacts if f.name == "firmware.elf")

    def env_pipeline(e: Environment, build_number: int):
        tb_type = env_to_testbox_type(e, m.config)

        print(tb_type, m.resources.all_testbox_types)

        if tb_type not in m.resources.all_testbox_types:
            return CompileFirmware(m, build_number=build_number, group_name=e.name, env=e)

        return \
            CompileFirmware(m, build_number=build_number, group_name=e.name, env=e).then(lambda compile_firmware:
            AcquireTestbox(m, build_number=build_number, group_name=e.name, required_testbox_type=tb_type)
                .finally_(lambda at: ReleaseTestbox(m, build_number=build_number, group_name=e.name, testbox=at.testbox))
                .then(lambda at:
            PrepareRPI(m, build_number=build_number, group_name=e.name, testbox=at.testbox, env=e).then(lambda _:
            UploadFirmware(m, build_number=build_number, group_name=e.name, testbox=at.testbox,
                file=artifacts_to_firmware(compile_firmware.artifacts),
                elf=artifacts_to_elf(compile_firmware.artifacts)).then(lambda _:
            FlashFirmware(m, build_number=build_number, group_name=e.name, testbox=at.testbox).then(lambda _:
            RunTests(m, build_number=build_number, group_name=e.name, testbox=at.testbox)
            )))))

    def filter_envs(envs: list[Environment]):
        env_patterns = [p.strip() for p in env_pattern_globs]
        return [e for e in envs if any(fnmatch(e.name, p) for p in env_patterns)]

    if force_build:
        return \
            PullRepos(m).finally_(lambda pull_repos: [
                env_pipeline(e, pull_repos.assign_build_number()) for e in filter_envs(pull_repos.read_ci_config())
            ])

    return \
        PullRepos(m).then(lambda pull_repos: [
            env_pipeline(e, pull_repos.assign_build_number()) for e in filter_envs(pull_repos.read_ci_config())
        ])


class Main:
    def __init__(self, q: Queue, workspace_dir: Path, listen_port: int, force_build: bool = False):
        self.workspace_dir = workspace_dir.resolve(strict=True)
        self.completed_tasks_dir = self.workspace_dir / 'completed_tasks'
        self.listen_port = listen_port
        self.force_build = force_build

        self.completed_tasks_dir.mkdir(exist_ok=True)

        self.config = Config.read(self.workspace_dir)
        self.resources = Resources([
            Testbox(esp_host) for esp_host in self.config.testboxes
        ])

        self.q = q
        self.thread = threading.Thread(target=self.main, daemon=True)
        self.thread.start()

    def get_fqdn(self):
        fqdn = socket.gethostname() + '.localdomain'

        if self.listen_port != 80:
            fqdn += f':{self.listen_port}'

        return fqdn

    def next_task_number(self):
        ci_state = CIState.read(self.workspace_dir)
        result = ci_state.next_task_number
        ci_state.next_task_number += 1
        ci_state.write(self.workspace_dir)
        return result

    def next_build_number(self):
        ci_state = CIState.read(self.workspace_dir)
        result = ci_state.next_build_number
        ci_state.next_build_number += 1
        ci_state.write(self.workspace_dir)
        return result

    def enqueue(self, task):
        print(datetime.now().isoformat(sep=' '), task)
        self._task_queue.append(task)

    def complete_task(self, task):
        if len(self.completed_tasks) >= self.completed_tasks.maxlen:
            t = self.completed_tasks.popleft()
            f = self.completed_tasks_dir / f'task-{t.task_number}.json'
            f.unlink()

        st = task.serialize(time.time())
        f = self.completed_tasks_dir / f'task-{st.task_number}.json'
        f.write_text(json.dumps(asdict(st)))

        self.completed_tasks.append(st)

    def main(self):
        last_pull = 0

        self._task_queue: deque[Task] = deque()
        self.running_tasks: list[Task] = []
        self.completed_tasks: deque[SerializedTask] = deque(maxlen=1000)

        serialized_tasks: list[SerializedTask] = []

        for n in self.completed_tasks_dir.glob('task-*.json'):
            d = json.loads(n.read_bytes().decode('utf-8'))

            if 'end_timestamp_unix' in d:
                d['completed_timestamp'] = d['end_timestamp_unix']
                del d['end_timestamp_unix']

            st = globals()[d['serialized_type']](**d)
            serialized_tasks.append(st)

        serialized_tasks = list(sorted(serialized_tasks, key=lambda x: x.completed_timestamp))
        serialized_tasks_to_keep = serialized_tasks[-self.completed_tasks.maxlen:]
        serialized_tasks_to_remove = serialized_tasks[:-self.completed_tasks.maxlen]

        self.completed_tasks.extend(serialized_tasks_to_keep)

        for serialized_task_to_remove in serialized_tasks_to_remove:
            f = self.completed_tasks_dir / f'task-{serialized_task_to_remove.task_number}.json'
            f.unlink()

        del serialized_tasks
        del serialized_tasks_to_keep
        del serialized_tasks_to_remove

        while True:
            try:
                match self.q.get(timeout=0.1):
                    case ['join']:
                        print('join')
                        return

                    case ['abort', task_patterns]:
                        print('abort')

                        task_patterns = [p.strip() for p in task_patterns.split(",")]

                        for t in self._task_queue:
                            if not any(fnmatch(str(t.task_number), p) for p in task_patterns):
                                continue

                            t.abort()

                        done = [t for t in self._task_queue if t.state != 'enqueued']
                        for t in done:
                            self.complete_task(t)
                            self._task_queue.remove(t)

                        for t in self.running_tasks:
                            if not any(fnmatch(str(t.task_number), p) for p in task_patterns):
                                continue

                            t.abort()

                    case ['build', env_patterns]:
                        print('build', env_patterns)

                        last_pull = time.monotonic()
                        self.enqueue(build_pipeline(self, tuple(env_patterns.split(",")), force_build=True))

                    case ['html', q_out]:
                        print('html')

                        styles = {}
                        html = dedent("""\
                            <form method="POST" action="build">
                                <input name="env_patterns" type="text" style="width: 400px" placeholder="empty=build all; env glob patterns separated by ,">
                                <button>Start build</button>
                            </form>""")

                        html += '<div><h3 style="display: inline-block">Enqueued Tasks</h3></div>'
                        _, s, h = format_html(reversed(self._task_queue), 'summary')
                        styles.update(s)
                        html += f'<div>{h}</div>'

                        html += '<div><h3 style="display: inline-block">Running Tasks</h3> <form style="display: inline-block;" method="POST" action="abort/*"><button>Abort all</button></form></div>'
                        _, s, h = format_html(reversed(self.running_tasks), 'summary')
                        styles.update(s)
                        html += f'<div>{h}</div>'

                        html += dedent("""\
                            <div><h3 style="display: inline-block">Completed Tasks</h3>
                                <input type="checkbox"
                                       id="hide_completed"
                                       onchange="document.querySelectorAll('.task-state-finished').forEach(x => x.style.display = (event.target.checked ? 'none' : null))">
                                <label for="hide_completed">Hide finished</label></div>
                            """)
                        _, s, h = format_html(reversed(self.completed_tasks), 'summary', separate_builds=True)
                        styles.update(s)
                        html += f'<div>{h}</div>'

                        html = dedent(f"""\
                            <!DOCTYPE html>
                            <html>
                            <head>
                            <meta charset="UTF-8">
                            {"\n".join(styles.values())}
                            </head>
                            <body>
                            {html}
                            </body>
                            </html>
                            """)

                        q_out.put(html)

                    case ['task_html', task_number, q_out]:
                        print('task_html', task_number)

                        styles = {}
                        task = None

                        for t in self._task_queue:
                            if t.task_number == task_number:
                                task = t
                                break
                        else:
                            for t in self.running_tasks:
                                if t.task_number == task_number:
                                    task = t
                                    break
                            else:
                                for t in self.completed_tasks:
                                    if t.task_number == task_number:
                                        task = t
                                        break

                        if task == None:
                            html = f'Task #{task_number} is unknown'
                        else:
                            _, s, html = format_html([task], 'details')
                            styles.update(s)

                        html = dedent(f"""\
                            <!DOCTYPE html>
                            <html>
                            <head>
                            <meta charset="UTF-8">
                            {"\n".join(styles.values())}
                            </head>
                            <body>
                            {html}
                            </body>
                            </html>
                            """)

                        q_out.put(html)

                    case x:
                        print("hier", x)
            except Empty:
                pass

            # Work on current tasks
            for t in self.running_tasks:
                t.tick()

            done = [t for t in self.running_tasks if t.state in FINAL_TASK_STATES]
            self.running_tasks = [t for t in self.running_tasks if t.state not in FINAL_TASK_STATES]

            for t in done:
                print(datetime.now().isoformat(sep=" "), t)

                if t.remove_when_skipped and t.state == 'skipped':
                    continue

                self.complete_task(t)

            # Task done? Start next task
            if len(self.running_tasks) < self.config.task_processors and len(self._task_queue) > 0:
                for t in self._task_queue:
                    if not t.can_start(self.resources):
                        continue

                    self._task_queue.remove(t)
                    t.start()
                    print(datetime.now().isoformat(sep=" "), t)
                    self.running_tasks.append(t)
                    break

            if len(self.running_tasks) == 0 and len(self._task_queue) == 0:
                # Send email if nothing else to-do and not already done.
                if len(self.completed_tasks) > 0:
                    last_task = self.completed_tasks[-1]
                    if last_task.task_type != 'SendEmail' and not (last_task.task_type == 'PullRepos' and last_task.state == 'skipped'):
                        self.enqueue(SendEmail(self, build_number=last_task.build_number))

            # Pull every 10 minutes if nothing else to do
            if len(self.running_tasks) == 0 and len(self._task_queue) == 0 and time.monotonic() - last_pull > 10 * 60:
                print("Cleaning up build directories")
                for p in self.workspace_dir.glob('esp32-firmware*/software/build/*.bin'):
                    p.unlink()
                for p in self.workspace_dir.glob('esp32-firmware*/software/build/*.elf'):
                    p.unlink()

                print("10 minutes elapsed, fetching repos")
                last_pull = time.monotonic()
                self.enqueue(build_pipeline(self, force_build=self.force_build))
                self.force_build = False


app = Flask(__name__, static_folder="./static")
Compress(app)


@app.route("/")
def index():
    from_main = Queue()
    to_main.put(['html', from_main])
    return Response(from_main.get(), 200, mimetype="text/html")


@app.route("/task-<int:task_number>")
def task(task_number: int):
    from_main = Queue()
    to_main.put(['task_html', task_number, from_main])
    return Response(from_main.get(), 200, mimetype="text/html")


@app.route("/build", methods=['POST'])
def build():
    p = request.form['env_patterns']
    if len(p) == 0:
        p = '*'
    to_main.put(['build', p])
    return redirect('/')


@app.route("/abort/<task_patterns>", methods=['POST'])
def abort(task_patterns: str):
    to_main.put(['abort', task_patterns])
    return redirect('/')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('-w', '--workspace')
    parser.add_argument('-l', '--listen-port', default=5000)
    parser.add_argument('-f', '--force-build', action='store_true', help="Force running the build pipeline once after starting up.")
    args = parser.parse_args()
    workspace_dir = Path(args.workspace)

    if not workspace_dir.exists() or not workspace_dir.is_dir():
        print(f"Workspace {workspace_dir} does not exist or is not a directory")
        sys.exit(1)

    to_main = Queue()
    main = Main(to_main, workspace_dir, args.listen_port, args.force_build)

    app.run(host='::', port=args.listen_port)
