"""Linux subreaper containment for one serial command, including escaped sessions."""
from __future__ import annotations
import ctypes
import os
from pathlib import Path
import signal
import subprocess
import time
from .common import WorkflowError


def enable_subreaper() -> None:
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        raise WorkflowError("Linux child-subreaper containment unavailable")


def children(pid: int) -> set[int]:
    try:
        return {int(value) for value in Path(f"/proc/{pid}/task/{pid}/children").read_text().split()}
    except FileNotFoundError:
        return set()


def descendants(pid: int) -> set[int]:
    found = children(pid)
    for child in list(found):
        found |= descendants(child)
    return found


def terminate_owned(before: set[int], process: subprocess.Popen) -> bool:
    """Kill only this command tree and adopted orphans, never other cgroup occupants."""
    remaining = (children(os.getpid()) - before) | descendants(process.pid)
    if process.poll() is None:
        remaining.add(process.pid)
    leaked = bool(remaining - {process.pid})
    deadline = time.monotonic() + 5
    while remaining:
        for pid in remaining:
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        if process.poll() is None:
            try:
                process.wait(timeout=0.1)
            except subprocess.TimeoutExpired:
                pass
        for pid in list(children(os.getpid()) - before):
            if pid != process.pid:
                try:
                    os.waitpid(pid, os.WNOHANG)
                except ChildProcessError:
                    pass
        remaining = children(os.getpid()) - before
        if not remaining:
            break
        if time.monotonic() >= deadline:
            raise WorkflowError("Command descendants could not be terminated and reaped")
        time.sleep(0.01)
    return leaked


def execute(argv: list[str], root: Path, log: Path, environment: dict[str, str], timeout: int) -> tuple[int, bool]:
    enable_subreaper()
    before = children(os.getpid())
    with log.open("xb") as output:
        process = subprocess.Popen(argv, cwd=root, env=environment, stdout=output,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            try:
                code = process.wait(timeout=timeout)
                timed_out = False
            except subprocess.TimeoutExpired:
                code, timed_out = 124, True
            leaked = terminate_owned(before, process)
            return (125 if leaked and code == 0 else code), timed_out
        except BaseException:
            terminate_owned(before, process)
            raise
