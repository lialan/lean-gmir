#!/usr/bin/env python3
"""Run the test groups of a stage check script in parallel. Optionally skip a group that already passed in the
identical state.

One group in each line of JOBS: a name, then one Lean file or unittest names. The Lean modules for leanchecker follow
the name "leanchecker" or "leanchecker-...".

All groups share one state: the complete checkout, the toolchain, the tools and the environment. A change of one file
makes all groups run again. The runner does not guess which files a group reads.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import sysconfig
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
# Only groups of these test modules can be reused. All other groups always run. No module is in the list now.
# A reviewer must read a module before it goes into the list. It must have no
# test of strict replay, tampering or a library or axiom audit, it reads no file outside the state, and it starts no
# program. A module that uses integration/target.py for LLVM IR reads its tools from a cache in the home directory. A
# module that starts lean, lake or leanchecker reads all directories in LEAN_PATH, also directories outside the state.
# These modules are not in the list.
REUSABLE = set()
# The full names of the tests that can skip themselves in a complete pass. No test of these modules does that.
EXPECTED_SKIPS = set()
# The groups do not get these variables, and they are not in the state. Most change in each process or service.
DROPPED = {"_", "OLDPWD", "SHLVL", "INVOCATION_ID", "JOURNAL_STREAM", "MANAGERPID", "SYSTEMD_EXEC_PID",
           # Python reads bytecode from this directory, outside the state. Without it, Python uses only the
           # __pycache__ directories in the checkout, which are in the state.
           "PYTHONPYCACHEPREFIX"}
TOOLS = ("FileCheck", "bash", "bwrap", "cc", "clang", "cmake", "git", "lake", "lean", "leanchecker", "llc", "llvm-as",
         "llvm-dis", "llvm-tblgen", "opt", "python3", "strings", "z3")
RECORD = re.compile(r"[\w-]+\.[0-9a-f]{64}\.(json|log)|\.new-\w+")


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


class State:
    """The identity of everything that a group can read. An entry that nobody can read raises OSError."""

    def __init__(self, env, logs, records):
        self.env, self.logs, self.records, self.memo = env, logs, records, {}
        prefix = subprocess.run(["lean", "--print-prefix"], cwd=ROOT, env=env, capture_output=True, text=True, check=True)
        self.tops = [str(ROOT), prefix.stdout.strip(), sysconfig.get_path("stdlib")]

    def output(self, path):
        """Is this a file that the runner or the check script writes?"""
        return path in self.logs or os.path.dirname(path) == self.records and RECORD.fullmatch(os.path.basename(path))

    def content(self, path):
        """The SHA-256 of a file. A file with the same inode, size, mtime and ctime is not read again."""
        s = os.stat(path)
        mark = s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns
        if (known := self.memo.get(path)) and known[0] == mark:
            return known[1]
        with open(path, "rb") as f:
            value = hashlib.file_digest(f, "sha256").hexdigest()
        if time.time_ns() - s.st_ctime_ns > 10 ** 9:  # Two writes in one clock tick have the same ctime.
            self.memo[path] = mark, value
        return value

    def walk(self, path, rows, files, seen):
        s, link = os.lstat(path), None
        if stat.S_ISLNK(s.st_mode):
            link, s = os.path.realpath(path), os.stat(path)
        # Python compares the time of a source file with its bytecode, so the time selects the code that runs.
        rows[path] = [s.st_mode, link, path.endswith(".py") and s.st_mtime_ns]
        if stat.S_ISREG(s.st_mode):
            files.append(path)
        elif not stat.S_ISDIR(s.st_mode):
            raise OSError(f"{path} is not a file or a directory")
        elif (real := os.path.realpath(path)) not in seen:
            seen.add(real)
            for name in sorted(os.listdir(path)):
                child = os.path.join(path, name)
                if child != str(ROOT / ".git") and not self.output(child):
                    self.walk(child, rows, files, seen)

    def __call__(self):
        rows, files, seen = {}, [], set()
        for top in self.tops:
            self.walk(top, rows, files, seen)
        for tool in {*TOOLS, sys.executable}:
            found = shutil.which(tool, path=self.env.get("PATH", ""))
            rows["tool " + tool] = [found, found and os.path.realpath(found), found and self.content(found)]
        with ThreadPoolExecutor(8) as pool:
            for path, value in zip(files, pool.map(self.content, files)):
                rows[path].append(value)
        return rows | {"variable " + k: digest(v) for k, v in self.env.items()}


class Job:
    def __init__(self, line, timeout):
        self.name, *self.what = line.split()
        self.lean = line.endswith(".lean")
        if (not re.fullmatch(r"[\w-]+", self.name) or not self.what or any(x.startswith("-") for x in self.what)
                or self.lean and len(self.what) > 1):
            raise ValueError(f"This line is not a group: {line!r}")
        self.env, self.timeout, self.key = {}, timeout, None
        if re.fullmatch(r"leanchecker(-.*)?", self.name):
            self.argv = ["lake", "env", "leanchecker", *self.what]
        elif self.lean:
            self.argv = ["lake", "env", "lean", *self.what]
        else:
            # -u: the output of a test cannot come after the last line of unittest.
            self.argv = [sys.executable, "-B", "-S", "-u", "-m", "unittest", "-v", *self.what]
            self.env = dict(PYTHONPATH="tests:region-core/tests")
        self.reusable = bool(self.env) and all(x.split(".")[0] in REUSABLE for x in self.what)


def incomplete(text):
    """Why is a unittest log with exit code 0 not a complete pass? None: it is one."""
    end = re.search(r"^Ran (\d+) tests? in \S+\n\nOK(?: \(skipped=(\d+)\))?\s*\Z", text, re.M)
    if not end or end[1] == "0":
        return "the log does not end with OK"
    skipped, last = [], None
    for line in text.splitlines():
        if test := re.match(r"\s*\w+ \(([\w.]+)\)", line):
            last = test[1]
        if "... skipped " in line:
            skipped.append(last)
    if len(skipped) != int(end[2] or 0):
        return "the names of the skipped tests are not known"
    wrong = sorted({str(x) for x in skipped} - EXPECTED_SKIPS)
    return "unexpected skip of " + ", ".join(wrong) if wrong else None


class Runner:
    def __init__(self, args, jobs):
        self.logs, self.records, self.full, self.slots = args.logs, args.records, args.full, args.slots
        self.env = {k: v for k, v in os.environ.items() if k not in DROPPED} | {"PYTHONDONTWRITEBYTECODE": "1"}
        self.lock, self.scan, self.running, self.stopped = threading.Lock(), threading.Lock(), [], False
        self.before = None
        if args.records:
            try:
                logs = [*args.gate_log, *(args.logs / f"{j.name}.log" for j in jobs)]
                self.state = State(self.env, set(map(str, logs)), str(args.records))
                self.before = self.state()
                whole = digest(self.before)
                for job in jobs:
                    job.key = job.reusable and digest([job.name, job.argv, job.env, job.timeout, whole])
            except (OSError, subprocess.CalledProcessError) as e:
                print(f"The runner cannot read the state. It reuses and records nothing. {e}", flush=True)

    def path(self, job, log=None):
        """The record of a group, or the log with this SHA-256. A later pass does not replace an earlier log."""
        return self.records / (f"{job.name}.{log}.log" if log else f"{job.name}.{job.key}.json")

    def reused(self, job):
        """Is there a record of a complete pass in this state? Print it."""
        if self.full or not job.key or not (path := self.path(job)).exists():
            return False
        try:
            data = json.loads(path.read_text())
            body, log = data["body"], self.path(job, data["body"]["log"])
            good = (data["sha256"] == digest(body) and body["key"] == job.key
                    and body["log"] == hashlib.sha256(log.read_bytes()).hexdigest())
        except (OSError, ValueError, KeyError, TypeError, RecursionError):
            good = False
        print(f"reused {job.name} key {job.key} passed {body['passed']} ({body['seconds']} s) {body['note']} log {log}"
              if good else f"The record of {job.name} is damaged. The group runs.", flush=True)
        return good

    def write(self, path, data):
        fd, new = tempfile.mkstemp(dir=self.records, prefix=".new-")
        with os.fdopen(fd, "wb") as f:
            f.write(data)
        os.replace(new, path)

    def record(self, job, text, **facts):
        """Record a complete pass. Return why there is no record, or None."""
        if not job.key:
            return "always runs"
        if why := incomplete(text):
            return why
        try:
            with self.scan:
                after = self.state()
        except OSError as e:
            return f"the runner cannot read the state: {e}"
        if after != self.before:
            names = sorted(k for k in after.keys() | self.before.keys() if after.get(k) != self.before.get(k))
            return "the state changed: " + ", ".join(names[:3]) + (" ..." if len(names) > 3 else "")
        body = dict(facts, key=job.key, log=hashlib.sha256(text.encode()).hexdigest())
        self.write(self.path(job, body["log"]), text.encode())
        self.write(self.path(job), json.dumps(dict(body=body, sha256=digest(body))).encode())

    def execute(self, job, log, held):
        """Run the command. Return None for exit code 0, or the kind of the failure."""
        with open(log, "wb") as out:
            with self.lock:
                if self.stopped:
                    return "interrupted"
                process = subprocess.Popen(job.argv, cwd=ROOT, env=self.env | job.env | held, stdout=out,
                                           stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, start_new_session=True)
                self.running.append(process)
            try:
                if self.stopped:
                    self.kill(process)
                code = process.wait(job.timeout)
                failure = f"exit {code}" if code else None
            except subprocess.TimeoutExpired:
                failure = f"timeout after {job.timeout:g} s"
            self.kill(process)
            process.wait()
            return "interrupted" if self.stopped else failure

    def kill(self, process):
        """End the command and the processes that it left behind."""
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass

    def stop(self, *_):
        # The handler can interrupt a thread that has the lock, so it does not take the lock.
        self.stopped = True
        for process in [p for p in self.running if p.returncode is None]:
            self.kill(process)

    def __call__(self, job):
        """Run one group. With --slots it first waits for a slot, and its time starts after that."""
        if not self.slots:
            return self.run(job, {})
        import slots
        with slots.slot(stopped=lambda: self.stopped) as number:
            return self.run(job, {} if number is None else {slots.HELD: str(number)})

    def run(self, job, held):
        log = self.logs / f"{job.name}.log"
        began, start = time.strftime("%Y-%m-%dT%H:%M:%S%z"), time.monotonic()
        failure = self.execute(job, log, held)
        seconds, text = round(time.monotonic() - start), log.read_bytes().decode(errors="replace")
        if not failure and job.lean and "sorryAx" in text:
            failure = "a Lean statement depends on sorry"
        if failure:
            if job.key and failure != "interrupted":
                self.path(job).unlink(missing_ok=True)  # The group passed before in this state, but it is not stable.
            found = re.search(r"^(FAIL|ERROR):.*|^.*error:.*", text, re.M)
            part = text[found.start():].splitlines()[:15] if found else text.splitlines()[-15:]
            print("\n".join([f"FAIL {job.name} ({seconds} s, {failure}) log {log}", *part]), flush=True)
            return "failed"
        note = " ".join(re.findall(r"^Ran \d+ tests?|^OK \(.*\)", text, re.M)[-2:])
        kept = self.record(job, text, passed=began, seconds=seconds, note=note) if self.before else None
        line = f"ok   {job.name} ({seconds} s) {note}".rstrip()
        print(line + (f" [{f'not recorded: {kept}' if kept else 'recorded'}]" if self.before else ""), flush=True)
        return "run"


def folder(ap, path, good):
    """Make a directory for output. It must be in .build or outside the checkout, and have no other file."""
    path = path.resolve()
    if path in (ROOT, ROOT / ".build", *ROOT.parents) or ROOT in path.parents and ROOT / ".build" not in path.parents:
        ap.error(f"{path} must be a directory below .build or outside the checkout.")
    path.mkdir(parents=True, exist_ok=True)
    for x in path.iterdir():
        if not good(x.name) or x.is_symlink() or not x.is_file():
            ap.error(f"{path} must have only files of this runner, but it has {x.name}. Use another directory.")
    return path


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("list", type=Path, metavar="JOBS", help="file with one group in each line")
    ap.add_argument("--logs", type=Path, required=True, help="directory for one log of each group that runs")
    ap.add_argument("--jobs", type=int, default=12, help="how many groups run at the same time (default: 12)")
    ap.add_argument("--serial", type=re.compile, metavar="REGEX",
                    help="groups with such a name run after the others, one at a time")
    ap.add_argument("--slots", action="store_true",
                    help="each group holds one slot of tests/slots.py, so all runners of this user share one limit")
    ap.add_argument("--timeout", type=float, metavar="SECONDS", help="time limit of one group (default: none)")
    ap.add_argument("--reuse", action="store_true", help="skip a group that passed in the identical state")
    ap.add_argument("--records", type=Path, metavar="DIR", help="directory of the records of passes, for --reuse")
    ap.add_argument("--full", action="store_true", help="run all groups and ignore all records, also with --reuse")
    ap.add_argument("--gate-log", type=Path, action="append", default=[], metavar="FILE",
                    help="log in .build that the check script writes during the run. It is not part of the state")
    args = ap.parse_args()
    if args.reuse != bool(args.records):
        ap.error("--reuse and --records DIR need each other.")
    try:
        jobs = [Job(x.strip(), args.timeout) for x in args.list.read_text().splitlines() if x.strip()]
    except (OSError, ValueError) as e:
        ap.error(str(e))
    names = {j.name for j in jobs}
    if not jobs or len(names) != len(jobs):
        ap.error("The list must have one or more groups, and each group must have its own name.")
    args.gate_log = [p.resolve() for p in args.gate_log]
    if any(p.suffix != ".log" or ROOT / ".build" not in p.parents or p.is_dir() for p in args.gate_log):
        ap.error("--gate-log must name a file below .build with the suffix .log.")
    args.logs = folder(ap, args.logs, lambda x: x.endswith(".log") and x[:-4] in names)
    args.records = args.records and folder(ap, args.records, RECORD.fullmatch)
    if args.logs == args.records:
        ap.error("--logs and --records must name different directories.")
    start = time.monotonic()
    runner = Runner(args, jobs)
    for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(s, runner.stop)
    print(f"{len(jobs)} groups, {args.jobs} at a time, "
          + (f"reuse from {args.records}" if runner.before and not args.full else "full run, no reuse"), flush=True)
    rest = [j for j in jobs if not runner.reused(j)]
    serial = [j for j in rest if args.serial and args.serial.search(j.name)]
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(runner, [j for j in rest if j not in serial]))
    results += [runner(j) for j in serial]
    failed = results.count("failed")
    print(f"groups: {len(jobs)}, run: {len(rest)}, reused: {len(jobs) - len(rest)}, failed: {failed}, "
          f"{round(time.monotonic() - start)} s" + (", interrupted" if runner.stopped else ""), flush=True)
    return 130 if runner.stopped else 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
