"""Capture llc snapshots and decide whether two of them form one pass instance."""
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

from mir import Invalid, Unsupported
from region_graph import build_graph, flags_of, read_functions, verification_flags
from region_core import contract, schema
from region_core.graph.model import content_digest
from target import yaml_breaks
from worker import HEADER, native_run

SNAPSHOTS = ("base.before", "base.after", "patched.before", "patched.after")
# Capture trust of a patch that touches a sensitive file (contract.SENSITIVE). One rule for generation and replay.
UNTRUSTED = contract.UNTRUSTED_CAPTURE
LIMITS = dict(wallSeconds=30, addressSpaceBytes=32 << 30, outputBytes=512 << 20, testFiles=256, functions=4096)


class CaptureLimit(ValueError):
    pass


def check_names(text):
    """Refuse names that could forge a dump frame of another function."""
    result = native_run("mir-text", "capture-names", "", text=yaml_breaks(text))
    if "unsafe" in result:
        raise Invalid("unsafe name in capture input: " + ascii(result["unsafe"][:80]))


def frames(text):
    """Read legacy and new pass manager machine dumps, including incomplete frames."""
    return native_run("mir-text", "frames", "", text=text)["frames"]


def instances(rows):
    """Pair adjacent Before and After frames in log order."""
    try:
        return native_run("mir-text", "pairs", "", text=json.dumps(dict(frames=rows)))["pairs"]
    except ValueError as exc:
        raise Invalid(str(exc)) from exc


def instruction_lines(function):
    return [x["text"] for x in function["body"] if "opcode" in x]


def printed_body(function, mode="witness"):
    request = dict(mode=mode, properties=function["properties"], body=function["body"], blocks=function["blocks"])
    try:
        return native_run("mir-text", "printer", "", text=json.dumps(request))["lines"]
    except ValueError as exc:
        raise Invalid(str(exc)) from exc


def program(function):
    """Content of one function, equal for both printed forms."""
    if flags_of(function)["selected"] and function["blocks"]:
        return printed_body(function, "selected")
    try:
        return content_digest(build_graph(function, "old"))
    except ValueError:
        return printed_body(function, "instructions")


def same_function(yaml_text, frame_text, name):
    try:
        left, right = read_functions(yaml_text).get(name), read_functions(frame_text).get(name)
        if (not left or not right or flags_of(left) != flags_of(right)
                or verification_flags(left) != verification_flags(right)):
            return False
        if program(left) == program(right):
            return True
        return (isinstance(left["properties"], dict) and isinstance(right["properties"], list)
                and printed_body(left) == printed_body(right))
    except Invalid:
        return False


def valid_pair_status(capture, comparison):
    """Bind the checked log to this comparison, including its offline log entry."""
    status = capture["pairCheck"]["status"]
    pairing = capture["pairing"]
    log = pairing.get("log")
    if "logFiles" in pairing:
        logs = pairing["logFiles"]
        match = re.fullmatch(r"(base|patched)\.after_refines_\1\.before", comparison)
        if not isinstance(logs, dict) or not match:
            return False
        side = match[1]
        if side in logs:
            entry = logs[side]
            if not isinstance(entry, dict) or log is None or entry.get("sha256") != log:
                return False
        elif log is not None:
            return False
    if capture["source"] == "paired-replay":
        return status == "pass" and isinstance(log, str) and re.fullmatch("[0-9a-f]{64}", log) is not None
    return status == "not-run" and log is None


def pair_check(before, after, log, name, *, first=None, last=None, passes=None, occurrence=0):
    """Select a complete instance of a pipeline, or a legacy endpoint range."""
    request = dict(log=log, function=name, first=first, last=last, passes=passes, occurrence=occurrence)
    result = native_run("mir-text", "pairs", "", text=json.dumps(request))
    checks = result["checks"]
    if "reason" in checks:
        return dict(status="fail", checks=checks)
    try:
        checks["before"] = same_function(before, result["before"], name)
        checks["after"] = same_function(after, result["after"], name)
        if not checks["before"] or not checks["after"]:
            raise Invalid("snapshot differs from its dump frame")
    except (Invalid, Unsupported) as exc:
        return dict(status="fail", checks=dict(checks, reason=str(exc)))
    return dict(status="pass", checks=checks)


def bound(limits):
    def apply():
        if sys.platform != "darwin":
            resource.setrlimit(resource.RLIMIT_AS, (limits["addressSpaceBytes"],) * 2)
        resource.setrlimit(resource.RLIMIT_FSIZE, (limits["outputBytes"],) * 2)
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    return apply


def llc_diagnostic(log):
    """Keep a bounded excerpt, preferring any ignored processor or feature."""
    import mmap
    with Path(log).open("rb") as stream:
        if not stream.read(1):
            return b""
        with mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
            start = max(0, data.find(b"not a recognized") - 256)
            return data[start:start + 1024]


def darwin_llc(argv, limits, **kwargs):
    """Darwin rejects finite RLIMIT_AS. Sample compiler RSS via libproc."""
    import ctypes

    class Usage(ctypes.Structure):
        # sys/resource.h, rusage_info_v0
        _fields_ = [("uuid", ctypes.c_ubyte * 16)] + [
            (name, ctypes.c_uint64) for name in (
                "utime", "stime", "idle_wakeups", "interrupt_wakeups", "pageins",
                "wired_size", "resident_size", "phys_footprint", "start_time", "exit_time")]

    usage = Usage()
    read = ctypes.CDLL(None, use_errno=True).proc_pid_rusage
    read.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(Usage)]
    deadline = time.monotonic() + limits["wallSeconds"]
    with subprocess.Popen(argv, **kwargs) as proc:
        try:
            while proc.poll() is None:
                if read(proc.pid, 0, ctypes.byref(usage)):
                    if proc.poll() is not None:
                        break
                    raise subprocess.SubprocessError(f"cannot read compiler RSS: errno {ctypes.get_errno()}")
                if usage.resident_size > limits["addressSpaceBytes"]:
                    raise CaptureLimit("residentBytes")
                left = deadline - time.monotonic()
                if left <= 0:
                    raise CaptureLimit("wallSeconds")
                try:
                    proc.wait(timeout=min(0.05, left))
                except subprocess.TimeoutExpired:
                    continue
        finally:
            if proc.poll() is None:
                proc.kill()
    return proc


def run_llc(argv, output, log, *, cwd=None, limits=LIMITS):
    """Run one compiler with bounded time, memory and output files."""
    with Path(output).open("wb") as out, Path(log).open("wb") as err:
        args = dict(stdin=subprocess.DEVNULL, stdout=out, stderr=err, cwd=cwd, preexec_fn=bound(limits))
        try:
            if sys.platform == "darwin":
                proc = darwin_llc(argv, limits, **args)
            else:
                proc = subprocess.run(argv, timeout=limits["wallSeconds"], **args)
        except subprocess.TimeoutExpired as exc:
            raise CaptureLimit("wallSeconds") from exc
    if any(Path(p).stat().st_size >= limits["outputBytes"] for p in (output, log)):
        raise CaptureLimit("outputBytes")
    if b"not a recognized" in llc_diagnostic(log):
        return proc.returncode or 1
    return proc.returncode


def compiler_identity(path):
    """Keep the compiler's own version separate from its build's VCS header."""
    path = Path(path).resolve()
    text = subprocess.run([path, "--version"], capture_output=True, text=True, timeout=30).stdout
    version = re.search(r"LLVM version (\S+).*", text)
    commits = re.findall(r"\b[0-9a-f]{40}\b", version[0]) if version else []
    with path.open("rb") as stream:
        sha = hashlib.file_digest(stream, "sha256").hexdigest()
    identity = dict(version=version and version[1], commit=commits[0] if len(commits) == 1 else None, sha256=sha,
                    targets=re.findall(r"^    (\S+) +- ", text, re.M),
                    build=[s.strip() for s in text.splitlines() if "build" in s.lower()])
    # Like target.tool_directory, trust a complete build tree. Never take
    # this revision from the IR tools, the model pin or a different llc.
    header = path.parent.parent / "include/llvm/Support/VCSRevision.h"
    if path.parts[-2:] == ("bin", "llc") and header.is_file() and version and len(commits) <= 1:
        data = header.read_bytes()
        lines = [line for line in data.splitlines() if line.startswith(b"#define LLVM_REVISION ")]
        if len(lines) == 1 and (m := re.fullmatch(rb'#define LLVM_REVISION R"\(([0-9a-f]{40})\)"', lines[0])):
            identity.update(vcsRevision=m[1].decode(), vcsHeaderSHA256=hashlib.sha256(data).hexdigest())
    return identity


def patch_name(text):
    """A file name of a patch header without quotes, time stamp and the usual one-character prefix."""
    text = text.partition("\t")[0]
    if len(text) > 1 and text[0] == text[-1] == '"':
        text = re.sub(rb"\\([0-7]{3})", lambda m: bytes([int(m[1], 8) & 255]), text[1:-1].encode()).decode(errors="replace")
    return re.sub(r"^[abciow12]/", "", text)  # a b, or diff.mnemonicPrefix. Another prefix stays in the name.


# A header of a patch that does not start its line, or a terminal color. Outside a hunk, this is a part of
# another form, for example a colored patch or a patch in a quotation.
FOREIGN = re.compile(r"\x1b|diff --(?:git|cc|combined) |@@ -\d+(?:,\d+)? \+\d+(?:,\d+)? @@")


def patch_files(diff):
    """Each file name in the headers of a Git patch, with any path prefix or none.

    The line counts of a hunk separate its content from the headers. A part
    that this reader cannot follow, for example a combined diff, a submodule, a
    colored or quoted patch, or a text without a file header, raises `Invalid`:
    a path could be missing.
    """
    lines, names, k, open_file = diff.split("\n"), [], 0, False
    while k < len(lines):
        line = lines[k].rstrip("\r")
        k += 1
        if line.startswith("diff --git "):
            rest, open_file = line[len("diff --git "):], False
            words, half = re.findall(r'"(?:[^"\\]|\\.)*"|\S+', rest), len(rest) // 2
            if len(words) != 2:  # A name with a space. The two names are equal, or the complete text stays.
                words = [rest[:half], rest[half + 1:]] if patch_name(rest[:half]) == patch_name(rest[half + 1:]) else [rest]
            names += map(patch_name, words)
        elif line.startswith("--- ") and k < len(lines) and lines[k].startswith("+++ "):
            names += [patch_name(line[4:]), patch_name(lines[k].rstrip("\r")[4:])]
            k, open_file = k + 1, True
        elif m := re.fullmatch(r"(?:rename|copy) (?:from|to) (.+)", line):
            names.append(patch_name(m[1]))
        elif (m := re.match(r"@@ -\d+(?:,(\d+))? \+\d+(?:,(\d+))? @@", line)) and open_file:
            old, new = (int(x or 1) for x in m.groups())
            while old or new:
                kind = lines[k][:1] if k < len(lines) else "end"
                if kind not in ("", " ", "\r", "-", "+", "\\"):
                    raise Invalid("hunk content")
                old, new, k = old - (kind not in ("+", "\\")), new - (kind not in ("-", "\\")), k + 1
                if old < 0 or new < 0:
                    raise Invalid("hunk line count")
        elif re.match(r"--- |\+\+\+ |@@|diff -|Submodule |index \S+ 160000$|(?:\w+ )+mode 160000$", line) or FOREIGN.search(line):
            raise Invalid("patch header " + line[:40])
    if diff.strip() and not names:
        raise Invalid("no file header")
    return names


def touched(diff):
    """Paths of a patch that can change the printed form or the opcode set. An unreadable patch counts as one."""
    try:
        return contract.sensitive(patch_files(diff))
    except Invalid:
        return [contract.UNREADABLE_PATCH]


def store(directory, data):
    """Keep one copy of each raw file under its digest."""
    sha = hashlib.sha256(data).hexdigest()
    folder = Path(directory) / "snapshots"
    folder.mkdir(exist_ok=True)
    if not (folder / sha).exists():
        (folder / sha).write_bytes(data)
    return sha


def fetch(directory, sha):
    """Find a stored raw file next to an evidence directory and verify it."""
    for folder in (Path(directory), *list(Path(directory).resolve().parents)[:3]):
        path = folder / "snapshots" / sha
        if path.is_file():
            data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != sha:
                raise Invalid("snapshot content differs from its digest")
            return data.decode()
    raise Invalid("missing snapshot " + sha)


def document(*, pairing, source, snapshots, pair, argv=(), compiler=None, manager="unknown", changed=(), structural=None,
             paths=(), limits=LIMITS):
    """A `Capture/v1` record. Its trust follows from the sensitive paths only (contract.capture_trust)."""
    return schema.stamp(
        "Capture/v1", pairing=pairing, source=source, argv=[list(map(str, a)) for a in argv], captureCompiler=compiler,
        modelPin=HEADER["llvm"], passManager=manager,
        snapshots={k: snapshots.get(k) or dict(missing="not captured") for k in SNAPSHOTS}, pairCheck=pair,
        structuralChecks=structural or {}, changedList=list(changed), limits=dict(limits),
        trust=contract.capture_trust(paths))


@lru_cache(maxsize=1)
def section_changes(before, after):
    request = dict(before=yaml_breaks(before), after=yaml_breaks(after))
    return native_run("mir-text", "sections", "", text=json.dumps(request))


def structural_checks(before, after, name):
    result = section_changes(before, after)
    if result.get("unavailable"):
        return dict(unavailable=True)
    return dict(sections=list(result["changes"].get(name, ())))
