"""Capture llc snapshots and decide whether two of them form one pass instance."""
from collections import Counter
import hashlib
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

from analysis import MACHINE_END, MACHINE_HEADER, REG, mask_strings
from mir import Invalid, Unsupported
from region_graph import build_graph, flags_of, read_functions, verification_flags
from region_core import contract, schema
from region_core.graph.model import content_digest
from target import yaml_breaks
from worker import HEADER

SNAPSHOTS = ("base.before", "base.after", "patched.before", "patched.after")
SAFE = re.compile(r"[-\w.$]+")
# Capture trust of a patch that touches a sensitive file (contract.SENSITIVE). One rule for generation and replay.
UNTRUSTED = contract.UNTRUSTED_CAPTURE
LIMITS = dict(wallSeconds=30, addressSpaceBytes=32 << 30, outputBytes=512 << 20, testFiles=256, functions=4096)


class CaptureLimit(ValueError):
    pass


def check_names(text):
    """Refuse names that could forge a dump frame of another function."""
    text = yaml_breaks(text)
    names = re.findall(r"^name\s*:[ \t]*(.*?)[ \t]*$", text, re.M)
    names = [n[1:-1] if len(n) > 1 and n[0] == n[-1] and n[0] in "\"'" else n for n in names]
    names += re.findall(r'[@%]"([^"]*)"', text)
    names += re.findall(r"^\s*bb\.\d+\.([^\n(]*?)(?: \([^\n]*\))?:", text, re.M)
    for n in names:
        if n and not SAFE.fullmatch(n):
            raise Invalid("unsafe name in capture input: " + ascii(n[:80]))


def frames(text):
    """Split a log to machine dump frames. Text before the first one is ignored.

    The legacy pass manager prints `# *** IR Dump Before Name (arg) ***:`.
    The new one prints `; *** IR Dump Before Name on function ***`.
    """
    header = re.compile(r"^(?:# \*\*\* IR Dump (Before|After) (.+?) \(([^()]+)\) \*\*\*:"
                        r"|[;#] \*\*\* IR Dump (Before|After) (\S+) on (\S+) \*\*\*)[ \t]*$", re.M)
    marks = list(header.finditer(text))
    result = []
    for k, m in enumerate(marks):
        body = text[m.end():marks[k+1].start() if k + 1 < len(marks) else len(text)]
        # A truncated marker still identifies a machine dump. Skipping it
        # would let an earlier pair stand in for an incomplete log.
        markers = re.findall(r"^[^\S\n]*(# (?:Machine|End machine) code for function\b.*)$", body, re.M)
        if not markers:
            continue
        start = MACHINE_HEADER.fullmatch(markers[0].rstrip())
        end = MACHINE_END.fullmatch(markers[-1].rstrip())
        name = start[1] if start else ""
        complete = len(markers) == 2 and bool(name) and end is not None and name == end[1] and m[6] in (None, name)
        result.append(dict(index=k, position=m[1] or m[4], name=m[2] or m[5], id=m[3] or m[5], function=name,
                           manager="legacy" if m[1] else "new", text=body, complete=complete))
    return result


def instances(rows):
    """Pair frames of one log. Each Before needs its After right behind it."""
    if not rows:
        raise Invalid("no dump frame")
    result, count = [], Counter()
    for k in range(0, len(rows), 2):
        a, b = rows[k], rows[k+1] if k + 1 < len(rows) else None
        if not a["complete"] or not b or not b["complete"]:
            raise Invalid("incomplete dump frame")
        if a["manager"] != b["manager"] or b["index"] != a["index"] + 1:
            raise Invalid("non-adjacent or incompatible dump frames")
        if (a["position"], b["position"]) != ("Before", "After") or (a["id"], a["name"], a["function"]) != (
                b["id"], b["name"], b["function"]):
            raise Invalid("Before frame without its After frame")
        key = a["id"], a["function"]
        result.append(dict(id=a["id"], name=a["name"], function=a["function"], manager=a["manager"],
                           indices=[a["index"], b["index"]], occurrence=count[key], before=a["text"], after=b["text"]))
        count[key] += 1
    return result


def instruction_lines(function):
    return [x["text"] for x in function["body"] if "opcode" in x]


def program(function):
    """Content of one function, equal for both printed forms."""
    if flags_of(function)["selected"] and function["blocks"]:
        # MachineFunction::print repeats the register class on uses. MIRPrinter
        # prints it on definitions only. Expand YAML so a wrong class still fails.
        start = function["blocks"][0]["start"]
        lines = [item["text"] for item in function["body"][start:]]
        if isinstance(function["properties"], dict):
            classes = {m[1]: m[0] for line in lines if (m := re.match(r"(%\d+):\w+(?= = )", line))}
            lines = [re.sub(r"%\d+\b(?!:)", lambda m: classes.get(m[0], m[0]), line) for line in lines]
        return lines
    try:
        return content_digest(build_graph(function, "old"))
    except ValueError:
        blocks = [b["start"] for b in function["blocks"]]
        return [blocks, [re.sub(r"\s*;.*", "", x) for x in instruction_lines(function)]]


# The model llc, printing "KILL csr_NAME" with -print-regmask-num-regs=-1.
# Match all registers in order. Truncated output is not an identity.
MASKS = {
    "csr_64": "6e8678a82620f9002c9f5681257393b0b268b6341840c0e875088a5230c4f93d",
    "csr_32": "46073b2862bec808960cb99bb54254213e9934df54280b28164a076b63c8a9dd",
    "csr_aarch64_aapcs": "e490495c1a8e079acfee3941835f4566e344da2b667640a477d014bfce2a7870",
    "csr_darwin_aarch64_aapcs": "e490495c1a8e079acfee3941835f4566e344da2b667640a477d014bfce2a7870",
    "csr_amdgpu": "3776843ed18a086a02f9f8f747485d1c4377b04fd2f15f37b20ddb2facc069c0",
    "csr_amdgpu_gfx90ainsts": "e051ff09a9fd135d55bb2e54e91b711786e42e10aef73028ffa6e10ba390a8cf",
    "csr_amdgpu_si_gfx_gfx90ainsts": "53063950d975643808f3b4bc9715df6c595c0bc76623efe7b80293d2491762bb",
    "csr_amdgpu_si_gfx": "f2ea2d9c07f7befda8721b46f7fa78ccb312d0886d7292bb02141afd1cc2c6cf",
    "csr_o32": "68fbbe2813219790eacf0d3f0f158ba0723885ea8b918ba95e2d6bfe308145a6",
    "csr_n64": "99d59b651b4739bb0d3c2c698141d9ff1ce323a2fe9ee407bea4f1aba5a2b78e",
    "csr_ilp32_lp64": "898645a781455c2425c2f60609ff159cd7821d96573a532a160140ee47abab64",
    "csr_ilp32d_lp64d": "74f6ae692ec797c0756040c94250f50bc46057dfe7a7effbf7aeed15c69eb7d5",
    "csr_aapcs": "325d142641620c4352cb2c034efb591901a224426399f673ba023ff3b3d33da8",
}
MASK_OPERAND = re.compile(r"(?<!\S)(csr_\w+|<regmask (?:\$\w+ )*\$\w+>)(?=,|$)")


def printed_body(function):
    """A second, textual witness for instructions outside the graph model.

    Keep operands, labels, bundles, control flow and effects in order. Only
    remove printer annotations here, never from the input to the checker.
    """
    body = function["body"]
    if not function["blocks"]:
        raise Invalid("missing machine blocks")
    yaml = isinstance(function["properties"], dict)
    classes = {}
    if yaml:
        for row in function["properties"].get("registers", ()):
            if isinstance(row, dict) and "id" in row and "class" in row:
                classes["%" + row["id"]] = row["class"]
        for item in body:
            for operand in item.get("operands", ()):
                reg, cls = operand["register"], operand.get("classOrBank")
                if reg.startswith("%") and cls and operand["definition"] and classes.setdefault(reg, cls) != cls:
                    raise Invalid("conflicting register classes")
    lines = []
    for item in body[function["blocks"][0]["start"]:]:
        line = item["text"]
        if not yaml and "slotIndex" in item:
            line = line.partition("\t")[2].lstrip()
        if not yaml and line.startswith("predecessors:"):
            # Derived comment in MachineFunction::print.
            continue
        masked = mask_strings(line)
        end = masked.find(";")
        if end >= 0:
            line, masked = line[:end].rstrip(), masked[:end].rstrip()
        if yaml and "/*" in line:
            for comment in reversed(list(re.finditer(r" /\*[^*/]*\*/", masked))):
                line = line[:comment.start()] + line[comment.end():]
            masked = mask_strings(line)
        if not yaml:
            # Debugify attaches locations and synthetic debug uses inside
            # the pass, then removes them before writing the YAML snapshot.
            if re.fullmatch(r'DBG_VALUE (?:%\w+:\w+|\$\w+)(?:\([^()"]+\))?, \$noreg, !"\d+", '
                            r'!DIExpression\(\), debug-location !\d+', line):
                continue
            if loc := re.search(r", debug-location !\d+$", masked):
                line = line[:loc.start()]
        if yaml and "opcode" in item:
            # MIRPrinter omits the defining class on uses, even on named
            # registers and subregister operands. Require the exact class.
            for match in reversed(list(REG.finditer(masked))):
                cls = classes.get(match[1].partition(".")[0])
                if cls and not match[2]:
                    pos = match.end(1)
                    line = line[:pos] + ":" + cls + line[pos:]
        masks = []
        if item.get("registerMasks"):
            for m in reversed(list(MASK_OPERAND.finditer(mask_strings(line)))):
                token = m[1]
                if yaml:
                    digest = MASKS.get(token)
                    if not digest:
                        raise Invalid("unknown register mask")
                else:
                    digest = hashlib.sha256(token.encode()).hexdigest()
                masks.append(digest)
                line = line[:m.start()] + "<regmask>" + line[m.end():]
        if line:
            lines.append((line, tuple(masks)))
    return lines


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
    checks = {}
    try:
        if type(occurrence) is not int or occurrence < 0:
            raise Invalid("invalid occurrence")
        rows = frames(log)
        if any(not r["complete"] for r in rows):
            raise Invalid("incomplete dump frame")
        pipeline = list(passes) if passes is not None else ([first] if first == last else [first, last])
        if not pipeline or (passes is not None and not all(pipeline)):
            raise Invalid("empty pass list")
        if len(pipeline) == 1:
            pairs = [p for p in instances(rows) if p["function"] == name and pipeline[0] in (None, p["id"])]
            checks["frames"] = len(pairs)
            chosen = [p for p in pairs if p["occurrence"] == occurrence]
            if len(chosen) != 1:
                raise Invalid(f"occurrence {occurrence} of {len(pairs)}")
            if passes is not None:
                checks.update(indices=chosen[0]["indices"], passes=pipeline, occurrence=occurrence, scope="pass")
            a, b = chosen[0]["before"], chosen[0]["after"]
        else:
            # Endpoint-only logs can identify a range, never intermediate
            # passes. Explicit pipelines require both frames of every pass.
            pattern = [(p, pos) for p in pipeline for pos in ("Before", "After")]
            if passes is None:
                pattern = [pattern[0], pattern[-1]]
            selected = [r for r in rows if r["function"] == name]
            width = len(pattern)
            if len(selected) % width:
                raise Invalid("incomplete pipeline")
            runs = [selected[k:k + width] for k in range(0, len(selected), width)]
            for run in runs:
                if [(r["id"], r["position"]) for r in run] != pattern or len({r["manager"] for r in run}) != 1:
                    raise Invalid("unexpected pass order or manager")
                if any(r["index"] != run[0]["index"] + i for i, r in enumerate(run)):
                    raise Invalid("interleaved pipeline")
            if occurrence >= len(runs):
                raise Invalid(f"occurrence {occurrence} of {len(runs)}")
            run = runs[occurrence]
            checks.update(frames=len(selected), indices=[r["index"] for r in run], passes=pipeline,
                          occurrence=occurrence, scope="pipeline" if passes is not None else "range")
            a, b = run[0]["text"], run[-1]["text"]
        checks["before"] = same_function(before, a, name)
        checks["after"] = same_function(after, b, name)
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


def outside_body(text, name):
    """Sections of a YAML function that its instructions can refer to."""
    for doc in re.split(r"^--- *\n", yaml_breaks(text), flags=re.M)[1:]:
        if re.search(rf"^name: +{re.escape(name)} *$", doc, re.M):
            head = doc.partition("\nbody:")[0]
            found = {}
            for key in ("frameInfo", "fixedStack", "stack", "constants", "jumpTable", "liveins"):
                if m := re.search(rf"^{key}:(.*(?:\n[ -].*)*)", head, re.M):
                    found[key] = m[1].strip()
            return found
    return {}


def structural_checks(before, after, name):
    a, b = outside_body(before, name), outside_body(after, name)
    return dict(sections=sorted(k for k in a.keys() | b.keys() if a.get(k) != b.get(k)))
