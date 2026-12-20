"""Capture llc snapshots and decide whether two of them form one pass instance."""
from collections import Counter
import hashlib
from pathlib import Path
import re
import resource
import subprocess

from mir import Invalid, Unsupported
from region_graph import build_graph, read_functions
from region_core import schema
from region_core.graph.model import content_digest
from worker import HEADER

SNAPSHOTS = ("base.before", "base.after", "patched.before", "patched.after")
SAFE = re.compile(r"[-\w.$]+")
# Capture trust of a patch that touches one of the files below.
UNTRUSTED = "pr-modified-format-or-opcodes"
LIMITS = dict(wallSeconds=30, addressSpaceBytes=32 << 30, outputBytes=512 << 20, testFiles=256, functions=4096)
# A change to one of these files can change how every later snapshot reads.
SENSITIVE = ("MIRPrinter", "MIParser", "MachineVerifier", "LowLevelType", "GenericOpcodes.td", "TargetOpcodes.def")


class CaptureLimit(ValueError):
    pass


def check_names(text):
    """Refuse names that could forge a dump frame of another function."""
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
        start = re.findall(r"^# Machine code for function (.+?):(?: .*)?$", body, re.M)
        end = re.findall(r"^# End machine code for function (.+)\.$", body, re.M)
        if not start and not end:
            continue
        complete = len(start) == len(end) == 1 and start == end and m[6] in (None, *start)
        result.append(dict(index=k, position=m[1] or m[4], name=m[2] or m[5], id=m[3] or m[5], function=start[0] if start else "",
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
    try:
        return content_digest(build_graph(function, "old"))
    except ValueError:
        blocks = [b["start"] for b in function["blocks"]]
        return [blocks, [re.sub(r"\s*;.*", "", x) for x in instruction_lines(function)]]


def same_function(yaml_text, frame_text, name):
    left, right = read_functions(yaml_text).get(name), read_functions(frame_text).get(name)
    return left is not None and right is not None and program(left) == program(right)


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
        resource.setrlimit(resource.RLIMIT_AS, (limits["addressSpaceBytes"],) * 2)
        resource.setrlimit(resource.RLIMIT_FSIZE, (limits["outputBytes"],) * 2)
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    return apply


def run_llc(argv, output, log, *, cwd=None, limits=LIMITS):
    """Run one compiler with bounded time, memory and output files."""
    with Path(output).open("wb") as out, Path(log).open("wb") as err:
        try:
            proc = subprocess.run(argv, stdin=subprocess.DEVNULL, stdout=out, stderr=err, cwd=cwd,
                                  timeout=limits["wallSeconds"], preexec_fn=bound(limits))
        except subprocess.TimeoutExpired as exc:
            raise CaptureLimit("wallSeconds") from exc
    if any(Path(p).stat().st_size >= limits["outputBytes"] for p in (output, log)):
        raise CaptureLimit("outputBytes")
    if b"not a recognized" in Path(log).read_bytes()[:1 << 16]:
        return proc.returncode or 1
    return proc.returncode


def compiler_identity(path):
    """Name the compiler that produced a snapshot. An unknown commit is null."""
    text = subprocess.run([path, "--version"], capture_output=True, text=True, timeout=30).stdout
    version = re.search(r"LLVM version (\S+)", text)
    commit = re.search(r"\b([0-9a-f]{40})\b", text)
    with Path(path).open("rb") as stream:
        sha = hashlib.file_digest(stream, "sha256").hexdigest()
    return dict(version=version and version[1], commit=commit and commit[1], sha256=sha,
                targets=re.findall(r"^    (\S+) +- ", text, re.M),
                build=[s.strip() for s in text.splitlines() if "build" in s.lower()])


def touched(diff):
    """Paths of a patch that can change the printed form or the opcode set."""
    paths = re.findall(r"^(?:\+\+\+ b/|--- a/|rename (?:from|to) )(.+)$", diff, re.M)
    return sorted({p for p in paths if any(s in p for s in SENSITIVE)})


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
             trust="local-files", paths=None, limits=LIMITS):
    extra = dict(paths=paths) if paths else {}
    return schema.stamp(
        "Capture/v1", pairing=pairing, source=source, argv=[list(map(str, a)) for a in argv], captureCompiler=compiler,
        modelPin=HEADER["llvm"], passManager=manager,
        snapshots={k: snapshots.get(k) or dict(missing="not captured") for k in SNAPSHOTS}, pairCheck=pair,
        structuralChecks=structural or {}, changedList=list(changed), limits=dict(limits),
        trust=dict(capture=trust, **extra))


def outside_body(text, name):
    """Sections of a YAML function that its instructions can refer to."""
    for doc in re.split(r"^--- *\n", text, flags=re.M)[1:]:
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
