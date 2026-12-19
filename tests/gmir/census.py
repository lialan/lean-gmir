"""Count which changed functions of the AMDGPU combiner tests are supported.

Usage: census.py LLVM_SOURCE LLC OUTPUT.json

For each test the first combiner RUN line gives one snapshot pair. The result
lists every changed function whose changed lines all use modeled operations,
in (path, function) order. The real fixtures come from that list by rule.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "integration"), str(ROOT / "region-core/python")]
from gisel import options, runs  # noqa: E402
from region_capture import CaptureLimit, compiler_identity, instruction_lines, pair_check, program, run_llc  # noqa: E402
from region_graph import opcode_table, read_functions  # noqa: E402
from mir import Invalid, Unsupported  # noqa: E402


def lines(function):
    """Changed-line candidates without register numbers."""
    return Counter(re.sub(r"%\d+", "%", s) for s in instruction_lines(function))


def opcode(line):
    m = re.search(r"(?:^| )((?:COPY|[A-Z][A-Z0-9]*_[A-Z0-9_]+|PHI)\b)(?: intpred\((\w+)\))?", line.partition(" = ")[2] or line)
    if not m:
        return None
    return m[1] + (":" + m[2] if m[2] else "")


def modeled(line):
    op = opcode(line)
    return op in opcode_table()["operations"] or op in ("G_CONSTANT", "G_PHI", "G_BR", "G_BRCOND") or line.startswith("$")


def capture(llc, path, flags, directory):
    """Return both snapshots and the log of one test."""
    cut = next(a for a in flags if a.startswith("-run-pass="))
    passes = cut.partition("=")[2].split(",")
    texts = {}
    for name, args in (("before", [*(a for a in flags if a != cut and "enable-rule" not in a), "-run-pass=none"]),
                       ("after", flags)):
        if run_llc([llc, *args, "-o", "-", path], directory / name, directory / (name + ".err")):
            raise Unsupported("llc failed")
        texts[name] = (directory / name).read_text()
    if run_llc([llc, *flags, "-print-before=" + passes[0], "-print-after=" + passes[-1], "-o", "/dev/null", path],
               directory / "sink", directory / "log"):
        raise Unsupported("llc failed")
    texts["log"] = (directory / "log").read_text(errors="replace")
    return texts, passes


def combiner_run(text):
    for line in runs(text, True):
        if re.search(r"run-pass[= ]\S*combiner", line):
            return line
    return None


def one(llc, root, path):
    row = dict(file=str(path.relative_to(root)), functions=0, changed=0, supported=[], failed=None)
    ops = {}
    line = combiner_run(path.read_text())
    if line is None:
        return None
    try:
        with tempfile.TemporaryDirectory() as tmp:
            texts, passes = capture(llc, path, options(line, True), Path(tmp))
        left, right = read_functions(texts["before"]), read_functions(texts["after"])
    except (Invalid, Unsupported, CaptureLimit, ValueError, StopIteration) as exc:
        return dict(row, failed=str(exc)[:200], run=line), ops
    for name in sorted(left.keys() & right.keys()):
        row["functions"] += 1
        a, b = lines(left[name]), lines(right[name])
        changed = [*(a - b).elements(), *(b - a).elements()]
        if not changed or program(left[name]) == program(right[name]):
            continue
        row["changed"] += 1
        if not all(map(modeled, changed)):
            ops.update(Counter(opcode(x) or x for x in changed if not modeled(x)))
            continue
        if {opcode(x) for x in changed} <= {"COPY"}:
            # Only a dead or coalesced copy changed, so no operation did.
            continue
        pair = pair_check(texts["before"], texts["after"], texts["log"], name, first=passes[0], last=passes[-1])
        row["supported"].append(dict(function=name, opcodes=sorted({opcode(x) or "$" for x in changed}),
                                     blocks=len(left[name]["blocks"]), pairCheck=pair["status"],
                                     banked="(" in "".join(re.findall(r"%\d+:[sv]gpr\(", texts["before"]))))
    return dict(row, run=line), ops


def main(source, llc, output):
    root = Path(source)
    paths = sorted((root / "llvm/test/CodeGen/AMDGPU").rglob("*.mir"))
    with ThreadPoolExecutor(8) as pool:
        found = [x for x in pool.map(lambda p: one(llc, root, p), paths) if x]
    rows = [r for r, _ in found]
    missing = Counter()
    for _, ops in found:
        missing.update(ops)
    supported = [dict(file=r["file"], **f) for r in rows for f in r["supported"]]
    total = dict(files=len(rows), functions=sum(r["functions"] for r in rows), changed=sum(r["changed"] for r in rows),
                 supported=len(supported), failed=[dict(file=r["file"], reason=r["failed"]) for r in rows if r["failed"]])
    Path(output).write_text(json.dumps(dict(compiler=compiler_identity(llc), totals=total, supported=supported,
                                            unsupportedOpcodes=dict(missing.most_common(40))), indent=1) + "\n")
    print(json.dumps(total, indent=1))


if __name__ == "__main__":
    main(*sys.argv[1:])
