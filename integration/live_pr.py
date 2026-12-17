"""Extract changed MIR tests at a pinned LLVM PR head without executing lit."""
from collections import Counter
import hashlib
import json
import re
import shlex
from urllib.parse import quote

import gisel
from mir import REGISTER, TYPE
from worker import require


def changed_lines(item, text):
    if item["status"] == "added":
        return None
    require(item.get("patch"), "missing MIR diff")
    lines = text.splitlines()
    changed = set()
    pos = 0
    for line in item["patch"].splitlines():
        if m := re.match(r"@@ -[\d,]+ \+(\d+)(?:,\d+)? @@", line):
            pos = int(m[1])
        elif line.startswith((" ", "+")):
            require(0 < pos <= len(lines) and lines[pos-1] == line[1:], "diff disagrees with head")
            if line.startswith("+"):
                changed.add(pos)
            pos += 1
    require(len(changed) == item["additions"], "incomplete MIR diff")
    return changed


def changed_functions(item, text, *, banked=False):
    changed = changed_lines(item, text)
    functions = gisel.functions(text, "dump", banked=banked)
    if changed is None:
        return functions
    selected = {}
    start = 1
    for doc in re.split(r"^--- *\n", text, flags=re.M):
        end = start + doc.count("\n")
        name = re.search(r"^name: +(.+?) *$", doc, re.M)
        if name and name[1] in functions and not changed.isdisjoint(range(start, end+1)):
            selected[name[1]] = functions[name[1]]
        start = end + 1
    return selected


def expected(lines, prefix, name):
    """Accept concrete CHECK/NEXT chains with only SSA-number captures."""
    regs = {}
    def capture(m):
        key = m[1]
        if m[2]:
            require(key not in regs, "redefined capture")
            regs[key] = "%check" + key
        require(key in regs, "unknown capture")
        return regs[key]

    pattern = re.compile(r";\s*" + re.escape(prefix) + r"(-[A-Z0-9-]+)?:\s*(.*)")
    checks = [m.groups() for line in lines if (m := pattern.fullmatch(line))]
    require(len(checks) >= 2 and checks[0] == ("-LABEL", "name: " + name),
            "missing MIR CHECK label")
    result = ["bb.0:"]
    for i, (kind, value) in enumerate(checks[1:]):
        require(kind == ("-NEXT" if i else None), "non-contiguous FileCheck pattern")
        if value == "{{  $}}":
            continue
        require("%check" not in value, "ambiguous capture")
        value = re.sub(r"\[\[(\w+)(:%\[0-9\]\+)?\]\]", capture, value)
        require("[[" not in value and "{{" not in value, "unsupported FileCheck pattern")
        result.append(value)
    return result


def normalize(lines):
    types = {}
    for line in lines:
        if m := re.match(rf"({REGISTER}):_\({TYPE}\) = ", line):
            types[m[1]] = m[2]
        if re.match(r"\$\w+ = COPY |G_STORE |%\w+:_\(\w+\) = G_(?:[ZS]EXT)?LOAD ", line):
            lhs, sep, rhs = line.partition(" = ")
            def typed(m):
                ty = types.get(m[1])
                require(ty and m[2] in (None, ty), "unknown or mistyped operand")
                return f"{m[1]}({ty})"
            operands = re.sub(rf"({REGISTER})(?:\({TYPE}\))?", typed, rhs if sep else line)
            line = lhs + sep + operands if sep else operands
        yield line


def extract(name, lines, prefix):
    require(lines, "missing SSA body")
    before = [s for s in lines if not s.startswith((";", "#"))]
    require(before and before[0].startswith("bb."), "missing input block")
    return list(normalize(before)), list(normalize(expected(lines, prefix, name)))


def pipeline(run):
    args = gisel.options(run, mir=True)
    tail = shlex.split(run.partition("|")[2])
    require(tail and tail[0] == "FileCheck" and tail.count("%s") == 1, "expected FileCheck")
    flags = [s for s in tail[1:] if s != "%s"]
    prefix = "CHECK"
    if flags:
        m = re.fullmatch(r"--?check-prefix(?:es)?=([\w-]+)", flags[0])
        require(len(flags) == 1 and m, "expected one check prefix")
        prefix = m[1]
    triple = next((x.split("=")[1] for x in args if x.startswith("-mtriple=")), "")
    arch = triple.partition("-")[0]
    layout = {"aarch64_be": "E", "aarch64": "e", "arm64": "e",
              "riscv64": "e", "riscv32": "e-p:32:32"}.get(arch, "")
    banked = "-run-pass=instruction-select" in args
    if banked:
        require(arch in ("aarch64", "arm64") and sum(x.startswith("-mtriple=") for x in args) == 1,
                "expected little-endian AArch64")
        require(not any("-neon" in x for x in args), "NEON disabled")
    return prefix, triple, layout, banked


def fpr_slice(name, lines, prefix):
    """Stop before the lane consumers, including any FP operations."""
    from models import neon_operands
    from selection import definitions, fpr_unmerge

    require(lines, "expected legalized, banked SSA input")
    before = [s for s in lines if not s.startswith((";", "#"))]
    require(before and re.fullmatch(r"bb\.\d+:", before[0]) and
            not any(s.startswith("bb.") for s in before[1:]), "expected one basic block")
    src = neon_operands(before[1:])
    dst = expected(lines, prefix, name)[1:]
    require(len(src) >= 3 and " = G_UNMERGE_VALUES " in src[2], "expected FPR unmerge")
    names = [r.partition(":")[0] for r in src[2].partition(" = ")[0].split(", ")]
    first = next((i for i, s in enumerate(dst) if re.search(r":fpr(?:8|16) = COPY ", s)), None)
    require(first is not None, "missing low lane copy")
    end = first + len(names)
    require(fpr_unmerge(src[:3], dst[:end]), "unmatched FPR lane extraction")
    outputs = definitions(dst[:end])[-len(names):]

    # Bind output order to uses even when FileCheck renames every virtual register.
    def uses(tail, regs):
        return [r for line in tail for r in re.findall(REGISTER, line) if r in regs]

    require(uses(src[3:], names) == names and uses(dst[end:], outputs) == outputs,
            "ambiguous or reordered lane uses")
    if src[3].startswith("$"):
        # The return may name a wider register, so stop at the scalar copies.
        low = "b" if ":fpr8 " in dst[first] else "h"
        for tail, regs in ((src[3:], names), (dst[end:], outputs)):
            copies = [f"${low}{i} = COPY {r}" for i, r in enumerate(regs)]
            require(tail[:-1] == copies and tail[-1] == src[-1] and
                    tail[-1].startswith("RET_ReallyLR "), "mismatched lane copies")
    rewrite = "\n".join(["banks aarch64", "bb.0:", *src[:3], "=>", "bb.0:", *dst[:end], ""])
    return rewrite, dict(scope="FPR lane extraction only", source=names, target=outputs)


def analyze(item, text, directory, cache):
    commands = list(gisel.runs(text, mir=True))
    require(commands, "no MIR pass RUN")
    for command in commands:
        result = dict(file=item["filename"], command=command, functions={})
        try:
            prefix, triple, layout, banked = pipeline(command)
            functions = changed_functions(item, text, banked=banked)
            require(functions, "no changed MIR functions")
        except ValueError as e:
            yield dict(result, status="UNSUPPORTED", reason=str(e))
            continue
        for name, lines in functions.items():
            try:
                if banked:
                    rewrite, boundary = fpr_slice(name, lines, prefix)
                else:
                    left, right = extract(name, lines, prefix)
            except ValueError as e:
                row = dict(status="UNSUPPORTED", reason=str(e))
            else:
                if banked:
                    row = gisel.refinement(directory, cache, rewrite)
                    row.update(status="SLICE_" + row["status"], boundary=boundary)
                else:
                    row = gisel.compare(left, right, directory, cache, False, layout,
                                        fixture=True, triple=triple, forward=True)
            result["functions"][name] = row
        yield result


def inspect(number, directory, cache):
    report = dict(source="MIR input vs head FileCheck expectation", forwardOnly=True, runs=[])
    files = gisel.pr_files(number, report)
    report["files"] = [item["filename"] for item in files]
    for item in files:
        path = item["filename"]
        if not path.startswith("llvm/test/CodeGen/") or not path.endswith((".mir", ".ll")):
            continue
        try:
            require(item["status"] != "removed", "test removed")
            require(path.endswith(".mir"), "IR test requires --base-llc and --head-llc")
            raw = gisel.github(f'contents/{quote(path)}?ref={report["head"]}', raw=True)
            saved = hashlib.sha256(raw).hexdigest() + ".input.mir"
            (directory/saved).write_bytes(raw)
            rows = list(analyze(item, raw.decode(), directory, cache))
            report["runs"].extend(dict(row, input=saved) for row in rows)
        except ValueError as e:
            report["runs"].append(dict(file=path, status="UNSUPPORTED", reason=str(e)))
    counts = Counter()
    for row in report["runs"]:
        if "status" in row:
            counts[row["status"]] += 1
        else:
            counts.update(r["status"] for r in row["functions"].values())
    if not counts:
        counts["UNSUPPORTED"] += 1
        report["reason"] = "no changed CodeGen tests"
    report["counts"] = counts
    return report


def run(args):
    directory = gisel.output_dir(args)
    cache = {}
    reports = [inspect(n, directory, cache) for n in dict.fromkeys(args.pr)]
    counts = sum((r["counts"] for r in reports), Counter())
    report = reports[0] if len(reports) == 1 else dict(prs=reports, counts=counts)
    (directory/"report.json").write_text(json.dumps(report, indent=2) + "\n")
    return dict(output=str(directory), counts=counts, uniqueDirections=len(cache))
