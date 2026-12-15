"""Check the exported and materialized Add3 regions independently, offline."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from applications import BASELINE, OUT, TEST, digest
from candidates import PROVER, check, prove
from catalog import Graph, literal
from instances import check_frame
from worker import canonical, identity, require, unique

SOURCE = TEST / "AMDGPU/egraph-combiner-add3.mir"
TRIPLE = "amdgpu11.00"
FILES = [OUT / ("add3-" + tag) for tag in ("before.mir", "after.mir", "export.jsonl")]
REPORT = OUT / "add3.json"
OPS = ("G_ADD", "G_AND", "G_OR")


def check_original(row, definitions, output):
    # The two pinned inputs use named SSA registers allocated in definition order.
    # MRI counts using instructions, even when both operands read the same register.
    uses = Counter([output])
    inputs = {item["reg"]: item["id"] for item in row["inputs"]}
    ids = {}
    constants = {int(item["value"], 16): item["id"] for item in row["constants"]}
    require(len(constants) == len(row["constants"]), "duplicate constant")
    pending = []
    for i, (name, definition) in enumerate(definitions.items()):
        reg = f"%{i}"
        if definition is None:
            require(reg in inputs, "missing input register")
            ids[name] = inputs[reg]
        elif isinstance(definition, int):
            require(definition in constants, "missing constant")
            ids[name] = constants.pop(definition)
        else:
            op, left, right = definition
            uses.update({left, right})
            require(len(pending) < len(row["original"]), "missing instruction")
            node = row["original"][len(pending)]
            require(node["reg"] == reg and type(node["instr"]) is int and node["instr"] == i
                    and node["op"] == op and node["args"] == [ids[left], ids[right]]
                    and "flags" not in node, "original instruction")
            ids[name] = node["id"]
            pending.append((node, name))
    require(not constants and len(pending) == len(row["original"]), "extra original nodes")
    require(row["roots"][0]["reg"] == f"%{list(definitions).index(output)}", "output register")
    for node, name in pending:
        require(type(node["uses"]) is int and node["uses"] == uses[name], "original uses")


def body(lines, region=None):
    require(lines[0] == "bb.0:" and lines[1].startswith("liveins: ") and
            lines[-1] == "SI_RETURN implicit $vgpr0", "frame")
    inputs = lines[1][9:].split(", ")
    require(len(set(inputs)) == len(inputs) and all(re.fullmatch(r"\$[vs]gpr\d+", x)
            for x in inputs), "live-ins")
    definitions = {}
    values = {}
    for i, line in enumerate(lines[2:-2]):
        m = re.fullmatch(r"(%\w+):_\(s32\) = (.*)", line)
        require(m and m[1] not in values, "SSA definition")
        rhs = m[2]
        if i < len(inputs):
            require(rhs == "COPY " + inputs[i], "input order")
            definitions[m[1]] = None
            value = ["in", i, 32]
        elif c := re.fullmatch(r"G_CONSTANT i32 (\d+)", rhs):
            require(int(c[1]) < 2**31, "constant range")
            definitions[m[1]] = int(c[1])
            value = literal(32, int(c[1]))
        else:
            op = re.fullmatch(r"(G_\w+) (%\w+), (%\w+)", rhs)
            require(op and op[1] in OPS and op[2] in values and op[3] in values, "operand")
            definitions[m[1]] = op.groups()
            value = op[1], 32, [values[op[2]], values[op[3]]]
        values[m[1]] = value
    out = re.fullmatch(r"\$vgpr0 = COPY (%\w+)\(s32\)", lines[-2])
    require(out and out[1] in values, "output")
    if region is not None:
        check_original(region, definitions, out[1])
    return inputs, values[out[1]]


def exported(row, inputs):
    require(type(row["version"]) is int and row["version"] == 3 and
            type(row["bb"]) is int and row["bb"] == 0 and row["stage"] == "pre-legalizer"
            and row["triple"] == TRIPLE + "-amd-amdhsa" and row["profitable"] is True
            and row["refinement"] is False and row["blocker"] == "", "unsupported region")
    roots, = row["roots"]
    bindings = {}
    for i, item in enumerate(row["inputs"]):
        require(type(item["in"]) is int and item["in"] == i and item["type"] == "s32" and item["def"] == "COPY"
                and item["id"] not in bindings, "input type")
        bindings[item["id"]] = (i, item["reg"])
    require(sorted(r for _,r in bindings.values()) == [f"%{i}" for i in range(len(inputs))],
            "live-in mapping")
    for side in ("original", "optimized"):
        values = {}
        entries = row[side] if side == "optimized" else row["inputs"] + row["constants"] + row[side]
        for node in entries:
            require("flags" not in node, "unsupported flags")
            k = node["id"]
            require(type(k) is int and k >= 0 and k not in values, "invalid or duplicate node")
            require(set(node) & {"in","value","op","args"} in ({"in"},{"value"},{"op","args"}),
                    "ambiguous node")
            if "in" in node:
                require(k in bindings and type(node["in"]) is int, "invalid input")
                index, reg = bindings[k]
                require(index == node["in"], "input binding")
                value = ["in", int(reg[1:]), 32]
            else:
                require(node["type"] == "s32" and k not in bindings, "node type")
                if "value" in node:
                    require(re.fullmatch(r"0x[0-9A-Fa-f]{1,8}", node["value"]), "constant")
                    value = literal(32, int(node["value"],16))
                else:
                    require(type(node["args"]) is list and all(type(a) is int for a in node["args"]),
                            "invalid operands")
                    left, right = node["args"]
                    require(node["op"] in OPS and left in values and right in values, "edge")
                    value = node["op"], 32, [values[left], values[right]]
            values[k] = value
        root = roots[side]
        require(type(root) is int and root in values, "invalid root")
        if side == "original":
            require(any(n["id"] == root and n["reg"] == roots["reg"] for n in row[side]),
                    "wrong root register")
        yield values[root]


def frame(text):
    # Only unnamed virtual register declarations may be added outside bodies.
    text = re.sub(r"^body: +\|\n.*?^\.\.\.$", "body: |\n...", text, flags=re.M | re.S)
    return re.sub(r"^registers:(?:\n  - \{ id: \d+, class: _, preferred-register: '', flags: \[  \] \})+$",
                  "registers:       []", text, flags=re.M)


def couple_reads(count, trees):
    # Match the nth read of each live-in across the three rooted SSA graphs.
    # body and exported reuse the same tuple object for a definition's users.
    slots = {(i,0): i for i in range(count)}
    expected = None
    results = []
    for tree in trees:
        reads = Counter()
        definitions = {}

        def visit(t):
            op, w, args = t
            if op == "lit":
                return t
            if op == "in":
                i = w
                require(0 <= i < count and args == 32, "invalid live-in")
                key = (i, reads[i])
                reads[i] += 1
                return ["in", slots.setdefault(key, len(slots)), 32]
            if id(t) not in definitions:
                definitions[id(t)] = (op, w, [visit(arg) for arg in args])
            return definitions[id(t)]

        results.append(visit(tree))
        require(set(reads) == set(range(count)) and (expected is None or reads == expected),
                "changed live-in read count")
        expected = reads
    return list(slots), results


def statements(files):
    captures = []
    frames = []
    for path in files[:2]:
        text = path.read_text()
        frames.append(frame(text))
        rows = re.findall(r"^name: +(\w+)\n.*?^body: +\|\n(.*?)^\.\.\.", text, re.M | re.S)
        require(len(dict(rows)) == len(rows) == 7, "function inventory")
        for name, _ in rows:
            check_frame(text, name, TRIPLE)
        captures.append(dict(rows))
    require(frames[0] == frames[1], "changed Add3 frame")
    before, after = captures
    changed = sorted(k for k in before if before[k] != after[k])
    regions = [json.loads(line, object_pairs_hook=unique) for line in files[2].read_bytes().splitlines()]
    require(changed == ["add_constants","add_reassociate_banks"] == [r["fn"] for r in regions],
            "unaccounted materialization")
    for region in regions:
        name = region["fn"]
        ins, src = body([s.strip() for s in before[name].splitlines() if s.strip()], region)
        args, dst = body([s.strip() for s in after[name].splitlines() if s.strip()])
        original, selected = exported(region, ins)
        require(args == ins and original == src, "wrong original")
        slots, (src, selected, dst) = couple_reads(len(ins), [src, selected, dst])
        pairs = [(src,selected),(selected,src),(src,dst),(dst,src),(selected,dst),(dst,selected)]
        yield slots, Graph().dag([32]*len(slots), ["true"], pairs)


def validate(report, recheck=False, *, files=FILES):
    require(report["checker"] == identity() and report["prover"] == digest(PROVER)
            and report["compiler"] == digest(BASELINE) and
            report["inputs"] == [digest(p) for p in [SOURCE,*files]], "stale materialization")
    slots, jobs = zip(*statements(files))
    require(canonical(slots) == canonical(report["reads"]), "wrong live-in bindings")
    check(jobs, report["proofs"])
    if recheck:
        with TemporaryDirectory(dir=OUT) as tmp:
            fresh = [Path(tmp)/p.name for p in files]
            capture(fresh)
            compare_captures(files, fresh)
        require(canonical(prove(jobs)) == canonical(report["proofs"]), "changed Add3 proof")


def compare_captures(saved, fresh):
    for a, b in zip(saved, fresh, strict=True):
        require(a.read_bytes() == b.read_bytes(), "different fresh Add3 capture " + a.name)


def capture(files):
    files[2].unlink(missing_ok=True)
    for i, passes in enumerate(("none","gisel-egraph-combiner")):
        subprocess.run([BASELINE, "-mtriple=" + TRIPLE + "-amd-amdhsa", "-verify-machineinstrs",
                        "-run-pass=" + passes, "-gisel-egraph-mode=rewrite",
                        "-gisel-egraph-export=" + str(files[2]), SOURCE, "-o", files[i]],
                       check=True, timeout=30)
    subprocess.run([Path(os.environ["LLVM_BUILD_DIR"]) / "bin/FileCheck", SOURCE,
                    "--check-prefix=MIR", "--input-file=" + str(files[1])], check=True, timeout=30)


def run():
    with TemporaryDirectory(dir=OUT) as tmp:
        files = [Path(tmp)/p.name for p in FILES]
        checker, prover = identity(), digest(PROVER)
        capture(files)
        slots, jobs = zip(*statements(files))
        proofs = prove(jobs)
        require(proofs == prove(jobs), "materialization replay")
        report = dict(compiler=digest(BASELINE), checker=checker, prover=prover,
                      inputs=[digest(p) for p in [SOURCE,*files]], reads=slots, proofs=proofs)
        validate(report, files=files)
        manifest = Path(tmp)/REPORT.name
        manifest.write_bytes(canonical(report))
        for src, dst in zip(files, FILES, strict=True):
            src.replace(dst)
        manifest.replace(REPORT)
    print(len(proofs), "offline Add3 materializations replayed")


if __name__ == "__main__":
    run()
