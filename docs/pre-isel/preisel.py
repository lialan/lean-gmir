"""Freeze compiler fixtures and their structural inventory. Never invoke the verifier."""
from collections import Counter
from graphlib import CycleError, TopologicalSorter
import json
import lzma
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "integration"), str(ROOT / "region-core/python")]
from docs.gfx1250 import capture
from docs.gfx1250.capture import sha
from docs.phase28.workloads import functions
from region_core import profiles
from region_core.canon import RegionError

HERE = Path(__file__).resolve().parent
HISTORY = ROOT / "tests/gmir/fixtures/corpus5.tar.xz"
LLVM = "llvm/test/CodeGen/AMDGPU/GlobalISel"
TARGET = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-mattr=+wavefrontsize32"]
PIPELINE = ("amdgpu-prelegalizer-combiner", "legalizer", "amdgpu-postlegalizer-combiner",
            "amdgpu-reg-bank-select", "amdgpu-regbank-combiner")
PASSES = {*PIPELINE, "reg-bank-select", "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize",
          "amdgpu-reg-bank-legalize", "amdgpu-global-isel-divergence-lowering", "localizer",
          "legalizer,amdgpu-prelegalizer-combiner"}
SIDES = ("before", "after")
GROUPS = ("changed", "unchanged", "invalid", "noncomparable")
SCOPES = ("integer", "fixed-vector", "exact-fp", "ordinary-memory-pointer")

# Signature and effect classes from the pinned IntrinsicsAMDGPU.td. Untyped
# LLTs can hide both FP inputs (class) and FP results (interp.mov).
FP_INTRINSICS = {
    "class", "cvt.pkrtz", "div.fixup", "div.fmas", "div.scale", "fma.legacy", "fmed3", "fmul.legacy",
    "interp.mov", "interp.p1", "interp.p1.f16", "interp.p2", "interp.p2.f16", "lds.param.load",
}
APPROXIMATE = {"cos", "exp2", "fdiv.fast", "log", "rcp", "rcp.legacy", "rsq", "rsq.clamp", "sin", "sqrt"}
EXPORTS = {"exp", "exp.compr", "exp.row"}
HARDWARE_EFFECTS = {
    "kill", "live.mask", "wqm.demote", "s.get.waveid.in.workgroup", "s.getreg",
    "s.memrealtime", "s.memtime", "s.sendmsg", "s.sendmsghalt",
}


def intrinsic_id(arguments):
    for arg in arguments:
        if match := re.fullmatch(r"intrinsic\(@llvm\.amdgcn\.([\w.]+)\)", arg):
            return match[1]
    return None


def packed(path, doc):
    path.write_bytes(lzma.compress(json.dumps(doc, separators=(",", ":"), sort_keys=True).encode()))


def unpack(path):
    return json.loads(lzma.decompress(path.read_bytes()))


def pass_list(command):
    """Read only the pass names. Never forward lit arguments to llc."""
    args = iter(shlex.split(command))
    stages = []
    for arg in args:
        if arg == "-run-pass":
            stages.append(next(args))
        elif arg.startswith("-run-pass="):
            stages.append(arg.split("=", 1)[1])
    return ",".join(stages)


def requests(sources):
    for path, text in sorted(sources.items()):
        if path.endswith(".ll"):
            stages = PIPELINE
        else:
            runs = re.findall(r"^# RUN: *(.*)$", text, re.M)
            commands = "\n".join(runs).replace("\\\n", " ")
            stages = sorted(PASSES.intersection(pass_list(line) for line in commands.splitlines()))
        for stage in stages:
            yield path, stage


def arguments(path, stage, side):
    if path.endswith(".ll"):
        cut = ["-global-isel=1", "-global-isel-abort=1", f"-stop-{side}={stage}", "-x", "ir"]
    else:
        cut = ["-global-isel-abort=0", "-run-pass=" + ("none" if side == "before" else stage), "-x", "mir"]
    return [*TARGET, *cut, "-", "-o", "-"]


def compiler(llc, argv, text):
    result = subprocess.run([llc, *argv], input=text.encode(), capture_output=True)
    diagnostic = result.stderr.decode(errors="replace").splitlines()
    error = next((s.strip() for s in diagnostic if re.search(r"error:|Bad machine code|Assertion |LLVM ERROR", s, re.I)),
                 next((s.strip() for s in diagnostic if s.strip()), "no diagnostic"))
    return result.stdout.decode() if not result.returncode else "", dict(
        exit=result.returncode, reason=error if result.returncode else None)


def split(text):
    header, docs = functions(text)
    return {name: header + doc for name, doc in docs.items()}


def machine(llc, text):
    return compiler(llc, [*TARGET, "-run-pass=none", "-verify-machineinstrs", "-x", "mir", "-", "-o", os.devnull], text)[1]


def collect(llc, path, stage, text):
    result = {}
    for side in SIDES:
        args = arguments(path, stage, side)
        data, log = compiler(llc, args, text)
        again, other = compiler(llc, args, text)
        if (data, log) != (again, other):
            raise ValueError(f"capture changed: {path} {stage} {side}")
        if not data and not log["exit"]:
            raise ValueError(f"empty capture: {path} {stage} {side}")
        checks = {name: machine(llc, part) for name, part in split(data).items()}
        result[side] = dict(argv=args, text=data, repeatSHA256=sha(again.encode()), log=log, verifier=checks)
    return result


def freeze(tree, dest):
    """Read only the pinned Git objects. Preserve failed attempts and never execute RUN lines."""
    dest.mkdir(parents=True)
    llc = os.environ["GMIR_LLC"]
    tools = capture.toolchain(llc, os.environ["GMIR_IR_TOOLS"])
    git = ["git", "-C", tree]
    paths = subprocess.check_output([*git, "ls-tree", "-r", "--name-only", capture.PIN, LLVM], text=True)
    sources = {p: subprocess.check_output([*git, "show", capture.PIN + ":" + p]).decode()
               for p in paths.splitlines() if p.endswith(".mir")}
    sources["docs/pre-isel/kernels.ll"] = (HERE / "kernels.ll").read_text()
    records = []
    for path, stage in requests(sources):
        print(path, stage, flush=True)
        pair = collect(llc, path, stage, sources[path])
        records.append(dict(path=path, stage=stage, **pair))
    packed(dest / "captures.json.xz", dict(compiler=tools, sources=sources, records=records))


def historical(folder, dest):
    """Import only provenance and old answers. The archived snapshots already live in the tree."""
    summary = (folder / "summary.json").read_bytes()
    old = json.loads(summary)
    runs = {}
    with tarfile.open(HISTORY) as files:
        for path in sorted(folder.glob("*/meta.json")):
            key = path.parent.name
            for side in SIDES:
                member = f"{key}/{side}.mir"
                if files.extractfile(member).read() != (folder / member).read_bytes():
                    raise ValueError("historical bytes changed: " + member)
            runs[key] = json.loads(path.read_bytes())["run"]
    packed(dest / "history.json.xz", dict(summarySHA256=sha(summary), runs=runs, failures=old["failedFiles"],
                                          measurements=old["rows"]))


def archives():
    """Yield the existing control populations separately from the new pass captures."""
    history = unpack(HERE / "history.json.xz")
    with tarfile.open(HISTORY) as files:
        for key, run in history["runs"].items():
            stage = pass_list(run)
            texts = [files.extractfile(f"{key}/{side}.mir").read().decode() for side in SIDES]
            yield dict(population="history", source=f"{LLVM}/{key}.mir", sourceSHA256=sha(texts[0].encode()),
                       stage=stage, command=run, origin=key), texts
    ledger = json.loads((capture.DOCS / "cases.json").read_bytes())
    with tarfile.open(capture.DOCS / "snapshots.tar.xz") as files:
        for group in ("cases", "companions", "misses", "upstream"):
            for pair in ledger[group]:
                left, right = [ledger["snapshots"][pair[s]] for s in SIDES]
                texts = [files.extractfile(pair[s] + ".mir").read().decode() for s in SIDES]
                yield dict(population="opcode-" + group, origin=pair["id"], source=left["input"],
                           sourceSHA256=left["inputSHA256"], stage=pair.get("stage", right["runPass"]),
                           command=[left["runPass"], right["runPass"]], expected=pair.get("expected"),
                           rationale=pair.get("rationale", pair.get("reason")), refusal=pair.get("refusal")), texts


def pairs(doc):
    """Keep the embedded module and exactly one unedited MachineFunction on each available side."""
    for record in doc["records"]:
        path, stage = record["path"], record["stage"]
        source = doc["sources"][path]
        ir = path.endswith(".ll")
        names = re.findall(r"^define .*?@([\w.]+)\(" if ir else r"^name:\s+(\S+)", source, re.M)
        if not names or len(set(names)) != len(names):
            raise ValueError(f"missing or repeated source function in {path}")
        sides = [record[s] for s in SIDES]
        parts = [split(s["text"]) for s in sides]
        for name in sorted(set(names).union(*parts)):
            meta = dict(population="kernels" if ir else "llvm", source=path, sourceSHA256=sha(source.encode()),
                        origin=Path(path).stem, stage=stage, command=[s["argv"] for s in sides],
                        machineVerifier=[s["verifier"].get(name, s["log"]) for s in sides])
            yield meta, name, [part.get(name, "") for part in parts]
    for meta, texts in archives():
        parts = [split(text) for text in texts]
        for name in sorted(set.union(*(set(p) for p in parts))):
            yield meta, name, [p.get(name, "") for p in parts]


def output_copies(function):
    """Mirror the fixture-end exit in region_graph for blocks without successors."""
    end = len(function["body"])
    for block in reversed(function["blocks"]):
        body = function["body"][block["start"]:end]
        end = block["start"]
        if block["successors"] or block["successorSource"] == "partial":
            continue
        outputs = {}
        for item in reversed(body):
            if "opcode" not in item:
                continue
            dest = item["text"].partition(" = ")[0]
            if item["opcode"] != "COPY" or not re.fullmatch(r"\$\w+", dest):
                break
            outputs.setdefault(dest, item["text"])
        for reg in sorted(outputs):
            yield outputs[reg]


def facts(text, name):
    """Index printed register types, including uses for which MIRPrinter elides the type."""
    import analysis
    from region_graph import flags_of, read_functions
    import target

    if not text:
        return None
    function = read_functions(text)[name]
    desc = target.describe(text)
    attrs = desc["functions"][name]["attributes"]
    registers = function["registers"]
    types = {v["type"] for v in registers.values() if v.get("type")}
    spaces = {int(n) for t in types for n in re.findall(r"\bp(\d+)\b", t)}
    instructions, exits = [], []
    for item in function["body"]:
        if "opcode" not in item:
            continue
        op = item["opcode"]
        mem = item["text"].partition(" :: ")[2]
        if mem:
            spaces.update(int(x) for x in re.findall(r"addrspace (\d+)", mem))
            types.update(re.findall(r"\(" + analysis.DUMP_TYPE + r"\)", mem))
        intrinsic = intrinsic_id(item["arguments"])
        if intrinsic == "lds.direct.load":
            spaces.add(3)  # The LDS address is packed in M0, with no printed pointer LLT.
        if (op.startswith(("S_ENDPGM", "SI_RETURN", "S_SETPC", "RETURN")) or mem
                or intrinsic in EXPORTS or intrinsic == "lds.direct.load"):
            exits.append(item["text"])
        inputs, outputs = [], []
        for operand in item["operands"]:
            reg = operand["register"]
            entry = registers.get(reg, {})
            (outputs if operand["definition"] else inputs).append(entry.get("type") or reg)
        instructions.append(dict(opcode=op, inputs=inputs, outputs=outputs, flags=item["flags"],
                                 arguments=item["arguments"], memory=mem))
    exits.extend(output_copies(function))
    blocks = {b["name"]: [s.partition("(")[0] for s in b["successors"]] for b in function["blocks"]}
    try:
        TopologicalSorter({b: [v.removeprefix("%") for v in edges] for b, edges in blocks.items()}).prepare()
        flow = "straight-line" if len(blocks) == 1 else "acyclic"
    except CycleError:
        flow = "cyclic"
    return dict(triple=desc["triple"], cpu=attrs.get("target-cpu"), features=attrs.get("target-features"),
                representation=flags_of(function), blocks=blocks, controlFlow=flow,
                observations=exits, instructions=instructions,
                scalarTypes=sorted(t for t in types if not t.startswith("<")),
                vectorTypes=sorted(t for t in types if t.startswith("<")), addressSpaces=sorted(spaces))


def group(meta, texts, sides):
    for key, check in zip(SIDES, meta.get("machineVerifier", [])):
        if check["exit"]:
            return "invalid", f'{key}: {check["reason"]}'
    for key, side in zip(SIDES, sides):
        if not side or not side["instructions"]:
            return "noncomparable", f"missing {key} body"
        try:
            profiles.representation(side["representation"])
        except RegionError as exc:
            return "noncomparable", f"{key}: {exc}"
        if meta["population"] in ("llvm", "kernels") and (
                side["triple"] != "amdgcn-amd-amdhsa" or side["cpu"] != "gfx1250"
                or "+wavefrontsize32" not in (side["features"] or "").split(",")):
            return "noncomparable", f"unexpected {key} target"
    if any(sides[0][f] != sides[1][f] for f in ("triple", "cpu", "features")):
        return "noncomparable", "incompatible machines"
    bodies = [tuple(line.strip() for line in t.partition("\nbody:")[2].splitlines()[1:] if line.strip()) for t in texts]
    if bodies[0] == bodies[1]:
        return "unchanged", "identical printed bodies"
    return "changed", "different printed bodies"


def scope(sides):
    """Overlapping content classes, independent of importer coverage or proof success."""
    present = [s for s in sides if s]
    ops = {i["opcode"] for s in present for i in s["instructions"]}
    spaces = {n for s in present for n in s["addressSpaces"]}
    types = {t for s in present for t in s["scalarTypes"] + s["vectorTypes"]}
    ids = [{name for i in s["instructions"] if (name := intrinsic_id(i["arguments"]))} for s in present]
    intrinsics = set().union(*ids)
    effects = " ".join(i["memory"] + " " + " ".join(i["arguments"]) for s in present for i in s["instructions"])
    exclusions = []
    if any(re.search(r"vscale|\b(?:ppcf128|f80|f128)\b", t) for t in types):
        exclusions.append("scalable or extended format")
    if (any("ATOMIC" in op or op == "G_FENCE" for op in ops)
            or any(name.startswith(("ds.gws.", "ds.ordered.")) for name in intrinsics)
            or re.search(r"\b(volatile|atomic|monotonic|acquire|release|acq_rel|seq_cst|unordered)\b|barrier", effects)):
        exclusions.append("ordered effect")
    if intrinsics & EXPORTS:
        exclusions.append("export to inaccessible memory")
    if intrinsics & HARDWARE_EFFECTS:
        exclusions.append("hardware state or message effect")
    if spaces - {0, 1, 3, 4, 5} or any("BUFFER" in op or "IMAGE_" in op for op in ops) or ".buffer." in effects:
        exclusions.append("resource or other address space")
    # Classify the source task. An integer division lowered through reciprocal
    # estimates remains an integer obligation, including the whole lowering.
    original = present[0]["instructions"] if present else []
    source_ops = {i["opcode"] for i in original}
    source_ids = ids[0] if ids else set()
    if source_ids & APPROXIMATE or any(
            re.match(r"G_F(?:SIN|COS|TAN|A(?:COS|SIN|TAN)|EXP|LOG|POW)", op)
            or op.startswith(("G_AMDGPU_RSQ", "G_AMDGPU_RCP")) for op in source_ops):
        exclusions.append("approximate math")
    if exclusions:
        return [], exclusions
    original_types = present[0]["scalarTypes"] + present[0]["vectorTypes"] if present else []
    fp = any(re.search(r"\b(?:bf16|f\d+)\b", t) for t in original_types) or any(
        op.startswith(("G_F", "G_STRICT_F", "G_IS_FPCLASS", "G_SITOFP", "G_UITOFP", "G_INTRINSIC_ROUND",
                       "G_INTRINSIC_TRUNC", "G_AMDGPU_FMED", "G_AMDGPU_FMIN", "G_AMDGPU_FMAX",
                       "G_AMDGPU_CLAMP", "G_AMDGPU_CVT_F", "G_VECREDUCE_F"))
        and op not in {"G_FREEZE", "G_FRAME_INDEX", "G_FSHL", "G_FSHR", "G_FENCE"} for op in source_ops
    ) or bool(source_ids & FP_INTRINSICS) or any(
        name.startswith(("mfma.f32.", "mfma.f64.", "smfmac.f32.")) for name in source_ids)
    memory = bool(spaces) or any(i["memory"] for s in present for i in s["instructions"])
    classes = []
    if not fp and not memory and ops:
        classes.append("integer")
    if any(t.startswith("<") for t in types):
        classes.append("fixed-vector")
    if fp:
        classes.append("exact-fp")
    if memory:
        classes.append("ordinary-memory-pointer")
    return classes, []


def inventory(doc):
    for meta, name, texts in pairs(doc):
        if not all(texts):
            raise ValueError(f"missing snapshot for {name} in {meta['source']}")
        sides = [facts(t, name) for t in texts]
        category, why = group(meta, texts, sides)
        classes, excluded = scope(sides)
        uid = "/".join((meta["population"], meta["origin"], meta["stage"], name))
        yield dict(meta, id=uid, function=name, group=category, classification=why, scopes=classes,
                   exclusions=excluded, before=sides[0], after=sides[1],
                   inputSHA256=[sha(t.encode()) for t in texts])


def denominators(rows):
    tables = {}
    for pop in sorted({r["population"] for r in rows} | {"gfx1250"}):
        subset = [r for r in rows if r["population"] in (("llvm", "kernels") if pop == "gfx1250" else (pop,))]
        groups = Counter(r["group"] for r in subset)
        changed = [r for r in subset if r["group"] == "changed"]
        tables[pop] = dict(total=len(subset), groups={g: groups[g] for g in GROUPS},
                           unfiltered=len(changed), **{k: sum(k in r["scopes"] for r in changed) for k in SCOPES})
    return tables


def product():
    import dependencies
    from worker import digest
    return dict(checkerFilesSHA256=digest(dependencies.checker_files()), searchSHA256=dependencies.search_digest())


def load():
    ledger = json.loads((HERE / "coverage.json").read_bytes())
    for path, expected in ledger["files"].items():
        if sha((ROOT / path).read_bytes()) != expected:
            raise ValueError("changed frozen file " + path)
    rows = unpack(HERE / "functions.json.xz")
    if len(rows) != len({row["id"] for row in rows}) or denominators(rows) != ledger["denominators"]:
        raise ValueError("changed function inventory")
    by_id = {row["id"]: row for row in rows}
    for key, expected in ledger["retained"].items():
        if "expected" in by_id[key]:
            raise ValueError("duplicate expectation " + key)
        by_id[key]["expected"] = expected
    return ledger, rows


if __name__ == "__main__":
    command, *args = sys.argv[1:]
    if command == "capture":
        freeze(args[0], Path(args[1]))
    elif command == "history":
        historical(Path(args[0]), Path(args[1]))
    elif command == "index":
        records = list(inventory(unpack(Path(args[0]) / "captures.json.xz")))
        packed(Path(args[0]) / "functions.json.xz", records)
        print(json.dumps(denominators(records), indent=2))
    else:
        raise SystemExit("capture LLVM OUT | history CORPUS OUT | index OUT")
