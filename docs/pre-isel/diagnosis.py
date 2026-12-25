"""Describe measured obstacles without running the product or changing any frozen classification."""
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import re
import sys

import preisel
import families

OWNERS = {op.name: family.name for family in families.FAMILIES for op in (*family.operations, *family.choices)}


def ordered_accesses(side):
    """Report implicit GDS locations missing from the immutable Stage A facts."""
    extra = []
    for k, ins in enumerate(side["instructions"]):
        name = preisel.intrinsic_id(ins["arguments"])
        if name in ("ds.ordered.add", "ds.ordered.swap"):
            extra.append(f"instruction {k} llvm.amdgcn.{name} ordered read/write AS2 M0 {ins['arguments'][1]}")
    if not extra:
        return side
    return dict(side, addressSpaces=sorted({2, *side["addressSpaces"]}),
                observations=side["observations"] + extra)


def field_cause(ins):
    """Describe a measured type gap and the applicable Close rule, without assuming a layout."""
    whole = ins["inputs"][0]
    part = ins["inputs"][1] if ins["opcode"] == "G_INSERT" else ins["outputs"][0]
    offset = int(ins["arguments"][-1])
    field = f"{ins['opcode']} {whole} field {part} at bit {offset}"
    if "p" in whole + part:
        reason = ("pointer and vector combination outside integer lane rule" if "<" in whole + part
                  else "requires integral pointer layout")
    elif not whole.startswith("<"):
        if int(whole[1:]) <= 256:
            return None
        reason = "scalar container exceeds field width limit"
    else:
        width = int(re.fullmatch(r"<\d+ x [is](\d+)>", whole)[1])
        bits = int(re.search(r"[is](\d+)", part)[1])
        if offset % width:
            reason = "offset splits an element"
        elif bits != width:
            reason = "field and lane widths differ"
        else:
            reason = "aligned subvector" if part.startswith("<") else "aligned single element"
            reason += " requires little-endian lane projection"
    return f"{field} ({reason})"


def cause(row):
    """Preserve the first product diagnostic separately. Never infer a verdict from a shape."""
    verdict, why = row["verdict"], row["firstBlocker"]
    if row["group"] != "changed" or verdict in ("PROVED", "REFUTED"):
        return None
    if verdict == "TOOL_ERROR":
        return "collection or evidence error"
    if verdict == "NO_GMIR_CHANGE":
        return "same imported graph" if why == "no GMIR change" else "same imported graph with a residual gap"
    if verdict == "REGIONS_REFUTED":
        return "local witness lacks a function refutation"
    if verdict == "REGIONS_PROVED":
        return "local proof lacks function composition"
    if verdict == "INVALID_INPUT":
        return "SSA order or dominance" if why.startswith("definition ") else "operand type rejected"
    sides = [row[key] for key in preisel.SIDES]
    ops = {i["opcode"] for side in sides for i in side["instructions"]}
    if why == "no observable output":
        if any(op.startswith("S_SETPC") for op in ops):
            return "indirect PC transfer outside modeled exits"
        if any(side["observations"] for side in sides):
            return "recorded exit or effect lacks a contract observation"
        if "G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS" in ops:
            return "no return and unmodeled convergent effect"
        if "S_NOP" in ops:
            return "NOP use is not a return"
        return "no return value, terminal output copy or observed memory"
    if "no precision contract" in why:
        return "missing FP precision semantics"
    if "unresolved FP choices" in why:
        return "FP choice across environment readings"
    if why == "nondeterministic-value":
        choices = sorted(ops & {"G_ANYEXT", "G_FREEZE", "G_IMPLICIT_DEF", "IMPLICIT_DEF"})
        return "unresolved choice relation" + (" with " + ", ".join(choices) if choices else "")
    if why == "instruction-flags" and any(i["opcode"] == "G_PTR_ADD" and "inbounds" in i["flags"]
                                         for side in sides for i in side["instructions"]):
        return "inbounds pointer object obligation"
    if why == "unmodeled-type":
        fields = [field_cause(i) for side in sides for i in side["instructions"] if i["opcode"] in ("G_INSERT", "G_EXTRACT")]
        return " / ".join(dict.fromkeys(filter(None, fields))) or "unsupported register type"
    if why.startswith(("unmodeled-memory", "memory-effect", "atomic-effect", "volatile-effect")):
        return "ordered effect refused" if "ordered effect" in row["exclusions"] else "access outside memory model"
    if why.startswith("memory:"):
        return "sequential block relation open"
    if why.startswith(("verifier-limit", "Lean budget", "DAG exceeds")):
        return "proof budget"
    if why.startswith(("unmodeled-opcode", "unmodeled-multi-result", "unknown-instruction")):
        return "missing instruction semantics"
    if why.startswith(("amdgpu-gmir-v1", "G_AMDGPU_", "target-model", "unmodeled-target", "workitem.id")):
        if "wave" in why or "EXEC" in why:
            return "wave execution state or convergence missing"
        if "flag" in why:
            return "unsupported target flags"
        if "operand shape" in why:
            return "unsupported target signature"
        return "target operation or required context unavailable"
    if why.startswith(("missing or conflicting live-in", "entry input", "register-", "physical-register")):
        return "entry or physical register relation"
    if why.startswith("fp-"):
        return why.partition(":")[0]
    if why.startswith("bounded search"):
        return "proof search exhausted"
    return why.partition(":")[0]


def family_key(ins):
    """Use the importer's exact opcode and intrinsic ID pair, even for registered refusals."""
    op = families.original_opcode(ins)
    if op in OWNERS:
        return OWNERS[op]
    args = ins["arguments"]
    if args and args[0].startswith("intrinsic(@"):
        return f"{op} {args[0]}"
    return op


def costs(rows, path):
    """Whole command costs attributed once to each applicable group, including failed replays."""
    groups = defaultdict(list)
    for row in rows:
        if row["group"] != "changed":
            continue
        pop = "gfx1250" if row["population"] in ("llvm", "kernels") else row["population"]
        sides = [row[key] for key in preisel.SIDES]
        kinds = {family_key(i) for side in sides for i in side["instructions"]}
        types = {t for side in sides for t in side["scalarTypes"] + side["vectorTypes"]}
        for dimension, keys in (("all", {"changed"}), ("pass", {row["stage"]}), ("family", kinds), ("type", types)):
            for key in keys:
                groups[pop, dimension, key].append(row)

    def stats(part, cmd):
        ms = sorted(r[cmd + "Ms"] for r in part)
        n = len(ms)
        return [sum(ms), (ms[(n - 1) // 2] + ms[n // 2]) / 2, ms[(95 * n - 1) // 100],
                max(r[cmd + "PeakKiB"] for r in part)]

    statuses = ("PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED", "INVALID_INPUT", "NO_GMIR_CHANGE",
                "NO_COMPARABLE_GMIR", "REGIONS_PROVED", "REGIONS_REFUTED")
    with path.open("w") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(["population", "by", "key", "changed", *statuses,
                      *(cmd + field for cmd in ("verify", "replay") for field in ("SumMs", "MedianMs", "P95Ms", "PeakKiB"))])
        for key, part in sorted(groups.items()):
            counts = Counter(r["verdict"] for r in part)
            if counts.keys() - set(statuses):
                raise ValueError("unexpected measured verdict")
            out.writerow([*key, len(part), *(counts[s] for s in statuses), *stats(part, "verify"), *stats(part, "replay")])


def reconcile(folder, out):
    """Reproduce the post-G diagnostic tables from the two original CI files."""
    record = json.loads((preisel.HERE / "results-Close.json").read_bytes())["measurement"]
    for name, expected in record["sha256"].items():
        if preisel.sha((folder / name).read_bytes()) != expected:
            raise ValueError("wrong post-G artifact " + name)
    summary = json.loads((folder / "summary.json").read_bytes())
    if summary["identity"]["revision"] != record["revision"] or summary["retainedRegressions"]:
        raise ValueError("unexpected revision or lost claim")
    _, frozen = preisel.load()
    with (folder / "functions.jsonl").open() as stream:
        rows = [json.loads(line) for line in stream]
    out.mkdir(parents=True, exist_ok=True)
    with (out / "undecided-Close.tsv").open("w") as stream:
        table = csv.writer(stream, delimiter="\t", lineterminator="\n")
        table.writerow(["row", "id", "verdict", "cause", "firstBlocker"])
        for k, (row, original) in enumerate(zip(rows, frozen, strict=True)):
            if any(row[key] != value for key, value in original.items()):
                raise ValueError("changed inventory at " + str(k))
            if row["verdict"] in ("PROVED", "REFUTED") and (row["scope"], row["replay"], row["replayExit"]) != (
                    "Function", "ACCEPTED", 0):
                raise ValueError("unreplayed decision at " + str(k))
            if why := cause(row):
                # Repeated FP site diagnostics remain in the raw file, keyed by this same row.
                table.writerow([k, row["id"], row["verdict"], why, row["firstBlocker"].partition(", unresolved FP")[0]])
    costs(rows, out / "costs-Close.tsv")


if __name__ == "__main__":
    reconcile(*map(Path, sys.argv[1:]))
