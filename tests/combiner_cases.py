"""The real combiner input of 27A18 and its changed variants. tests/test_joins.py and tests/batch_a.py use them.

llc makes both snapshots of tests/codegen/context-facts.mir. Two kinds of variant come from these snapshots:

* REACHABLE  the same legal change of the code before the region in both snapshots. The local counterexample of the region is
  then an input that an execution reaches, so the change that the combiner made is wrong.
* MUTANTS    a change of one operation of the result only. The source program is the one of the real run.
"""
from pathlib import Path
import re

INPUT = Path(__file__).resolve().parent / "codegen/context-facts.mir"
PASS = "-run-pass=amdgpu-prelegalizer-combiner"
# The functions whose change needs a fact of another block.
USED = "byte_in_arm", "aligned_in_arm", "masked_join", "masked_loop"
# The planner can take the definition of an arm into the region. It never takes a PHI of another block.
OUTSIDE = dict(masked_join=[1, 2], masked_loop=[0, 1])      # The blocks with an edge into the block of the PHI.
REACHABLE = dict(byte_in_arm=("G_CONSTANT i32 24\n", "G_CONSTANT i32 23\n"),
                 aligned_in_arm=("G_ASSERT_ALIGN %0, 16\n", "G_ASSERT_ALIGN %0, 8\n"),
                 masked_join=("%6(i32), %bb.2\n", "%1(i32), %bb.2\n"),
                 masked_loop=("G_PHI %2(i32), %bb.0", "G_PHI %1(i32), %bb.0"))
MUTANTS = dict(byte_in_arm=("G_CONSTANT i32 24\n", "G_CONSTANT i32 23\n"),
               aligned_in_arm=("G_ADD %4, %1\n", "G_SUB %4, %1\n"),
               masked_join=("G_CONSTANT i32 63\n", "G_CONSTANT i32 127\n"),
               masked_loop=("G_CONSTANT i32 15\n", "G_CONSTANT i32 31\n"))


def changed(text, changes):
    """The snapshot with one change in each function that `changes` names. Each place must occur once."""
    head, *parts = re.split(r"(?m)^(?=---\nname: )", text)
    seen = set()
    for k, part in enumerate(parts):
        name = re.match(r"---\nname: +(\S+)", part)[1]
        if name in changes:
            old, new = changes[name]
            if part.count(old) != 1:
                raise ValueError(f"{name}: {part.count(old)} places have {old!r}")
            parts[k] = part.replace(old, new)
            seen.add(name)
    if seen != set(changes):
        raise ValueError(f"no function {set(changes) - seen}")
    return head + "".join(parts)


def variants(before, after):
    """Name -> (source, target) for the two kinds of variant, from the text of the two real snapshots."""
    return dict(reachable=(changed(before, REACHABLE), changed(after, REACHABLE)), mutant=(before, changed(after, MUTANTS)))


def missing_context(name, row, doc, instances, graph):
    """What is wrong with the evidence that a change of `OUTSIDE` or `USED` needs a fact, as text. None is good.

    The region is refuted for free inputs, its statement with facts is proved, and the PHI that the fact is about is
    unchanged code outside the region.
    """
    from region_core.canon import expand
    steps = [s for b in doc["blocks"] for s in b["steps"] if "context" in s]
    if len(steps) != 1 or not steps[0]["context"]["defs"]:
        return "no region uses a fact"
    if "PROVED" not in [x.get("context") for x in row["regions"]]:
        return "no region is proved with its facts"
    if name not in OUTSIDE:
        return None
    region, = [x for x in row["regions"] if x["id"] == steps[0]["context"]["region"]]
    if (region["status"], region["context"]) != ("REGION_REFUTED", "PROVED"):
        return f"the region has the status {region['status']} without facts and {region['context']} with facts"
    if "value" not in [x[0] for x in steps[0]["context"]["defs"]]:
        return "no fact is about a PHI"
    record, = [x for x in instances if x["regionId"] == region["id"]]
    if "phi" in [graph["instrs"][i]["opKey"] for i in expand(record["coveredIds"]["old"], len(graph["instrs"]))]:
        return "the PHI is in the region"
    if sorted({x["from"] for x in doc["joins"]}) != OUTSIDE[name]:
        return "an edge has no reason"
    return None
