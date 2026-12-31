"""The real combiner input of 27A18 and its changed variants. tests/test_joins.py uses them.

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
