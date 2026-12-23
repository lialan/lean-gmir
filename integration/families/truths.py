"""Scalar truth values with more than one bit: conditions, comparison results, overflows and carries (Phase 2.7, B1 and B5).

GenericOpcode.md says that a condition is "zero or non-zero", and that the target decides the content of a boolean
register. SITargetLowering and AArch64TargetLowering call `setBooleanContents(ZeroOrOneBooleanContent)` for scalars, so on
these targets a producer writes 0 or 1. The pin gives no single answer for a consumer that reads another value: value
tracking can read bit 0 only, and a lowering can compare the register with zero. Thus:

* a result (`G_ICMP`, the second result of an overflow or carry operation) is the zero extension of the one-bit result
* an operand (`G_SELECT`, `G_BRCOND`, a carry input) is `TRUTH`: bit 0 of a register that must be 0 or 1. The claim has a
  range (integration/region_partial.py): both programs must show that the register has no other value, and a
  counterexample can have no other value there. If not, there is no verdict

`lower` makes these one-bit forms after the reader. A lane of a vector is not a scalar, and this family does not change it.
"""
import re

from family import Family, Operation, Strategy
from . import _orders

# The first part of the triple. The scalar boolean content of each is "zero or one".
ZERO_OR_ONE = ("amdgcn", "amdgpu", "aarch64")
CARRIES = re.compile(r"G_[US](ADD|SUB|MUL)O|G_[US](ADD|SUB)E")
GAP = "branch-condition-type"


def wide(ty):
    return re.fullmatch(r"i[1-9][0-9]*", ty or "") is not None and ty != "i1" and int(ty[1:]) <= 256


def lower(graph, source):
    """Write each wide truth value of a scalar as a one-bit value. A graph without one does not change.

    Without a source the target is not known, so no wide truth value has a meaning and the graph keeps its gaps.
    """
    if source is None:
        return graph
    from region_graph import architecture, check_operands      # It reads the families.
    from mir import Invalid
    made, bits, renamed = {}, {}, {}

    def truth(ins, k, read):
        """The one-bit value of operand `k`."""
        name = f"{ins['id']}:t{k}"
        return dict(id=name, origin=ins["origin"], opKey="TRUTH", flags=[], valueIdentity="structural", defs=["i1"],
                    reads=[read], writes=[], effects=None), dict({"def": name + "#0"}, type="i1")

    def extended(ins, name, value, ty):
        return dict(id=name, origin=ins["origin"], opKey="G_ZEXT", flags=[], valueIdentity="structural", defs=[ty],
                    reads=[dict({"def": value}, type="i1")], writes=[], effects=None)

    def rewrite(ins):
        key, reads, defs = ins["opKey"], ins["reads"], ins["defs"]
        op = key.partition(":")[0]
        if op == "G_ICMP" and not ins["effects"] and wide(defs[0]):
            name = ins["id"] + ":b"
            return [dict(ins, id=name, defs=["i1"]), extended(ins, ins["id"], name + "#0", defs[0])]
        if op == "G_SELECT" and len(reads) == 3 and wide(reads[0]["type"]):
            bit, read = truth(ins, 0, reads[0])
            return [bit, dict(ins, reads=[read, *reads[1:]])]
        if key == "brcond" and wide(reads[0]["type"]):
            bit, bits[ins["id"].partition("/")[0]] = truth(ins, 0, reads[0])
            return [bit, dict(ins, reads=[bits[ins["id"].partition("/")[0]]])]
        # The reader gives a wide carry the gap `unmodeled-type` and no other one (carries.wide_carry).
        if CARRIES.fullmatch(op) and key == op and not ins["flags"] and (ins["effects"] or {}).get("unknowns") == ["unmodeled-type"] \
                and len(defs) == 2 and all(t == "i1" or wide(t) for t in [*defs, *(r["type"] for r in reads)]):
            before, args = [], list(reads)
            for k in range(2, len(args)):
                if wide(args[k]["type"]):
                    bit, args[k] = truth(ins, k, args[k])
                    before.append(bit)
            try:
                check_operands(op, [defs[0], "i1"], [r["type"] for r in args])
            except Invalid as exc:
                raise Invalid(f"{exc} at {ins['id']}") from exc
            rows = [*before, dict(ins, defs=[defs[0], "i1"], reads=args, effects=None, valueIdentity="structural")]
            if wide(defs[1]):
                name = ins["id"] + ":o"
                rows.append(extended(ins, name, ins["id"] + "#1", defs[1]))
                renamed[ins["id"] + "#1"] = name + "#0"
            return rows
        return [ins]

    for ins in graph["instrs"]:
        made[ins["id"]] = rewrite(ins)
    if all(len(rows) == 1 for rows in made.values()) or not architecture(source.text).startswith(ZERO_OR_ONE):
        return graph

    def moved(read):
        """A reader of a wide second result reads its extension. Only the extension reads the one-bit result."""
        return dict(read, **{"def": renamed[read["def"]]}) if read.get("def") in renamed and read["type"] != "i1" else read

    def condition(edge):
        found = edge["condition"]
        return found and dict(found, read=bits.get(edge["from"], found["read"]))

    return dict(
        graph,
        instrs=[dict(row, reads=[moved(r) for r in row["reads"]], writes=[dict(w, value=moved(w["value"])) for w in row["writes"]])
                for ins in graph["instrs"] for row in made[ins["id"]]],
        blocks=[dict(b, instrs=[row["id"] for i in b["instrs"] for row in made[i]]) for b in graph["blocks"]],
        edges=[dict(e, condition=condition(e), transfer=[dict(t, value=moved(t["value"])) for t in e["transfer"]])
               for e in graph["edges"]],
        exits=[dict(x, observes=[dict(o, read=moved(o["read"])) for o in x["observes"]]) for x in graph["exits"]],
        unknowns=[u for u in graph["unknowns"] if not (u["kind"] == GAP and u["at"] in bits)])


def run(shape):
    """Bit 0. Only an operand of 0 or 1 is in the range."""
    return lambda a: a & 1


FAMILY = Family(
    name="truths",
    operations=(
        Operation("TRUTH", 1, lambda outs, ins, extra: outs[0] == 1 and ins[0] > 1, ".truth {0}", run, True, defined=True,
                  planned=False, derived=True, syntax=True),
    ),
    strategies=(Strategy("orders", 110, _orders.candidate, _orders.theorem),),
    tests=("test_truths",),
    document="docs/families/truths.md",
    lemmas=("GMIR/InRange.lean", "GMIR/Interval.lean", "GMIR/TruthFolds.lean"),
    lower=lower,
)
