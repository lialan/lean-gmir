"""E21: each wrong extractor changes a verdict or fails the binding check."""
import copy
import unittest
from unittest import mock

import region_fixtures as fx
import region_graph
import region_replay
import regions
from region_core import closure, instances, statement
from region_core.alignment import matching, plan
from region_core.keys import Classes
import region_core.keys as keys


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


SMALL = fx.pairs()


def pair(old, new):
    return fx.block(old, "%r"), fx.block(new, "%r")


PAIRS = dict(
    operands=pair("%a = G_SUB %x, %y\n%r = G_XOR %a, #3", "%a = G_SUB %y, %x\n%r = G_XOR %a, #3"),
    flags=SMALL["add_nuw"], consumers=SMALL["two_consumers_wrong"], good=SMALL["two_consumers_ok"],
    constants=pair("%a = G_AND %x, #15\n%r = G_XOR %a, %y", "%a = G_AND %x, #14\n%r = G_XOR %a, %y"),
    frame=SMALL["two_sequential"], direction=SMALL["and_zero_forward"], sources=SMALL["same_name_different_source"],
    slots=SMALL["swapped_outputs_crossed"], store=fx.special()["extra_store"], loop=(
        fx.saved("count-mask")["before"], fx.saved("count-mask")["after"]),
    moved=pair("%a = G_AND %x, #3\n%b = G_AND %y, #5\n%r = G_SUB %a, %b",
               "%b = G_AND %x, #5\n%a = G_AND %y, #3\n%r = G_SUB %a, %b"))


def outcome(name):
    """The verdict of every region, or the error that stopped the tool."""
    try:
        case, row = fx.extract(PAIRS[name])
    except Exception as exc:  # a crash is a detected mutant
        return "error", type(exc).__name__
    return row["status"], row.get("reason"), row["coverage"], tuple(
        (r["status"], r["reason"], r["statementKey"]) for r in row["regions"])


def drop_live_out(f):
    return lambda *a: f(*a)[:-1]


def ignore_order(f):
    def key(self, i):
        kind, op, row = f(self, i)
        return kind, op, tuple(sorted(row))
    return key


def ignore_flags(f):
    def operation(g, i):
        op, _, *rest = f(g, i)
        return op, (), *rest
    return operation


def ignore_constants(f):
    def leaf(self, v):
        return self.table.get(("const",)) if v in self.graph.const else f(self, v)
    return leaf


def swap_sides(f):
    return lambda old, new, outputs, types, **kw: f(new, old, [(b, a) for a, b in outputs], types, **kw)


def merge_outputs(f):
    def build(*a, **kw):
        result = f(*a, **kw)
        result["dag"]["outputs"] = result["dag"]["outputs"][:1]
        result["outputs"] = [0] * len(result["outputs"])
        return result
    return build


def drop_unknown_line(f):
    """The search side loses the instructions it cannot model."""
    def build(function, *a, **kw):
        function = dict(function, body=[x for x in function["body"] if "G_STORE" not in x["text"]],
                        blocks=copy.deepcopy(function["blocks"]))
        return f(function, *a, **kw)
    return build


def pair_by_name(f):
    """Equal register names count as equal values."""
    def match(old, new, *a, **kw):
        found = f(old, new, *a, **kw)
        for i, ins in enumerate(new.instrs):
            j = old.index.get(ins["id"])
            if j is not None and old.instrs[j]["opKey"] == ins["opKey"] and ins["defs"]:
                found["instructions"][i] = j
        return found
    return match


def other_instance(f):
    def record(region, *a, **kw):
        row = f(region, *a, **kw)
        for x in row["outputs"]:
            x = x["uses"][0]
            if "index" in x:
                x["index"] ^= 1
        row["instanceKey"] = instances.instance_key(row)
        return row
    return lambda region, *a, **kw: record(copy.deepcopy(region), *a, **kw)


def hide_gaps(f):
    return lambda graphs: []


MUTANTS = dict(
    drop_live_out=(plan, "list_ports", drop_live_out, "consumers"),
    ignore_operand_order=(Classes, "key", ignore_order, "operands"),
    ignore_flags=(None, "operation", ignore_flags, "flags"),
    ignore_constants=(Classes, "leaf", ignore_constants, "constants"),
    skip_frame=(closure, "frame_of", lambda f: lambda *a: [], "frame"),
    pair_by_name=(matching, "match", pair_by_name, "moved"),
    swap_sides=(statement, "build", swap_sides, "direction"),
    drop_unknown_line=(region_replay, "build_graph", drop_unknown_line, "store"),
    merge_outputs=(statement, "build", merge_outputs, "consumers"),
    bind_other_instance=(instances, "record", other_instance, "frame"),
    hide_gaps=(closure, "function_gaps", hide_gaps, "loop"),
    skip_deletion=(closure, "own_nodes", lambda f: lambda r, *a: (f(r, *a), r.coverage["deletions"].clear()), "frame"))


class Mutants(unittest.TestCase):
    def test_each_mutant_is_found(self):
        self.assertGreaterEqual(len(MUTANTS), 10)
        for name, (owner, field, change, case) in MUTANTS.items():
            with self.subTest(mutant=name):
                base = outcome(case)
                self.assertNotEqual(base[0], "error", base)
                owners = [owner] if owner else [m for m in (keys, matching) if hasattr(m, field)]
                patches = [mock.patch.object(m, field, change(getattr(m, field))) for m in owners]
                for p in patches:
                    p.start()
                try:
                    found = outcome(case)
                finally:
                    for p in patches:
                        p.stop()
                self.assertNotEqual(found, base, "a wrong extractor survived")

    def test_no_wrong_pair_passes(self):
        for name in ("operands", "flags", "consumers", "constants", "sources", "slots", "moved"):
            self.assertEqual(outcome(name)[0], "REGIONS_REFUTED", name)


if __name__ == "__main__":
    unittest.main()
