"""Bit-level composition (Phase 2.6, M02): semantics, Lean text, import, function theorems, refutations, replay.

The reference in this file uses nothing of the pipeline: a value is a string of bits, the least significant bit
first. A merge joins the strings, an unmerge and an extraction cut them, an insertion replaces a part.
"""
from pathlib import Path
import re
import tempfile
import unittest

import bit_cases
import native_report
import region_fixtures as fx
import legal_pairs
from region_core.canon import loads
import region_graph
import region_program
from slots import each, slot
import test_flags
from test_choice_production import run_texts

SHARDS = 6
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def bits(x, w):
    return format(x, f"0{w}b")[::-1]


def number(s):
    return int(s[::-1], 2)


def reference(key, outs, ins, xs):
    """The results of one operation by its bit strings. None is poison: one poison operand poisons each result."""
    if None in xs:
        return (None,) * len(outs)
    name, _, at = key.partition(":")
    s = [bits(x, w) for x, w in zip(xs, ins)]
    if name == "G_MERGE_VALUES":
        return (number("".join(s)),)
    if name == "G_UNMERGE_VALUES":
        w = outs[0]
        return tuple(number(s[0][k * w:(k + 1) * w]) for k in range(len(outs)))
    if name == "G_EXTRACT":
        return (number(s[0][int(at):int(at) + outs[0]]),)
    if name == "G_INSERT":
        return (number(s[0][:int(at)] + s[1] + s[0][int(at) + ins[1]:]),)
    assert name == "G_BITCAST"
    return (number(s[0]),)


def shapes():
    """(key, result widths, operand widths) of each form at small widths."""
    for part, count in ((1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (4, 2)):
        if part * count <= 8:
            yield "G_MERGE_VALUES", (part * count,), (part,) * count
            yield "G_UNMERGE_VALUES", (part,) * count, (part * count,)
    for whole in range(2, 7):
        for part in range(1, whole):
            for at in range(whole - part + 1):
                yield f"G_EXTRACT:{at}", (part,), (whole,)
                yield f"G_INSERT:{at}", (whole,), (whole, part)
    for w in (1, 5, 8):
        yield "G_BITCAST", (w,), (w,)


def wide():
    """Forms at the widths of AMDGPU registers, with values at the limits."""
    yield "G_MERGE_VALUES", (64,), (32, 32)
    yield "G_MERGE_VALUES", (96,), (32, 32, 32)
    yield "G_UNMERGE_VALUES", (32, 32, 32, 32), (128,)
    yield "G_UNMERGE_VALUES", (8, 8), (16,)
    yield "G_EXTRACT:32", (32,), (64,)
    yield "G_EXTRACT:16", (32,), (64,)
    yield "G_INSERT:16", (64,), (64, 32)
    yield "G_INSERT:32", (128,), (128, 64)
    yield "G_BITCAST", (16,), (16,)


def marked_parts(ins):
    """The low bit marks the first part and the sign bit marks the last."""
    return (1 | (1 << (ins[0] - 1)),) if len(ins) == 1 else (1, *(0 for _ in ins[2:]), 1 << (ins[-1] - 1))


def instrs(lines):
    return region_graph.graph_of(fx.module({"f": fx.number(lines)}), "f", "old").doc["instrs"]


class Rendered(test_flags.Comparison, unittest.TestCase):
    """The Lean text of the function theorem, evaluated by Lean, against the bit strings."""

    def test_the_text_agrees_with_the_bit_strings(self):
        jobs = []
        for key, outs, ins in [*shapes(), *wide()]:
            args = [("in", k, w) for k, w in enumerate(ins)]
            for slot, out in enumerate(outs):
                op = f"{key}#{slot}" if key == "G_UNMERGE_VALUES" else key
                text = region_program.lean_atom(args[0]) if op == "G_BITCAST" else region_program.lean_expr(("op", op, out, args))
                marked = marked_parts(ins)
                for label, xs in dict(marked=marked, poison=(None, *marked[1:])).items():
                    jobs.append(((op, ins, label), text, out, ins, xs, reference(key, outs, ins, xs)[slot]))
        self.expressions(jobs)

    def test_the_width_polymorphic_theorems_are_checked(self):
        """GMIR/Fields.lean: the round trips for each width, with the standard axioms only."""
        names = ["extract_insert", "extract_insert_outside", "merge_parts", "part_merge", "getLsbD_insertWord"]
        out = "\n".join(self.lean("\n".join(f"#print axioms GMIR.{n}" for n in names)))
        found = {n: set(a.split(", ")) for n, a in re.findall(r"'GMIR\.(\w+)' depends on axioms: \[([^]]*)\]", out)}
        self.assertEqual(found.keys(), set(names), out)
        for name, axioms in found.items():
            self.assertLessEqual(axioms, {"propext", "Classical.choice", "Quot.sound"}, name)


@fx.real_library_check
class Functions(legal_pairs.Verified, unittest.TestCase):
    """D11 to D20 and 27B01: each pair of bit_cases.py through `gmir diff` and strict replay, as MIR that LLVM accepts."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.cases = bit_cases.build()
        names = list(cls.cases)

        def shard(k):
            return run_texts(cls.root / str(k), [legal_pairs.text({n: cls.cases[n][s] for n in names[k::SHARDS]}) for s in (0, 1)])
        parts = each(shard, range(SHARDS))
        cls.enterClassContext(slot())  # The tests of this class are one more job.
        cls.rows = {n: r for rows, _ in parts for n, r in rows.items()}
        cls.replays = {x["name"]: x for _, found in parts for x in found}

    def test_each_pair_has_its_function_verdict(self):
        self.assertEqual(sorted(self.rows), sorted(self.cases))
        for name, (_, _, want) in self.cases.items():
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["scope"]), (want, "Function"), (row.get("reason"), row["regions"]))
                self.assertEqual(row["function"]["status"], want)
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                # A function with a choice site has the claim of the choice model.
                claim = "GMIR.{0}.RefinesOn {1}.old {1}.new (GMIR.EntryContract.Holds {1}.inputs)".format(
                    "ChoiceProgram" if name.startswith("undef_") else "Program",
                    "Composition" if want == "PROVED" else "Refutation")
                self.assertEqual(row["function"]["theorem"], claim if want == "PROVED" else "¬ " + claim)

    def test_strict_replay_decides_again(self):
        for name, (_, _, want) in self.cases.items():
            with self.subTest(name):
                answer = self.replays[name]
                self.assertEqual((answer["status"], answer["claim"]["status"], answer["function"]["status"]),
                                 ("ACCEPTED", want, want))

    def test_both_parts_of_an_unmerge_cross_a_region_boundary(self):
        """The unchanged unmerge stands between two changed regions. The later one reads both of its parts."""
        self.assertGreaterEqual(len(self.rows["crossing"]["regions"]), 2)
        path, = self.root.glob("*/out/evidence/*-crossing")
        graph = loads((path / "graph.old.json").read_bytes())
        here, = [x for x in graph["instrs"] if x["opKey"] == "G_UNMERGE_VALUES"]
        numbers = region_program.program(graph).names
        parts = {(32, numbers[here["id"] + f"#{k}"]) for k in (0, 1)}
        steps = [s for b in loads((path / "composition.json").read_bytes())["blocks"] for s in b["steps"]]
        regions = [s for s in steps if s["kind"] == "region"]
        self.assertGreaterEqual(len(regions), 2)
        self.assertTrue(any(parts <= {(w, old) for w, old, _ in s["ins"]} for s in regions), [s["ins"] for s in regions])

    def test_each_acceptance_case_has_pairs(self):
        """Each case has the verdicts that it needs."""
        for case, (proved, refuted) in LEDGER.items():
            with self.subTest(case):
                for name in proved:
                    self.assertEqual(self.cases[name][2], "PROVED", name)
                for name in refuted:
                    self.assertEqual(self.cases[name][2], "REFUTED", name)
                self.assertTrue(proved or refuted)


# The acceptance cases of M02 and their pairs.
LEDGER = {
    "D11": (["unmerge_merge_i64", "unmerge_merge_i64_back", "unmerge_merge_i96", "unmerge_merge_i128",
             "unmerge_merge_i24", "unmerge_merge_i16", "unmerge_merge_i2"], []),
    "D12": (["merge_unmerge", "merge_unmerge_i8", "merge_unmerge_i128"], []),
    "D13": ([], ["swap_merge", "swap_unmerge", "swap_middle"]),
    "D14": (["insert_extract", "insert_extract_i16"], []),
    "D15": (["insert_keeps_low", "insert_keeps_high", "inserts_commute"], []),
    "D16": ([], ["extract_offset_wrong", "insert_offset_wrong", "inserts_overlap"]),
    "D17": (["bitcast_f32", "bitcast_f32_back", "bitcast_f64", "bitcast_f16", "bitcast_bf16", "bitcast_observed"],
            ["bitcast_wrong_half"]),
    "D18": (["merge_poison_removed", "bitcast_poison_kept", "undef_part_kept", "undef_part_narrowed"],
            ["merge_poison_added", "extract_poison_added", "insert_poison_added", "bitcast_poison_added",
             "undef_part_expanded"]),
    "D19": (["llvm_and_s96", "llvm_or_s96", "llvm_xor_s96", "llvm_extract_s32_s64_offset32",
             "llvm_insert_s64_s32_offset16", "narrow_insert_s128", "crossing"], []),
    "D20": ([], ["llvm_and_s96_swapped", "llvm_and_s96_wrong_part", "llvm_extract_s32_s64_offset32_low",
                 "llvm_insert_s64_s32_offset16_mask", "narrow_insert_s128_wrong"]),
}


class Ledger(unittest.TestCase):
    def test_each_pair_is_in_the_ledger_once(self):
        listed = [n for proved, refuted in LEDGER.values() for n in (*proved, *refuted)]
        self.assertEqual(len(listed), len(set(listed)))
        self.assertEqual(sorted(listed), sorted(bit_cases.build()))


if __name__ == "__main__":
    unittest.main()
