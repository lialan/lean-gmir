"""Shifts and their flags in the function theorem (I02): acceptance cases B09 to B14.

`Meaning` compares the Lean evaluator on the rendered text, the untrusted executor and the reference of
test_flags.py, which uses no shift of the host. `Production` runs the pairs of shift_cases.py through
`gmir diff` and strict replay.
"""
import itertools
import json
import re
import unittest

import legal_pairs
import region_fixtures as fx
import region_program
import region_replay
import shift_cases
import test_flags
from region_core.canon import RegionError
from test_region_replay import edit, reseal

# The definitions of tests/RegionShifts.lean.
DEFINITIONS = {"G_SHL+nuw": "shlNUW", "G_SHL+nsw": "shlNSW", "G_SHL+nuw+nsw": "shlBoth",
               "G_LSHR+exact": "lshrExact", "G_ASHR+exact": "ashrExact"}
KEYS = sorted({*DEFINITIONS, *test_flags.SHIFTS})
SOURCE = (fx.ROOT / "tests/RegionShifts.lean").read_text()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# (value, amount) widths: equal, narrower and wider amounts, and an amount type that has no value of `w` or more.
WIDTHS = ((1, 1), (1, 32), (7, 7), (8, 8), (8, 32), (16, 16), (16, 32), (32, 32), (32, 5), (32, 8), (32, 64), (64, 32),
          (64, 64), (96, 32), (96, 96), (128, 7), (128, 32))


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionShifts.lean, and its theorems use the standard axioms only."""
        self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", SOURCE.replace("#print axioms", "")))
        output = "\n".join(self.lean(SOURCE.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", SOURCE, re.M)
        self.assertGreater(len(named), 10)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def test_the_rendered_text_is_the_definition(self):
        body = [SOURCE.replace("import GMIR\n", "", 1)]
        for op in test_flags.SHIFTS:
            flags = region_program.legal_flags(op)
            self.assertEqual({"+".join((op, *some)) for n in range(1, len(flags) + 1)
                              for some in itertools.combinations(flags, n)}, {k for k in DEFINITIONS if k.startswith(op)})
        for key, name in DEFINITIONS.items():
            for w, aw in WIDTHS:
                for amount in (("in", 5, aw), ("lit", aw, format((1 << aw) - 1, f"0{(aw + 3) // 4}x"))):
                    args = [("in", 3, w), amount]
                    given = " ".join(region_program.lean_atom(a) for a in args)
                    text = region_program.lean_expr(("op", key, w, args))
                    body.append(f"example : ({text} : Expr {w}) = RegionShifts.{name} {given} := rfl")
        self.lean("\n".join(body))
        for key in ("G_SHL+exact", "G_LSHR+nuw", "G_LSHR+nsw", "G_ASHR+nuw", "G_ASHR+disjoint"):
            with self.subTest(key), self.assertRaises(RegionError):
                region_program.lean_expr(("op", key, 32, [("in", 0, 32), ("in", 1, 32)]))

    def test_lean_the_executor_and_langref_agree(self):
        """Each value and each amount, with poison, for small widths. The amount has its own width."""
        self.agree([(key, w, w, (None, *range(1 << w)), aw, (None, *range(1 << aw)))
                    for key in KEYS for w in (1, 2, 3, 4) for aw in (1, 2, 3)])

    def test_they_agree_at_the_limits_of_each_width(self):
        """B09: the amounts 0, w-1, w and w+1, and amounts whose low bits are a small amount."""
        jobs = []
        for key in KEYS:
            for w, aw in WIDTHS:
                values = {(x + d) % (1 << w) for x in (0, 1 << w - 1, 1 << w // 2, 12 << w // 2) for d in (-1, 0, 1)}
                amounts = {0, 1, w // 2, w - 1, w, w + 1, 2 * w, 1 << aw - 1, (1 << aw) - 1, (1 << aw - 1) + 1}
                jobs.append((key, w, w, (None, *sorted(values)), aw, (None, *sorted(x for x in amounts if x < 1 << aw))))
        self.agree(jobs)


# Amounts next to the widths of the cases.
AMOUNTS = (6, 7, 8, 9, 31, 32, 33, 63, 65, 95, 97, 256)


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = shift_cases
    SHARDS = 16
    SAMPLES = (*test_flags.SAMPLES, *AMOUNTS)

    def test_the_counterexamples_are_at_the_limit(self):
        """B09 and B11: the input of the theorem has a large amount, or it breaks the condition of the flag."""
        for op in ("shl", "lshr", "ashr"):
            for name in (f"{op}_masked_amount_back", f"{op}_large_is_zero_back"):
                with self.subTest(name):
                    self.assertGreaterEqual(self.rows[name]["function"]["inputs"]["$vgpr1"], 32)
        for op in ("lshr", "ashr"):
            given = self.rows[f"{op}_exact_add"]["function"]["inputs"]
            self.assertLess(given["$vgpr1"], 32)
            self.assertTrue(given["$vgpr0"] % 2 ** given["$vgpr1"])

    def test_the_flag_is_in_the_theorem(self):
        for name, want in dict(shl_nuw_nsw_drop=2, shl_nsw_drop=1, lshr_exact_drop=1, ashr_exact_drop=1,
                               real_shl_i64_i32=2, real_lshr_i64_i32=1, real_ashr_to_lshr_i64_i32=1).items():
            path, = self.root.glob(f"*/out/evidence/*-{name}")
            graph = json.loads((path / "graph.old.json").read_bytes())
            text = "".join(map(region_program.lean_inst, region_program.program(graph).blocks[0][0]))
            self.assertEqual(text.count("requireBit"), want, name)

    def test_evidence_with_another_shift_is_rejected(self):
        """A graph without the flag, or with the other right shift, is not a graph of the captured MIR."""
        def omit(ins):
            ins["flags"] = []

        def exchange(ins):
            ins["opKey"] = {"G_LSHR": "G_ASHR", "G_ASHR": "G_LSHR"}[ins["opKey"]]
        for name, side, change in (("shl_nsw_add", "new", omit), ("lshr_exact_drop", "old", omit),
                                   ("ashr_is_not_lshr", "new", exchange)):
            path, = self.root.glob(f"*/out/evidence/*-{name}")
            before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}

            def forge(doc):
                shift, = [x for x in doc["instrs"] if x["opKey"] in test_flags.SHIFTS]
                change(shift)
            try:
                edit(path, f"graph.{side}.json", forge)
                reseal(path)
                with self.subTest(name), self.assertRaises((RegionError, region_replay.proof.Rejected)):
                    region_replay.strict(path)
            finally:
                for p, data in before.items():
                    p.write_bytes(data)


if __name__ == "__main__":
    unittest.main()
