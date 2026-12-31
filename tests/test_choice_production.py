"""Nondeterministic values in the function pipeline (C01): `gmir diff`, evidence and strict replay.

`Production` runs the pairs of choice_cases.py (2 bits) and choice_flows.py (32 bits). A method
`test_cNN` has the acceptance case CNN, and `OPEN` lists each correct pair without a verdict.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import choice_cases
import choice_flows
import legal_mir
import native_report
import region_fixtures as fx
from slots import each, slot
from test_flags import AXIOMS, environment, gmir, replay
from test_preisel import preisel

PROVED, REFUTED = "PROVED", "REFUTED"
LLC = fx.LLC
SHARDS = 6
# Correct pairs without a verdict. In c05 the target has fewer blocks. In c06 a freeze leaves a loop, and a
# relation cannot say that the register before the loop is defined.
OPEN = {"c05_other", "c05_taken", "c06_hoisted", "c06_use_hoisted"}
# The pin has no rule for these forms, so the pipeline refuses them and the model test alone examines the pairs.
REFUSED = {**dict.fromkeys(("c15_operand_mixed", "c15_operand_mixed_back"), "implicit-def-undef-operand: "),
           **dict.fromkeys(("c15_undef_phi", "c15_undef_phi_back", "c15_undef_phi_value"), "implicit-def-copy: ")}


def run_pairs(here, cases, **form):
    """`gmir diff` and strict replay of the pairs: the report rows and the replayed manifests. `form` is for `fx.module`."""
    return run_texts(here, [fx.module({n: legal_mir.wide(c[side]) for n, c in cases.items()}, **form) for side in (0, 1)])


def run_texts(here, texts):
    """The same for the two texts of a module."""
    # Each process checks the library first, so few processes with several threads are the fastest.
    env = environment({"GMIR_COMPOSERS": "4", "LEAN_NUM_THREADS": "4"})
    here.mkdir()
    for which, text in zip(("before", "after"), texts, strict=True):
        (here / (which + ".mir")).write_text(text)
    run = gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out", env=env)
    native_report.completed(run)
    code, answer, err = replay(here / "out")
    if code:
        raise AssertionError(err)
    return native_report.functions(here / "out"), native_report.manifests(here / "out", answer)


class ExtractPlan(unittest.TestCase):
    def test_masked_choices(self):
        # Two independent ANYEXTs supply the upper halves of the target lanes.
        name = "test_zext_trunc_v2s32_to_v2s16_to_v2s64"
        captures = preisel.unpack(preisel.HERE / "captures.json.xz")
        record, = (r for r in captures["records"] if r["stage"] == "legalizer" and
                   r["path"].endswith("artifact-combiner-zext.mir"))
        old, new = [preisel.split(record[side]["text"])[name] for side in preisel.SIDES]
        lost = new.replace("G_CONSTANT i64 65535", "G_CONSTANT i64 65534")
        self.assertNotEqual(lost, new)
        for target, expected in ((new, PROVED), (lost, REFUTED)):
            with self.subTest(expected), tempfile.TemporaryDirectory() as tmp:
                rows, (answer,) = run_texts(Path(tmp) / "masked", [old, target])
                self.assertEqual((rows[name]["scope"], rows[name]["status"]), ("Function", expected))
                self.assertEqual((answer["status"], answer["claim"]["status"]), ("ACCEPTED", expected))

    def test_observed_high_bits(self):
        header = ["%x:_(i32) = COPY $vgpr0", "%lo:_(i31) = G_EXTRACT %x(i32), 0"]
        choose = "%a:_(i32) = G_ANYEXT %lo(i31)"
        output = "$vgpr0 = COPY %a(i32)"
        source = [*header, choose, output]
        cases = {}
        for op in ("G_ZEXT", "G_SEXT"):
            cases[op.lower()] = source, [*header, choose.replace("G_ANYEXT", op), output], PROVED
        cases["identity"] = source, [header[0], "$vgpr0 = COPY %x(i32)"], PROVED
        cases["shift"] = [s.replace(", 0", ", 1") for s in source], [
            header[0], "%k:_(i32) = G_CONSTANT i32 1", "%a:_(i32) = G_LSHR %x, %k(i32)", output], PROVED
        for name, mask, result in [("mask", 2147483647, PROVED), ("bad_low", 2147483646, REFUTED)]:
            cases[name] = source, [header[0], f"%m:_(i32) = G_CONSTANT i32 {mask}",
                                   "%a:_(i32) = G_AND %x, %m", output], result
        other = "$vgpr1 = COPY %b(i32)"
        different = [*header, "%a:_(i32) = G_ZEXT %lo(i31)", "%m:_(i32) = G_CONSTANT i32 -2147483648",
                     "%b:_(i32) = G_OR %a, %m", output, other]
        cases["shared"] = [*source, other.replace("%b", "%a")], different, REFUTED
        cases["independent"] = [*header, choose, choose.replace("%a", "%b"), output, other], different, PROVED
        with tempfile.TemporaryDirectory() as tmp:
            rows, _ = run_pairs(Path(tmp) / "extract", cases)
            for name, (_, _, expected) in cases.items():
                with self.subTest(name=name):
                    self.assertEqual(rows[name]["status"], expected, rows[name]["function"])


class Ledger(unittest.TestCase):
    def test_the_document_has_each_pair(self):
        """The table of Package C in choices.md names each pair once, in the column of its verdict."""
        want = {}
        for module in (choice_cases, choice_flows):
            for name, (_, _, result, *_) in module.build().items():
                if re.match(r"c[0-9]{2}_", name):
                    ambiguous = module is choice_cases and name in choice_cases.AMBIGUOUS
                    none = name in OPEN or name in REFUSED or ambiguous or result == choice_flows.OPEN
                    want[name] = name[:3].upper(), 2 if none else 0 if result in (True, PROVED) else 1
        text = (Path(__file__).resolve().parents[1] / "docs/phase26/choices.md").read_text()
        rows = re.findall(r"^\| (C[0-9]{2}) \| (.*) \| (.*) \| (.*) \|$", text, re.M)
        self.assertEqual([r[0] for r in rows], [f"C{k:02d}" for k in range(1, 20)])
        found = [(n, (case, k)) for case, *columns in rows for k, cell in enumerate(columns) for n in re.findall("`(.*?)`", cell)]
        self.assertEqual(len(found), len(want))
        self.assertEqual(dict(found), want)


@fx.real_library_check
class Production(native_report.Gaps, unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.cases = choice_cases.production({**choice_cases.build(), **choice_flows.build()})
        assert len(cls.cases) == len(choice_cases.build()) + len(choice_flows.build())
        names = list(cls.cases)

        def shard(k):
            return run_pairs(cls.root / str(k), {n: cls.cases[n] for n in names[k::SHARDS]})
        parts = each(shard, range(SHARDS))
        cls.enterClassContext(slot())  # The tests of this class are one more job.
        cls.rows = {n: r for rows, _ in parts for n, r in rows.items()}
        cls.replays = {x["name"]: x for _, found in parts for x in found}
        cls.without_gaps({n: {True: PROVED, False: REFUTED}.get(c[2], c[2]) for n, c in cls.cases.items()
                          if n not in OPEN and n not in REFUSED and n not in choice_cases.AMBIGUOUS})

    def decided(self, want, *names):
        """The function verdict, its scope, its axioms and the same verdict from strict replay."""
        for name in names:
            row, again = self.rows[name], self.replays[name]
            if name in self.gaps or want == PROVED and row["status"] == native_report.UNCHANGED:
                continue
            with self.subTest(name):
                self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                 ("ACCEPTED", want, want))
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                self.assertEqual(row["function"]["theorem"], ("¬" if want == REFUTED else "") + "beforeP.Refines afterP")

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict or none. Only the listed pairs have none."""
        self.assertEqual(set(self.rows), set(self.cases))
        for name, (_, _, expected) in self.cases.items():
            with self.subTest(name):
                want = {True: PROVED, False: REFUTED}.get(expected, expected)
                status = self.rows[name]["status"]
                self.assertEqual(self.replays[name]["claim"]["status"], status)
                if status == "NO_GMIR_CHANGE":
                    self.assertEqual(want, PROVED)
                elif status not in (PROVED, REFUTED):
                    self.assertIn(status, ("UNSUPPORTED", "UNKNOWN"))
                    self.assertTrue(self.rows[name]["reason"])
                    self.assertFalse(self.replays[name].get("function"))
                elif want == choice_flows.OPEN:
                    self.assertEqual(status, REFUTED)
                else:
                    self.decided(want, name)

    def test_c01(self):
        self.decided(PROVED, "c01_defined", "c01_defined_back", "c01_constant", "c01_constant_back")

    def test_c02(self):
        self.decided(REFUTED, "c02_no_poison")
        self.decided(PROVED, "c02_frozen_poison", "c02_copy_to_freeze", "c02_poison_to_choice")

    def test_c03(self):
        self.decided(PROVED, "c03_shared", "c03_shared_back", "c03_correlated", "c03_correlated_back")

    def test_c04(self):
        """Zero is one of the results of two choices. Two choices are not one of the results of zero."""
        self.decided(REFUTED, "c04_independent", "c04_two_choices")
        self.decided(PROVED, "c04_independent_back", "c04_two_choices_back", "c04_one_choice")

    def test_c05(self):
        self.decided(PROVED, "c05_branches", "c05_branches_back", "c05_changed")
        self.decided(REFUTED, "c05_split")

    def test_c06(self):
        self.decided(PROVED, "c06_each_iteration", "c06_before_the_loop", "c06_each_undefined")
        self.decided(REFUTED, "c06_sunk", "c06_use_sunk")

    def test_c07(self):
        self.decided(PROVED, "c07_low_bits", "c07_sext")

    def test_c08(self):
        self.decided(PROVED, "c08_truncated", "c08_truncated_back", "c08_round_trip", "c08_round_trip_back")

    def test_c09(self):
        self.decided(PROVED, "c09_zext", "c09_zext_wide")

    def test_c10(self):
        self.decided(REFUTED, "c10_zext_to_anyext", "c10_high_bits")

    def test_c11(self):
        """The result of the extension has another value, and only its low bits are read."""
        self.decided(PROVED, "c11_masked", "c11_masked_back", "c11_masked_wide", "c11_masked_back_wide")

    def test_c12(self):
        self.decided(REFUTED, "c12_uses", "c12_two_extensions")
        self.decided(PROVED, "c12_uses_back")

    def test_c13(self):
        self.decided(REFUTED, "c13_not_zero", "c13_not_zero_wide", "c13_sign_extension_back")
        self.decided(PROVED, "c13_undefined", "c13_narrow", "c13_narrow_wide", "c13_sign_extension")

    def test_c14(self):
        self.decided(REFUTED, "c14_not_poison", "c14_flag_added", "c14_divisor")
        self.decided(PROVED, "c14_from_poison", "c14_freeze", "c14_flag_dropped", "c14_divisor_back")

    def test_c15(self):
        """Copy, duplicate, merge and delete a definition."""
        self.decided(PROVED, "c15_merge", "c15_merge_wide", "c15_operand_shared", "c15_operand_copy", "c15_use_frozen",
                     "c15_use_frozen_back", "c15_use_one_instruction", "c15_use_twice_back", "c15_each_use")
        self.decided(REFUTED, "c15_split", "c15_operand_apart", "c15_use_twice")

    def test_c16(self):
        """Each output alone has the same values on both sides. The pair of outputs does not."""
        self.decided(REFUTED, "c16_joint")
        self.decided(PROVED, "c16_defined")

    def test_c17(self):
        """The choice is in the first block. The changed regions are in two other blocks and read it."""
        self.decided(PROVED, "c17_multi_block", "c17_changed")

    def test_c18(self):
        """One choice, two changed regions that read it, and an observation of each region."""
        self.decided(PROVED, "c18_multi_region", "c18_multi_region_back", "c18_extended", "c18_changed", "c18_changed_joint")

    def test_c19(self):
        """The evidence has one target execution, and a bound for every source execution."""
        self.decided(REFUTED, "c19_frozen_input", "c04_independent", "c15_split")
        for name in {"c19_frozen_input", "c04_independent", "c15_split"} - self.gaps.keys():
            # The coins of the target execution. `Refines` quantifies over the coins of the source.
            self.assertTrue(self.rows[name]["function"]["choices"], name)

    def test_d03(self):
        """The sum and the carry of one instruction read one choice, and they stay together."""
        self.decided(PROVED, "d03_shared", "d03_shared_back", "d03_other_carry_back", "d03_extended", "d03_undef_sum",
                     "d03_implicit_sum", "d03_choice", "d03_choice_compared", "d03_choice_extended",
                     "d03_choice_mixed", "d03_choice_merged", "d03_choice_joined")
        self.decided(REFUTED, "d03_other_carry", "d03_extended_back", "d03_undef_sum_back", "d03_choice_wrong")

    def test_d07(self):
        """An undefined divisor can be zero."""
        self.decided(REFUTED, "d07_undef_divisor")
        self.decided(PROVED, "d07_undef_divisor_back")

    def test_ambiguous_programs_have_a_reason(self):
        for name in choice_cases.AMBIGUOUS:
            with self.subTest(name):
                self.assertNotIn(self.rows[name]["status"], (PROVED, REFUTED))
                self.assertTrue(self.rows[name]["reason"])


class Verifier(unittest.TestCase):
    @unittest.skipUnless(LLC, "no llc: set LLC or PATH")
    def test_the_snapshots_are_valid_mir(self):
        """The machine verifier accepts both sides of each pair of choice_flows.py.

        The model pin checks the liveness of physical registers by default. An older llc needs the explicit property.
        """
        cases = choice_cases.production(choice_flows.build())
        original = choice_cases.build()
        for name, pair in choice_cases.production(original).items():
            if pair != original[name]:
                cases[name] = tuple(legal_mir.wide(side) for side in pair[:2])
        with tempfile.TemporaryDirectory() as tmp:
            def verify(text):
                path = Path(tmp) / "input.mir"
                path.write_text(text)
                return subprocess.run([LLC, "-run-pass=none", "-verify-machineinstrs", "-o", os.devnull, path],
                                      capture_output=True, text=True)
            for side in (0, 1):
                text = fx.module({n: c[side] for n, c in cases.items()})
                self.assertEqual(text.count("tracksRegLiveness: true"), len(cases))
                run = verify(text)
                self.assertEqual(run.returncode, 0, run.stderr[:3000])
            # Without the live-in registers the verifier must reject the function.
            run = verify(text.replace("liveins: $vgpr0, $vgpr1\n", ""))
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("undefined physical register", run.stderr)


if __name__ == "__main__":
    unittest.main()
