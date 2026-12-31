"""Facts across control flow, assertions, poison and a real combiner input (A01): acceptance cases 27A11 to 27A18.

`Meaning` makes Lean check tests/RegionJoins.lean, which also has the cases of 27A16.
`Production` runs the pairs through `gmir diff` and strict replay, and `Choices` those of context_choice_cases.py.
`Combiner` runs the AMDGPU pre-legalizer combiner on tests/codegen/context-facts.mir with `gmir pass`. It needs `llc`: set
GMIR_LLC or put it on PATH. `Verifier` needs it too: MachineVerifier must accept each snapshot of the case tables.
"""
import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest

import combiner_cases
import context_choice_cases
import fact_cases
import join_cases
import legal_mir
import native_report
import region_fixtures as fx
import test_flags
from flag_cases import PROVED, REFUTED
from slots import each
from test_control import AXIOMS
from test_region_report import environment, replay
from test_regions import gmir

LLC = os.environ.get("GMIR_LLC") or shutil.which("llc")
INPUT = combiner_cases.INPUT


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionJoins.lean, and its theorems use the standard axioms only."""
        source = (fx.ROOT / "tests/RegionJoins.lean").read_text()
        output = "\n".join(self.lean(source.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", source, re.M)
        self.assertEqual(len(named), 20)
        for name in named:
            name = name if name.startswith("GMIR.") else "RegionJoins." + name
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)


@fx.real_library_check
class Production(test_flags.Pairs, unittest.TestCase):
    CASES = join_cases
    MODULE = staticmethod(legal_mir.module)
    # Each shard is two processes, and each process rechecks the library in the kernel once.
    SHARDS = 8


@fx.real_library_check
class Choices(test_flags.Pairs, unittest.TestCase):
    """27A16 in the function pipeline: facts go past a choice site and say nothing about its result."""
    CASES = context_choice_cases
    MODULE = staticmethod(legal_mir.module)
    SHARDS = 2


def float_pairs():
    """Functions of join_cases.py with a floating-point site: name -> (old, new, expected). None is a pair without a function verdict."""
    def converted(lines):
        """The same function with a conversion that both sides have."""
        at = next(k for k, x in enumerate(lines) if "COPY $vgpr1" in x) + 1
        x = re.match(r"%\d+", next(x for x in lines if "COPY $vgpr0" in x))[0]
        return [*lines[:at], f"%9100:_(f16) = G_TRUNC {x}(i32)", "%9101:_(f32) = G_FPEXT %9100(f16)", *lines[at:]]

    def summed(lines, *code):
        """The same function with `code` in its last block, and a second result `%9203`."""
        given = ["%9200:_(f32) = G_BITCAST %0(i32)", "%9201:_(f32) = G_BITCAST %1(i32)"]
        return [*lines[:-2], *given, *code, lines[-2], "$vgpr1 = COPY %9203(f32)", "S_ENDPGM 0, implicit $vgpr0, implicit $vgpr1"]

    def ranged(lines):
        """The same function with a G_UBFX of $vgpr1. Its operands stay in the range, so the claim is about each reading (GMIR/InRange.lean)."""
        at = next(k for k, x in enumerate(lines) if "COPY $vgpr1" in x)
        y = re.match(r"%\d+", lines[at])[0]
        field = ["%9300:_(i32) = G_CONSTANT i32 15", "%9301:_(i32) = G_CONSTANT i32 1", f"%9302:_(i32) = G_AND {y}, %9300",
                 f"%9303:_(i32) = G_UBFX {y}, %9302(i32), %9301"]
        return [*lines[:at + 1], *field, *lines[at + 1:-1], "$vgpr2 = COPY %9303(i32)", lines[-1] + ", implicit $vgpr2"]
    separate = [["%9202:_(f32) = " + f + "G_FMUL %9200, %9201", "%9203:_(f32) = " + f + "G_FADD %9202, %9200"] for f in ("contract ", "")]
    fused = ["%9203:_(f32) = G_FMA %9200, %9201, %9200"]
    (old, new, _), (wrong_old, wrong_new, _) = (join_cases.build()[n] for n in ("join_and_63", "join_and_15"))
    loop_old, loop_new, _ = join_cases.build()["loop_mask"]
    return dict(plain=(old, new, PROVED), converted=(converted(old), converted(new), PROVED),
                converted_loop=(converted(loop_old), converted(loop_new), PROVED),
                converted_wrong=(converted(wrong_old), converted(wrong_new), REFUTED),
                # `FPProgram.refines_of_factBlocks` is not about each reading, so the correct pair with a range has no verdict.
                plain_ranged=(ranged(old), ranged(new), PROVED),
                converted_ranged=(ranged(converted(old)), ranged(converted(new)), None),
                converted_wrong_ranged=(ranged(converted(wrong_old)), ranged(converted(wrong_new)), REFUTED),
                summed=(summed(old, *separate[1]), summed(new, *separate[1]), PROVED),
                # Correct, and without a proof: the search for a permitted rewrite and the search with facts are two searches.
                licensed=(summed(old, *separate[0]), summed(new, *separate[0]), None),
                fused=(summed(old, *separate[0]), summed(new, *fused), None),
                fused_without=(summed(old, *separate[1]), summed(new, *fused), REFUTED))


@fx.real_library_check
class Floats(unittest.TestCase):
    """Facts of branches and joins in a function with a floating-point site (GMIR/FPFacts.lean, 29C07)."""

    @classmethod
    def setUpClass(cls):
        cls.pairs = float_pairs()
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        for side, name in enumerate(("before", "after")):
            (cls.root / f"{name}.mir").write_text(legal_mir.module({n: p[side] for n, p in cls.pairs.items()}))
        shot = gmir("diff", cls.root / "before.mir", cls.root / "after.mir", "--forward", "--output", cls.root / "out", env=environment({}))
        native_report.completed(shot)
        cls.rows = native_report.functions(cls.root / "out")

    def test_the_verdicts_and_the_strict_replay(self):
        for name in ("licensed", "fused", "converted_ranged"):
            self.assertNotIn(self.rows[name]["status"], (PROVED, REFUTED))
        code, answer, stderr = replay(self.root / "out")
        self.assertEqual(code, 0, stderr)
        replays = {x["name"]: x for x in native_report.manifests(self.root / "out", answer)}
        for name in (n for n, p in self.pairs.items() if p[2]):
            row, again = self.rows[name], replays[name]
            with self.subTest(name):
                want = self.pairs[name][2]
                self.assertEqual(again["status"], "ACCEPTED", answer)
                self.assertEqual((row["status"], row.get("scope"), (row["function"] or {}).get("status")), (want, "Function", want), row)
                self.assertEqual((again["function"] or {}).get("status"), want)


@unittest.skipUnless(LLC, "set GMIR_LLC or put llc on PATH")
class Verifier(unittest.TestCase):
    """The snapshots of the case tables are MIR that LLVM accepts."""
    TABLES = dict(facts=fact_cases, joins=join_cases, choices=context_choice_cases)

    def test_llvm_accepts_both_sides(self):
        for name, table in self.TABLES.items():
            for side in (0, 1):
                with self.subTest(name, side=side):
                    cases = {n: c[side] for n, c in table.build().items()}
                    text = legal_mir.module(cases)
                    self.assertEqual([text.count(x) for x in ("tracksRegLiveness: true", "legalized:       false", "    liveins: ")], [len(cases)] * 3)
                    self.assertIsNone(legal_mir.errors(LLC, text))

    def test_llvm_accepts_the_functions_with_a_floating_point_site(self):
        for side in (0, 1):
            from float_verdicts import rejected
            self.assertIsNone(rejected(legal_mir.module({n: p[side] for n, p in float_pairs().items()})))

    def test_llvm_rejects_the_short_form(self):
        """The check has an effect: without a live-in list or with a narrow COPY the answer is an error."""
        self.assertEqual(legal_mir.unnoticed(LLC), [])


@fx.real_library_check
class Combiner(unittest.TestCase):
    """27A18: `gmir pass` runs the combiner and checks its change. Nothing in the evidence comes from this file."""
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)

        def finish(out, *args):
            shot = gmir(*args, "--output", out, env=environment({}))
            native_report.completed(shot)
            code, _, err = replay(out)
            if code:
                raise AssertionError(err)
            return native_report.functions(out)

        def variants():
            """The changed snapshots of combiner_cases.py. A run without proofs gives the snapshots."""
            shot = gmir("pass", INPUT, "--diff-only", "--output", cls.root / "raw", env=environment({}))
            if shot.returncode:
                raise AssertionError(shot.stdout + shot.stderr)
            texts = ((cls.root / "raw" / f"{side}.mir").read_text() for side in ("old", "new"))
            found = {}
            for kind, sides in combiner_cases.variants(*texts).items():
                for side, text in zip(("before", "after"), sides, strict=True):
                    (cls.root / f"{kind}-{side}.mir").write_text(text)
                found[kind] = finish(cls.root / kind, "diff", *(cls.root / f"{kind}-{side}.mir" for side in ("before", "after")), "--forward")
            return found
        cls.wrong, cls.rows = each(lambda f: f(), (variants, lambda: finish(cls.root / "out", "pass", INPUT)))

    def test_the_change_is_proved_with_facts(self):
        """Free inputs refute the region. The facts of the unchanged code before it exclude these inputs."""
        for name in combiner_cases.USED:
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row.get("scope")), (PROVED, "Function"), row)

    def test_an_inverted_branch_is_proved(self):
        """The aligner can pair two similar arms the wrong way. The other pairing has equal gaps, and it gets a turn (F27-064)."""
        row = self.rows["masked_join_inverted"]
        self.assertEqual((row["status"], row.get("scope")), (PROVED, "Function"), row)

    def test_the_combiner_keeps_a_mask_that_counts(self):
        text = (self.root / "out/new.mir").read_text()
        body = text[text.index("\nname:            byte_in_arm_wide"):].partition("\n...")[0]
        self.assertRegex(body, r"= G_AND %5, %4\n")
        self.assertEqual(self.rows["byte_in_arm_wide"]["status"], PROVED)

    def test_the_variants_are_refuted(self):
        """The witness of the region is reachable after a legal change of both sides. A wrong target alone is refuted too."""
        for kind, rows in self.wrong.items():
            for name in combiner_cases.USED:
                with self.subTest(kind, name=name):
                    self.assertEqual((rows[name]["status"], rows[name].get("scope")), (REFUTED, "Function"), rows[name])

    def test_the_evidence_names_the_compiler(self):
        """The snapshots come from one run of the real pass. No file was changed by hand."""
        for name, row in self.rows.items():
            with self.subTest(name):
                self.assertEqual((row["captureSource"], row["pairCheck"]), ("native", "pass"))
        run, = native_report.load(self.root / "out")["runs"]
        self.assertEqual("-run-pass=" + run["native"]["passes"], combiner_cases.PASS)
        self.assertRegex(run["native"]["compiler"], "^[0-9a-f]{64}$")


if __name__ == "__main__":
    unittest.main()
