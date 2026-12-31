"""RD01-RD08, the GMIR half: can the pipeline find the relations without hints?

Every case runs the real `gmir diff` and `gmir replay --evidence DIR --strict`.
No test gives the pipeline a relation, an invariant, a rank or a function name.
The abstract half is `region-core/tests/test_relfind.py`; the Lean half is
`tests/RegionDiscovery.lean`.
"""
from pathlib import Path
import re
import tempfile
import unittest

import discovery_cases
import flag_cases
import legal_mir
import native_report
import region_fixtures as fx
import bulk_cases
import store_cases
from slots import each
from test_region_compose import AXIOMS, diamonds
from test_region_report import compared, environment
from test_regions import frozen, gmir

STATE = {}


def swap_exit_and_latch(lines):
    """List the exit block before the latch and renumber both. The CFG stays the same."""
    return reorder_blocks(lines, (0, 1, 3, 2))


def reorder_blocks(lines, order):
    positions = {b: i for i, b in enumerate(order)}
    blocks, cur = {}, None
    for s in lines:
        if m := re.match(r"bb\.(\d+)", s):
            cur = int(m[1])
            blocks[cur] = []
        blocks[cur].append(re.sub(r"bb\.(\d+)", lambda m: f"bb.{positions[int(m[1])]}", s))
    return [line for b in order for line in blocks[b]]


def count_mask_variants():
    """The real count-mask pair and metamorphic variants of it."""
    base = [frozen("count-mask", w) for w in ("before", "after")]
    v = {"cm": base}
    # Each side gets its own register permutation.
    v["cm_renamed"] = [frozen("count-mask", "before", rename=lambda r: 2 * r + 1),
                       frozen("count-mask", "after", rename=lambda r: 2 * r)]
    # The new decrement as `G_SUB x, 1` (the fixture has `G_ADD x, -1`).
    v["cm_new_sub"] = [base[0], [s.replace("G_CONSTANT i32 -1", "G_CONSTANT i32 1").replace("G_ADD %5, %13", "G_SUB %5, %13")
                                 for s in base[1]]]
    # The old decrement as `G_ADD x, -1` (the fixture has `G_SUB x, 1`).
    old = []
    for s in base[0]:
        old += ["%13:_(s32) = G_CONSTANT i32 -1", "%6:_(s32) = G_ADD %5, %13"] if "G_SUB %5, %2" in s else [s]
    v["cm_old_add"] = [old, base[1]]
    # The same block order change on both sides.
    v["cm_order_both"] = [swap_exit_and_latch(x) for x in base]
    return v


def rd01_pairs():
    """One producer `a` with two consumers: `b` needs bits 0-3, `s` needs all bits."""
    old = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %y\n%s = G_XOR %a, %y"
    small = fx.pairs()
    return {
        # Same program order on both sides.
        "rd01_in_order": tuple(fx.block(t, "%r %s") for t in (
            old, "%a = G_AND %x, #255\n%b = G_AND %x, #15\n%r = G_XOR %b, %y\n%s = G_XOR %a, %y")),
        # The new side computes `b` first.
        "rd01_reordered": small["two_consumers_ok"],
        # The new side keeps only the low bits for both consumers, without proof.
        "rd01_low_bits_only": small["two_consumers_wrong"],
        # One consumer only: P1 6.2.
        "rd01_one_consumer": small["suffix_mask"],
    }


UNROLLED = """bb.0:
successors: %bb.1
liveins: $sgpr0
%0:_(s32) = COPY $sgpr0
%1:_(s32) = G_CONSTANT i32 0
%4:_(s32) = G_CONSTANT i32 15
%13:_(s32) = G_CONSTANT i32 -1
G_BR %bb.1
bb.1:
successors: %bb.4, %bb.2
%5:_(s32) = G_PHI %0(s32), %bb.0, %16(s32), %bb.3
%7:_(s32) = G_PHI %1(s32), %bb.0, %15(s32), %bb.3
%9:_(s1) = G_ICMP intpred(eq), %5(s32), %1
G_BRCOND %9(s1), %bb.4
G_BR %bb.2
bb.2:
successors: %bb.4, %bb.3
%11:_(s32) = G_AND %5, %4
%12:_(s32) = G_ADD %7, %11
%6:_(s32) = G_ADD %5, %13
%10:_(s1) = G_ICMP intpred(eq), %6(s32), %1
G_BRCOND %10(s1), %bb.4
G_BR %bb.3
bb.3:
successors: %bb.1
%14:_(s32) = G_AND %6, %4
%15:_(s32) = G_ADD %12, %14
%16:_(s32) = G_ADD %6, %13
G_BR %bb.1
bb.4:
%17:_(s32) = G_PHI %7(s32), %bb.1, %12(s32), %bb.2
$sgpr0 = COPY %17(s32)
S_ENDPGM 0, implicit $sgpr0"""


def setUpModule():
    # RD07 and RD08 check the evidence that this function makes.
    fx.real_library_checks()
    tmp = tempfile.TemporaryDirectory()
    unittest.addModuleCleanup(tmp.cleanup)
    STATE["root"] = Path(tmp.name)
    cm = count_mask_variants()
    # The one-sided block order change: only the new side lists the exit before the latch.
    one_sided = {"cm_order_new": [cm["cm"][0], swap_exit_and_latch(cm["cm"][1])]}
    unrolled = {"rd04_unrolled": (cm["cm"][0], UNROLLED.splitlines())}
    jobs = dict(default=({**cm, **one_sided, **rd01_pairs(), **unrolled},), total=({**cm, **one_sided}, "--total"))
    # The runs share nothing.
    STATE["out"] = dict(zip(jobs, each(lambda k: compared(STATE["root"], *jobs[k]), jobs)))


def report(run):
    return STATE["out"][run][1]


def claim(run, name):
    """The Lean text that the kernel checked for one function."""
    out, rows, _ = STATE["out"][run]
    return native_report.claim(out, rows[name])


class RD01(unittest.TestCase):
    """Two consumers of one producer need different facts. No hint is given."""

    def proved(self, name):
        row, again = report("default")[name], STATE["out"]["default"][2][name]
        self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"), row.get("reason"))
        self.assertEqual(row["function"]["axioms"], AXIOMS)
        self.assertEqual((again["status"], again["function"]), ("ACCEPTED", row["function"]))

    def test_RD01_one_consumer_gets_the_function_theorem(self):
        self.proved("rd01_one_consumer")

    def test_RD01_two_consumers_get_the_function_theorem(self):
        for name in ("rd01_in_order", "rd01_reordered"):
            with self.subTest(name):
                self.proved(name)

    def test_RD01_ignoring_the_second_consumer_is_not_proved(self):
        row = report("default")["rd01_low_bits_only"]
        self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"))
        # The kernel ran both functions on the witness: the full value of `a` is observed by `s`.
        inputs = row["function"]["inputs"]
        self.assertNotEqual(inputs["$vgpr0"] & 255, inputs["$vgpr0"] & 15)


class RD02(unittest.TestCase):
    """The real count-mask loop. The loop relation and the rank are found without hints."""

    VARIANTS = ("cm_renamed", "cm_new_sub", "cm_old_add", "cm_order_both")

    def test_RD02_default_conclusion_is_proved(self):
        row = report("default")["cm"]
        self.assertEqual((row["status"], row["scope"], row["conclusion"]), ("PROVED", "Function", "behavioral_refinement"))
        self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
        self.assertNotIn("TermFacts", claim("default", "cm"))

    def test_RD02_total_conclusion_is_proved_with_a_found_counter(self):
        row = report("total")["cm"]
        self.assertEqual((row["status"], row["conclusion"]), ("PROVED", "total_on_admissible_inputs"))
        self.assertIn(".Total ", row["function"]["theorem"])
        # The counter is the old header PHI that the latch decrements. Nobody named it.
        self.assertEqual(re.findall(r"stage := (\d+).*?(?:ctr := some (\(\d+,\d+\)))?(?:, nz := \[(.*)\])? }", claim("total", "cm")),
                         [("4", "", ""), ("3", "(32,6)", ""), ("3", "(32,6)", "(32,6)"), ("1", "", "")])

    def test_RD02_metamorphic_variants_keep_the_status(self):
        for run in ("default", "total"):
            want = report(run)["cm"]
            for name in self.VARIANTS:
                with self.subTest(run=run, variant=name):
                    row = report(run)[name]
                    self.assertEqual((row["status"], row["conclusion"]), ("PROVED", want["conclusion"]), row.get("reason"))

    def test_RD02_one_sided_block_order_is_proved_with_a_checked_block_map(self):
        # Review 2.2: only the new side lists the exit before the latch. The control flow is the same.
        for run in ("default", "total"):
            with self.subTest(run):
                row, want = report(run)["cm_order_new"], report(run)["cm"]
                self.assertEqual((row["status"], row["basis"], row["function"]["theorem"]),
                                 ("PROVED", "function-theorem", want["function"]["theorem"]))
                self.assertIn("Program.Refines.relabel (order := [0,1,3,2])", claim(run, "cm_order_new"))
                # The same order on both sides needs no block map.
                self.assertNotIn(".relabel", claim(run, "cm_order_both"))


class Tables(unittest.TestCase):
    """The pairs of discovery_cases.py. MachineVerifier accepts both sides, and strict replay gives the same answer."""
    def run_table(self, table):
        texts = [fx.module({n: p[k] for n, p in table.items()}, legalized=False) for k in (0, 1)]
        if fx.LLC:
            self.assertEqual([legal_mir.errors(fx.LLC, x) for x in texts], [None, None])
        _, rows, again = compared(STATE["root"], table, legalized=False)
        self.assertEqual({n: x["claim"]["status"] for n, x in again.items()}, {n: x["status"] for n, x in rows.items()})
        for n, (*_, expected) in table.items():
            with self.subTest(n):
                if expected == flag_cases.VALID:
                    self.assertIn(rows[n]["status"], ("PROVED", "UNKNOWN", "UNSUPPORTED"))
                else:
                    self.assertEqual((rows[n]["status"], rows[n]["scope"]), (expected, "Function"))


class RD03(Tables):
    def test_RD03_per_lane_masked_writes(self):
        """The lanes of a fixed-length vector have separate values, and a mask selects the lanes that a write changes.

        This is the mask of LLVM lanes. A write under EXEC, the mask of the hardware lanes, stays out of scope: no generic
        opcode of the pin has it, so it is no GMIR value (docs/verification-scope.md). The abstract case is RD03 of
        region-core/tests/test_relfind.py.
        """
        self.run_table(discovery_cases.masks())


class RD04(unittest.TestCase):
    def test_RD04_two_to_one_unrolled_loop_is_not_a_function_proof(self):
        # The new loop body runs two old iterations, with an exit test between them.
        row = report("default")["rd04_unrolled"]
        self.assertNotEqual(row["status"], "PROVED")
        self.assertIsNone(row["function"])


class RD05(Tables):
    """The new side reads a slot before a store, and it reads the slot again if the value there is another one after the store."""
    READ = "%d = load i32 %q\nstore i32 %x, {to}\n%e = load i32 %q\n%i:_(i1) = G_ICMP intpred(eq), %e(i32), %d\n"
    # Block 1 uses the value of the first read, and block 2 reads again. The old side reads again on each path.
    PATHS = ("bb.0:\n" + READ + "G_BRCOND %i(i1), %bb.1\nG_BR %bb.2\nbb.1:\n%u{one}\nG_BR %bb.3\nbb.2:\n%w{two}\nG_BR %bb.3\n"
             "bb.3:\n%r:_(i32) = G_PHI %u(i32), %bb.1, %w(i32), %bb.2\nret")
    AGAIN, FIRST = " = load i32 %q", ":_(i32) = COPY %d"

    @classmethod
    def setUpClass(cls):
        def pair(to, one, two):
            return [cls.PATHS.format(to=to, one=a, two=b) for a, b in ((cls.AGAIN, cls.AGAIN), (one, two))]
        texts = dict(
            fallback=pair("%p", cls.FIRST, cls.AGAIN),
            no_fallback=pair("%p", cls.FIRST, cls.FIRST),
            # A store to local memory changes no byte of a global slot, so no second read is necessary.
            other_space=pair("%l", cls.FIRST, cls.FIRST),
            moved=("store i32 %x, %l\n%r = load i32 %q", "%r = load i32 %q\nstore i32 %x, %l"),
            moved_wrong=("store i32 %x, %p\n%r = load i32 %q", "%r = load i32 %q\nstore i32 %x, %p"))
        functions = {n: [bulk_cases.lines(x) for x in sides] for n, sides in texts.items()}
        STATE["out"]["slot"] = compared(STATE["root"], functions, module=store_cases.module)

    def test_RD05_slot_fallback(self):
        """A target that keeps the old value of the slot without a second read is wrong. The correct fallback has no proof rule."""
        self.run_table(discovery_cases.slots())

    def test_RD05_order_of_a_store_and_a_read(self):
        rows = report("slot")
        want = dict(no_fallback="REFUTED", other_space="PROVED", moved="PROVED", moved_wrong="REFUTED")
        self.assertEqual({n: (rows[n]["status"], rows[n]["scope"]) for n in want}, {n: (x, "Function") for n, x in want.items()})
        again = STATE["out"]["slot"][2]
        self.assertEqual({n: (again[n]["status"], again[n]["function"]["status"]) for n in want}, {n: ("ACCEPTED", x) for n, x in want.items()})

    def test_RD05_equal_values_of_two_reads_are_no_fact_yet(self):
        """A correct pair without a proof: no rule takes the equality of two loaded values from the condition of a branch."""
        row = report("slot")["fallback"]
        self.assertIn(row["status"], ("UNKNOWN", "UNSUPPORTED"))
        self.assertIsNone(row["function"])


class RD06(unittest.TestCase):
    def test_RD06_a_smaller_budget_keeps_the_contract(self):
        """The budget of the proof can take the verdict away. It does not change the comparison that the verdict is about."""
        pair = dict(diamonds10=[diamonds(10, new) for new in (False, True)])
        root = Path(tempfile.mkdtemp(dir=STATE["root"]))
        for k, which in enumerate(("before", "after")):
            (root / (which + ".mir")).write_text(fx.module({n: p[k] for n, p in pair.items()}))
        found = {}
        for name, env in (("full", {}), ("limit", dict(GMIR_LEAN_SECONDS="1"))):
            out = root / name
            native_report.completed(gmir("diff", root / "before.mir", root / "after.mir", "--forward", "--output", out,
                                         env=environment(env)))
            row = native_report.functions(out)["diamonds10"]
            found[name] = row, native_report.binding(out, row)
        (full, binding), (cut, other) = found["full"], found["limit"]
        self.assertEqual((full["status"], binding), ("PROVED", other))
        self.assertEqual([r["statementKey"] for r in full["regions"]], [r["statementKey"] for r in cut["regions"]])
        # A fast machine can prove it in this time too. test_region_compose.py has a pair that is larger than the budget.
        if cut["status"] != "PROVED":
            self.assertEqual((cut["status"], cut["function"]), ("TIMEOUT", None))
            self.assertIn("--lean-seconds", cut["reason"])
            self.assertEqual({r["status"] for r in cut["regions"]}, {"REGION_PROVED"})


class RD07(unittest.TestCase):
    """A changed claim. Strict replay must reject each one."""

    def test_RD07_each_forgery_is_rejected(self):
        out, rows, _ = STATE["out"]["total"]
        file = rows["cm"]["claim"]

        def swap(old, new):
            def change(text):
                # The register numbers belong to this fixture. Check that they still do.
                self.assertIn(old, text)
                return text.replace(old, new)
            return change
        cases = dict(
            relation_pair=swap("(32,15,12)", "(32,15,10)"), width=swap("(32,15,12)", "(16,15,12)"),
            constant=swap("(32,3,0xff)", "(32,3,0xfe)"),
            # The exit keeps a weaker relation: the accumulator is not in it.
            dropped_relation=swap("def ins : Edges := [(32,0,0),(32,7,5)]", "def ins : Edges := [(32,0,0)]"),
            rank_stage=swap("| 1 => { stage := 3,", "| 1 => { stage := 0,"), rank_pos=swap("pos := 1", "pos := 0"),
            rank_ctr=swap("ctr := some (32,6)", "ctr := some (32,7)"), nz=swap("nz := [(32,6)]", "nz := [(32,5)]"),
            # Lean accepts this text. The claim of the evidence is still another one.
            comment=lambda text: text + "-- another text\n")

        def rejected(name):
            copy = native_report.forged(out, Path(tempfile.mkdtemp(dir=STATE["root"])) / "out", file, cases[name])
            return native_report.rejected(gmir("replay", "--evidence", copy, "--strict"))
        for name, found in zip(cases, each(rejected, cases)):
            with self.subTest(name):
                self.assertEqual(found, ("LEAN_REPLAY_REJECTED", "claim rejected"))


if __name__ == "__main__":
    unittest.main()
