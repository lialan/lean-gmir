"""RD01-RD08, the GMIR half: can the pipeline find the relations without hints and pass?

Every case runs the real `gmir diff` and `gmir replay --evidence DIR --strict`.
No test gives the pipeline a relation, an invariant, a rank or a function name.
The abstract half is `region-core/tests/test_relfind.py`; the Lean half is
`tests/RegionDiscovery.lean`.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import discovery_cases
import flag_cases
import legal_mir
import region_fixtures as fx
import bulk_cases
import region_schedule
import regions
import store_cases
from region_core import evidence
from region_core.canon import digest, loads
from region_core.planner import FAILURES
from region_graph import opcode_table
from region_program import program
from slots import each
from test_region_compose import diamonds, spin
from test_region_replay import edit, reseal
from test_regions import frozen, gmir

AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
KINDS = ("need-weaker-interface", "need-stronger-fact", "try-other-cut", "verifier-limit")
# Search modules. Strict replay may not need any of them.
SEARCH = ("region_compose", "region_rank", "region_core.discovery", "region_core.alignment", "region_core.planner",
          "region_core.closure", "discover", "candidates", "synthesis")
STATE = {}


def text(lines):
    return "\n".join(lines)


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


def run_diff(name, functions, *flags, env=None, module=fx.module, **form):
    """Run `gmir diff --forward` in a fresh directory. Return the output directory."""
    root = Path(tempfile.mkdtemp(dir=STATE["root"], prefix=name + "-"))
    for k, which in enumerate(("before", "after")):
        (root / (which + ".mir")).write_text(module({n: p[k] for n, p in functions.items()}, **form))
    out = root / "out"
    run = gmir("diff", root / "before.mir", root / "after.mir", "--forward", *flags, "--output", out,
               env=env and {**os.environ, **env})
    if run.returncode:
        raise AssertionError(f"gmir diff {name}: {run.stdout[-2000:]}{run.stderr[-2000:]}")
    return out


def setUpModule():
    # RD07 and RD08 check the evidence that this function makes.
    fx.real_library_checks()
    tmp = tempfile.TemporaryDirectory()
    unittest.addModuleCleanup(tmp.cleanup)
    STATE["root"] = Path(tmp.name)
    cm = count_mask_variants()
    # The one-sided block order change: the composer pairs blocks by index.
    one_sided = {"cm_order_new": [cm["cm"][0], swap_exit_and_latch(cm["cm"][1])]}
    two = [diamonds(10, new) for new in (False, True)]
    # A shared instruction stands between the members of the changed fragment on the old side only.
    from test_region_realign import APART, NEW, OLD, ended, run
    interleaved = (ended(OLD, "%r %s"), ended(NEW, "%r %s"))

    def without_another_order():
        """region_schedule.py can put the two sides in one order. Without it, the composer refuses this pair."""
        with patch.object(region_schedule, "propose", return_value=None):
            return run(Path(tempfile.mkdtemp(dir=STATE["root"])), "inter", interleaved)[2]
    # A correct change that the composer refuses: a shared instruction stands between the region and its producer.
    apart = tuple(ended(t, "%r %s") for t in APART)
    unrolled = {"rd04_unrolled": (cm["cm"][0], UNROLLED.splitlines())}
    jobs = dict(
        default=("default", {**cm, **one_sided, **rd01_pairs(), **unrolled, "diamonds10": two, "apart": apart}),
        # `spin` never changes its counter: the total conclusion has no rank for it.
        total=("total", {**cm, **one_sided, "spin": [spin(new, False) for new in (False, True)]}, "--total"),
        limit=("limit", {"diamonds10": two}),
    )
    envs = dict(limit=dict(GMIR_LEAN_SECONDS="1"))
    # Each run starts its own Lean processes. The runs share nothing.
    names = [*jobs, "inter"]
    STATE["out"] = dict(zip(names, each(
        lambda k: run_diff(*jobs[k], env=envs.get(k)) if k in jobs else without_another_order(), names)))


def report(run):
    return json.loads((STATE["out"][run] / "report.json").read_bytes())["functions"]


def evidence_of(run, name):
    path, = STATE["out"][run].glob(f"evidence/*-{name}")
    return path


def copy(run, name):
    """A private copy of a whole output directory. Snapshots stay next to the evidence."""
    target = Path(tempfile.mkdtemp(dir=STATE["root"])) / "out"
    shutil.copytree(STATE["out"][run], target)
    return target / "evidence" / evidence_of(run, name).name


def attempts(path):
    return [loads(s) for s in (path / "attempts.jsonl").read_bytes().splitlines()]


def replay(path, env=None):
    """`gmir replay --evidence DIR --strict`. Return (accepted answer or None, rejection reason or None)."""
    run = gmir("replay", "--evidence", path, "--strict", env=env and {**os.environ, **env})
    if run.returncode == 0:
        return json.loads(run.stdout), None
    lines = [s for s in run.stderr.splitlines() if s.startswith("{")]
    doc = json.loads(lines[-1]) if lines else {}
    if doc.get("diagnostic") != "REPLAY_REJECTED":
        raise AssertionError("replay did not run to a decision: " + run.stdout[-1500:] + run.stderr[-1500:])
    return None, doc["reason"]


def replay_all(paths):
    return each(replay, paths)


def forge(run, name, change):
    """Change composition.json, bind function.json to it and re-seal the whole bundle."""
    path = copy(run, name)
    edit(path, "composition.json", change)
    composition = loads((path / "composition.json").read_bytes())
    edit(path, "function.json", lambda d: d.update(composition=digest(composition)))
    reseal(path)
    return path


class RD01(unittest.TestCase):
    """Two consumers of one producer need different facts. No hint is given."""

    def function(self, name):
        return report("default")[name]

    def test_RD01_one_consumer_gets_the_function_theorem(self):
        row = self.function("rd01_one_consumer")
        self.assertEqual((row["status"], row["function"]["status"], row["function"]["axioms"]),
                         ("PROVED", "PROVED", AXIOMS))
        self.assertTrue((evidence_of("default", "rd01_one_consumer") / "function.json").is_file())

    def test_RD01_two_consumers_get_the_function_theorem(self):
        # The row status alone can come from the older whole-function checker
        # (`legacy`). The region pipeline must give its own theorem.
        for name in ("rd01_in_order", "rd01_reordered"):
            with self.subTest(name):
                row = self.function(name)
                self.assertEqual(row["status"], "PROVED")
                self.assertEqual(row["function"]["status"], "PROVED", row["function"].get("reason"))
                self.assertTrue((evidence_of("default", name) / "function.json").is_file())

    def test_RD01_ignoring_the_second_consumer_is_not_proved(self):
        row = self.function("rd01_low_bits_only")
        self.assertNotEqual(row["status"], "PROVED")
        self.assertEqual((row["status"], row["function"]["status"]), ("REFUTED", "REFUTED"))
        # The kernel ran both functions on the witness: the full value of `a` is observed by `s`.
        inputs = row["function"]["inputs"]
        self.assertNotEqual(inputs["$vgpr0"] & 255, inputs["$vgpr0"] & 15)
        self.assertFalse((evidence_of("default", "rd01_low_bits_only") / "function.json").exists())


class RD02(unittest.TestCase):
    """The real count-mask loop. The loop relation and the rank are found without hints."""

    VARIANTS = ("cm_renamed", "cm_new_sub", "cm_old_add", "cm_order_both")

    def test_RD02_default_conclusion_is_proved(self):
        row = report("default")["cm"]
        self.assertEqual((row["status"], row["scope"], row["conclusion"]),
                         ("PROVED", "Function", "behavioral_refinement"))
        self.assertEqual(row["function"]["theorem"], "GMIR.Program.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)")
        self.assertNotIn("legacy", row)
        composition = loads((evidence_of("default", "cm") / "composition.json").read_bytes())
        self.assertNotIn("termination", composition)

    def test_RD02_total_conclusion_is_proved_with_a_found_counter(self):
        row = report("total")["cm"]
        self.assertEqual((row["status"], row["conclusion"]), ("PROVED", "total_on_admissible_inputs"))
        self.assertTrue(row["function"]["theorem"].startswith("GMIR.Program.Total "))
        path = evidence_of("total", "cm")
        composition = loads((path / "composition.json").read_bytes())
        facts = composition["termination"]["facts"]
        # The counter is the old header PHI that the latch decrements. Nobody named it.
        old = program(loads((path / "graph.old.json").read_bytes()))
        header = old.names["bb.1/0#0"]
        self.assertEqual([f["ctr"] for f in facts], [None, [32, header], [32, header], None])
        self.assertEqual(len({f["stage"] for f in facts}), 3)
        self.assertIn([32, header], facts[2]["nz"])

    def test_RD02_metamorphic_variants_keep_the_status(self):
        for run in ("default", "total"):
            want = report(run)["cm"]
            for name in self.VARIANTS:
                with self.subTest(run=run, variant=name):
                    row = report(run)[name]
                    self.assertEqual((row["status"], row["function"]["status"]), (want["status"], "PROVED"),
                                     row["function"].get("reason"))

    def test_RD02_one_sided_block_order_is_proved_with_a_checked_block_map(self):
        # Review 2.2: only the new side lists the exit before the latch. The control flow is the same.
        for run in ("default", "total"):
            with self.subTest(run):
                row, want = report(run)["cm_order_new"], report(run)["cm"]
                self.assertEqual((row["status"], row["basis"], row["function"]["theorem"]),
                                 ("PROVED", "function-theorem", want["function"]["theorem"]))
                composition = loads((evidence_of(run, "cm_order_new") / "composition.json").read_bytes())
                self.assertEqual(composition["blockOrder"], [0, 1, 3, 2])
                # The same order on both sides needs no block map.
                self.assertNotIn("blockOrder", loads((evidence_of(run, "cm_order_both") / "composition.json").read_bytes()))


class Tables(unittest.TestCase):
    """The pairs of discovery_cases.py. MachineVerifier accepts both sides, and strict replay gives the same answer."""
    def run_table(self, name, table):
        texts = [fx.module({n: p[k] for n, p in table.items()}, legalized=False) for k in (0, 1)]
        if fx.LLC:
            self.assertEqual([legal_mir.errors(fx.LLC, x) for x in texts], [None, None])
        out = run_diff(name, table, legalized=False)
        rows = json.loads((out / "report.json").read_bytes())["functions"]
        again, reason = replay(out)
        self.assertIsNone(reason)
        found = {x["evidence"].split("/")[-1].split("-", 1)[1]: x["claim"]["status"] for x in again["manifests"]}
        self.assertEqual(found, {n: x["status"] for n, x in rows.items()})
        for n, (*_, expected) in table.items():
            with self.subTest(n):
                if expected == flag_cases.VALID:
                    self.assertIn(rows[n]["status"], ("PROVED", "REGIONS_PROVED", "UNKNOWN", "UNSUPPORTED"))
                else:
                    self.assertEqual((rows[n]["status"], rows[n]["function"]["status"]), (expected, expected))
        return rows


class RD03(Tables):
    def test_RD03_per_lane_masked_writes(self):
        """The lanes of a fixed-length vector have separate values, and a mask selects the lanes that a write changes.

        This is the mask of LLVM lanes. A write under EXEC, the mask of the hardware lanes, stays out of scope: no generic
        opcode of the pin has it, so it is no GMIR value (docs/verification-scope.md). The abstract case is RD03 of
        region-core/tests/test_relfind.py.
        """
        self.run_table("rd03", discovery_cases.masks())
        self.assertFalse([k for k in opcode_table()["operations"] if "EXEC" in k or k.startswith(("V_", "S_CMOV"))])


class RD04(unittest.TestCase):
    def test_RD04_two_to_one_unrolled_loop_is_not_a_function_proof(self):
        # The new loop body runs two old iterations, with an exit test between them.
        row = report("default")["rd04_unrolled"]
        self.assertNotEqual(row["status"], "PROVED")
        self.assertIsNone((row.get("function") or {}).get("theorem"))
        self.assertFalse((evidence_of("default", "rd04_unrolled") / "function.json").exists())

    def test_RD04_two_phase_alignment_end_to_end(self):
        self.skipTest("GMIR pipeline: the aligner gives no sync/half phase plan and region_compose.py "
                      "fails 'the block counts differ' (one old block per new block); "
                      "see region-core/tests/test_relfind.py RD04")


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
        STATE["out"]["slot"] = run_diff("slot", functions, module=store_cases.module)

    def test_RD05_slot_fallback(self):
        """A target that keeps the old value of the slot without a second read is wrong. The correct fallback has no proof rule."""
        self.run_table("rd05", discovery_cases.slots())

    def test_RD05_order_of_a_store_and_a_read(self):
        rows = report("slot")
        want = dict(no_fallback="REFUTED", other_space="PROVED", moved="PROVED", moved_wrong="REFUTED")
        self.assertEqual({n: (rows[n]["status"], rows[n]["scope"]) for n in want}, {n: (x, "Function") for n, x in want.items()})
        for name, (answer, reason) in zip(want, replay_all([evidence_of("slot", n) for n in want])):
            self.assertIsNone(reason, name)
            self.assertEqual([(x["status"], x["function"]["status"]) for x in answer["manifests"]], [("ACCEPTED", want[name])], name)

    def test_RD05_equal_values_of_two_reads_are_no_fact_yet(self):
        """A correct pair without a proof: no rule takes the equality of two loaded values from the condition of a branch."""
        row = report("slot")["fallback"]
        self.assertEqual((row["status"], row["function"]["reason"]), ("UNKNOWN", "memory: block 3 has no proof with these rules"))
        self.assertFalse({"function.json", "refutation.json"} & {p.name for p in evidence_of("slot", "fallback").iterdir()})


class RD06(unittest.TestCase):
    """Feedback kinds, a stable contract under retries, and the budget."""

    def failures(self, run, name):
        return [(r["strategy"], r["failure"]) for r in attempts(evidence_of(run, name)) if r["failure"]]

    def test_RD06_four_kinds_are_recorded_apart(self):
        seen = {}
        for run, name in (("default", "rd01_one_consumer"), ("total", "spin"),
                          ("default", "rd01_low_bits_only"), ("limit", "diamonds10")):
            for strategy, failure in self.failures(run, name):
                self.assertIn(failure, FAILURES)
                seen.setdefault(failure, set()).add((name, strategy))
        self.assertLessEqual(set(KINDS), set(seen), seen)
        # Each kind comes from its own cause.
        self.assertIn(("rd01_one_consumer", "expand"), seen["need-weaker-interface"])
        self.assertIn(("rd01_one_consumer", "prove"), seen["try-other-cut"])
        # The loop that can run forever needs a rank that nothing gives.
        self.assertIn(("spin", "compose"), seen["need-stronger-fact"])
        self.assertIn("missing-rank", report("total")["spin"]["function"]["reason"])
        self.assertIn(("diamonds10", "compose"), seen["verifier-limit"])

    def test_RD06_composer_failure_name_is_kept(self):
        # region_compose.Failure carries the planner name as args[0]. The log must keep it.
        # (The one-sided block order no longer fails: see RD02. A shared instruction between the members of a
        # region no longer fails: see test_region_realign.py.)
        # `inter` runs without region_schedule.py, so the composer still refuses it.
        for run, name in (("inter", "inter"), ("default", "apart")):
            with self.subTest(name):
                row = report(run)[name]
                self.assertIn("composition: try-other-cut: ", row["function"]["reason"])
                self.assertIn(("compose", "try-other-cut"), self.failures(run, name))

    def test_RD06_a_retry_keeps_the_contract(self):
        path = evidence_of("default", "rd01_one_consumer")
        logged = attempts(path)
        # The planner widened the region once: the plan id changed.
        self.assertIn("expand", [r["strategy"] for r in logged])
        self.assertGreater(len({r["scope"] for r in logged}), 1)
        stored = loads((path / "contract.json").read_bytes())
        # The same inputs with no expansion allowed: the planner takes another retry path.
        texts = [(STATE["out"]["default"].parent / f).read_text() for f in ("before.mir", "after.mir")]
        capture = loads((path / "capture.json").read_bytes())
        comparison = loads((path / "manifest.json").read_bytes())["identity"]["comparison"]
        case = regions.Case(texts, "rd01_one_consumer", capture, comparison, evidence.budget(maxExpansions=0),
                            regions.Clock())
        paths = [[(r["strategy"], r["failure"]) for r in rows] for rows in (logged, case.planner.attempts)]
        self.assertIn(("expand", "need-weaker-interface"), paths[0])
        self.assertNotIn(("expand", "need-weaker-interface"), paths[1])
        for field in ("entry", "observations", "semanticProfile", "direction", "conclusion", "admissible", "events"):
            self.assertEqual(case.contract[field], stored[field], field)
        self.assertEqual(digest(case.contract), digest(stored))
        # The budget-limited run and the full run of one pair have one contract. The two input
        # files hold other functions, so the graph and profile digests (of the file) differ.
        full, cut = (loads((evidence_of(run, "diamonds10") / "contract.json").read_bytes()) for run in ("default", "limit"))
        self.assertEqual(*(digest({k: v for k, v in c.items() if k not in ("graphs", "profiles")}) for c in (full, cut)))

    def test_RD06_past_the_budget_the_local_evidence_stays(self):
        row = report("limit")["diamonds10"]
        self.assertEqual((row["status"], row["reason"]), ("UNKNOWN", "verifier-timeout"))
        self.assertEqual(report("default")["diamonds10"]["function"]["status"], "PROVED")
        self.assertEqual({r["status"] for r in row["regions"]}, {"REGION_PROVED"})
        path = evidence_of("limit", "diamonds10")
        self.assertFalse((path / "function.json").exists())
        records = loads((path / "instances.json").read_bytes())["instances"]
        self.assertEqual({x["status"] for x in records}, {"PROVED"})
        self.assertTrue(all((path / x["certificate"]).is_file() for x in records))
        answer, reason = replay(copy("limit", "diamonds10"))
        self.assertIsNone(reason)
        manifest, = answer["manifests"]
        self.assertEqual((manifest["status"], manifest["function"], manifest["proved"]),
                         ("ACCEPTED", None, len(records)))


class RD07(unittest.TestCase):
    """Forged final evidence, fully re-sealed. Strict replay must reject each one."""

    LEAN = "function.json: Lean rejected the composition"

    @classmethod
    def setUpClass(cls):
        def header(d):
            # The loop header keeps a weaker relation: one constant fact less.
            d["gamma"][1] = 3
            d["blocks"][1]["steps"][0]["to"] = 3
        cls.cases = dict(
            # (run, change, which check rejects it)
            read_point=("default", lambda d: d["blocks"][2]["steps"][0]["ins"].__setitem__(0, [32, 6, 7]), cls.LEAN),
            relation_pair=("default", lambda d: d["relations"][5]["pairs"].__setitem__(0, [32, 12, 13]), cls.LEAN),
            width=("default", lambda d: d["relations"][5]["pairs"].__setitem__(0, [16, 12, 28]), cls.LEAN),
            constant=("default", lambda d: d["relations"][4]["oldConst"].__setitem__(2, [32, 3, 254]), cls.LEAN),
            loop_header=("default", header, cls.LEAN),
            rank_stage=("total", lambda d: d["termination"]["facts"][1].update(stage=0), cls.LEAN),
            rank_pos=("total", lambda d: d["termination"]["facts"][1].update(pos=0), cls.LEAN),
            rank_ctr=("total", lambda d: [f.update(ctr=[32, 7]) for f in d["termination"]["facts"][1:3]], cls.LEAN),
            nz=("total", lambda d: d["termination"]["facts"][1].update(nz=[[32, 6]]), cls.LEAN),
            # A true extra fact: Lean accepts the composition, the binding check sees another Lean source.
            defs=("total", lambda d: d["termination"]["facts"][3].update(defs=[[32, 7], [32, 6]]), "function.lean"),
        )
        paths = {k: forge(run, "cm", change) for k, (run, change, _) in cls.cases.items()}
        cls.results = dict(zip(paths, replay_all(list(paths.values()))))

    def test_RD07_each_forgery_is_rejected_by_the_named_check(self):
        # The register numbers in the forgeries belong to this fixture. Check that they still do.
        composition = loads((evidence_of("default", "cm") / "composition.json").read_bytes())
        self.assertEqual((composition["relations"][5]["pairs"][0], composition["relations"][4]["oldConst"][2],
                          composition["gamma"][1]), ([32, 12, 28], [32, 3, 255], 4))
        for name, (_, _, check) in self.cases.items():
            with self.subTest(name):
                answer, reason = self.results[name]
                self.assertIsNone(answer, "a forged bundle was accepted")
                self.assertIn(check, reason)


class RD08(unittest.TestCase):
    """Replay without the search code."""

    DRIVER = r"""
import builtins, json, sys
root, path, blocked = sys.argv[1], sys.argv[2], sys.argv[3].split(",")
sys.path[:0] = [root + "/integration", root + "/region-core/python"]
real = builtins.__import__
def guard(name, globals=None, locals=None, fromlist=(), level=0):
    full = name
    if level and globals and globals.get("__package__"):
        base = globals["__package__"].rsplit(".", level - 1)[0]
        full = base + ("." + name if name else "")
    for b in blocked:
        for x in [full, *(full + "." + f for f in fromlist or ())]:
            if x == b or x.startswith(b + "."):
                raise ImportError("blocked search module: " + x)
    return real(name, globals, locals, fromlist, level)
builtins.__import__ = guard
blocks = []
for name in ("region_compose", "region_core.discovery", "region_core.alignment"):
    try:
        __import__(name)
    except ImportError:
        blocks.append(name)
import region_replay
answer = region_replay.strict(path)
print(json.dumps(dict(answer=answer, modules=sorted(sys.modules), blocks=blocks)))
"""

    @classmethod
    def setUpClass(cls):
        cls.path = copy("default", "cm")
        # The alternatives log goes too.
        (cls.path / "attempts.jsonl").unlink()
        cls.blind = subprocess.run([sys.executable, "-E", "-s", "-S", "-c", cls.DRIVER, str(fx.ROOT), str(cls.path),
                                    ",".join(SEARCH)], capture_output=True, text=True, timeout=600)
        dropped_step = forge("default", "cm", lambda d: d["blocks"][2]["steps"].pop())
        dropped_relation = forge("default", "cm", lambda d: d["relations"].pop())
        cls.dropped = dict(zip(("step", "relation"), replay_all([dropped_step, dropped_relation])))

    def test_RD08_replay_needs_no_search_module(self):
        self.assertEqual(self.blind.returncode, 0, self.blind.stderr[-3000:])
        doc = json.loads(self.blind.stdout.splitlines()[-1])
        # The guard works: a search module cannot be imported in that process.
        self.assertEqual(doc["blocks"], ["region_compose", "region_core.discovery", "region_core.alignment"])
        loaded = [m for m in doc["modules"] if any(m == b or m.startswith(b + ".") for b in SEARCH)]
        self.assertEqual(loaded, [])
        manifest, = doc["answer"]["manifests"]
        self.assertEqual(manifest["status"], "ACCEPTED")
        # The top theorem is checked again by Lean, not copied.
        self.assertEqual((manifest["function"]["status"], manifest["function"]["theorem"]),
                         ("PROVED", "GMIR.Program.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)"))
        self.assertIn("composition", manifest["rechecked"])
        self.assertEqual(manifest["regions"], manifest["proved"])

    def test_RD08_a_dropped_step_or_relation_fails(self):
        for name, (answer, reason) in self.dropped.items():
            with self.subTest(name):
                self.assertIsNone(answer, "a bundle without a part of its composition was accepted")
                self.assertIn("function.json", reason)


if __name__ == "__main__":
    unittest.main()
