"""S16: the Phase 1 checker defects F1-F8 and F12, with no Python binding check in the path.

Each case takes the composition of a correct pair and gives it to the trusted renderer and
to Lean together with a wrong program or a wrong proposal. `region_program.check` is called
directly: `region_core.binding` and `region_core.check` do not run. The rejection must come
from Lean, or from the renderer when the proposal does not even cover the program.
"""
import json
import os
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
import region_compose
import region_edges
import region_program
from region_core.canon import RegionError, canonical, digest, loads
from region_replay import project
from test_region_compose import AXIOMS, diamonds
from test_regions import gmir

HEAD = ["bb.0:", "liveins: $sgpr0, $sgpr1", "%0:_(i32) = COPY $sgpr0", "%1:_(i32) = COPY $sgpr1",
        "%2:_(i32) = G_CONSTANT i32 0", "%3:_(i32) = G_CONSTANT i32 255", "%4:_(i32) = G_CONSTANT i32 15"]


def mask(new):
    """The changed fragment: `(x & 255) & 15` against `x & 15`. The result is %6."""
    return ["%6:_(i32) = G_AND %0, %4"] if new else ["%5:_(i32) = G_AND %0, %3", "%6:_(i32) = G_AND %5, %4"]


def exits(new, crossed=False):
    """Two returning blocks. `crossed` returns each value from the other block."""
    first, second = ("%1", "%6") if crossed else ("%6", "%1")
    return [*HEAD, *mask(new), "%7:_(i1) = G_ICMP intpred(eq), %1(i32), %2", "G_BRCOND %7(i1), %bb.2", "G_BR %bb.1",
            "bb.1:", f"$sgpr0 = COPY {first}(i32)", "S_ENDPGM 0, implicit $sgpr0",
            "bb.2:", f"$sgpr0 = COPY {second}(i32)", "S_ENDPGM 0, implicit $sgpr0"]


def guarded(new, hoisted=False):
    """A division that runs only when the divisor is not zero. `hoisted` moves it to the entry."""
    div = "%8:_(i32) = G_UDIV %0, %1"
    return [*HEAD, *mask(new), *([div] if hoisted else []), "%7:_(i1) = G_ICMP intpred(eq), %1(i32), %2",
            "G_BRCOND %7(i1), %bb.2", "G_BR %bb.1",
            "bb.1:", *([] if hoisted else [div]), "$sgpr0 = COPY %8(i32)", "S_ENDPGM 0, implicit $sgpr0",
            "bb.2:", "$sgpr0 = COPY %6(i32)", "S_ENDPGM 0, implicit $sgpr0"]


def joined(new, swapped=False):
    """A join whose PHI takes one value on each edge. Both values come from the entry block."""
    left, right = ("%1", "%6") if swapped else ("%6", "%1")
    return [*HEAD, *mask(new), "%7:_(i1) = G_ICMP intpred(eq), %1(i32), %2", "G_BRCOND %7(i1), %bb.2", "G_BR %bb.1",
            "bb.1:", "G_BR %bb.3", "bb.2:", "G_BR %bb.3",
            "bb.3:", f"%8:_(i32) = G_PHI {left}(i32), %bb.1, {right}(i32), %bb.2", "$sgpr0 = COPY %8(i32)",
            "S_ENDPGM 0, implicit $sgpr0"]


def two_outputs(new, swapped=False):
    a, b = ("$sgpr1", "$sgpr0") if swapped else ("$sgpr0", "$sgpr1")
    return [*HEAD, *mask(new), f"{a} = COPY %6(i32)", f"{b} = COPY %1(i32)", "S_ENDPGM 0, implicit $sgpr0, implicit $sgpr1"]


# Two regions. The second reads the output of the first through `m`.
CHAIN = ("%a = G_AND %x, #255\n%b = G_AND %a, #15\n%m = G_XOR %b, %y\n%c = G_AND %m, #127\n%d = G_AND %c, #7\n"
         "%r = G_XOR %d, %x",
         "%b = G_AND %x, #15\n%m = G_XOR %b, %y\n%d = G_AND %m, #7\n%r = G_XOR %d, %x")


def replaced(lines, old, new):
    assert sum(old in s for s in lines) == 1, (old, lines)
    return [s.replace(old, new) for s in lines]


def wrong_programs():
    """name -> (correct pair, wrong new function)."""
    one = [diamonds(1, new) for new in (False, True)]
    at = next(k for k, s in enumerate(one[1]) if s.startswith("G_BRCOND"))
    inverted = list(one[1])
    inverted[at] = inverted[at].replace("%bb.2", "%bb.1")
    inverted[at + 1] = inverted[at + 1].replace("%bb.1", "%bb.2")
    assert inverted[at] != one[1][at] and inverted[at + 1] != one[1][at + 1]
    return dict(
        F2_inverted_guard=(one, inverted),
        F3_phi_inputs=([joined(False), joined(True)], joined(True, swapped=True)),
        F4_crossed_exits=([exits(False), exits(True)], exits(True, crossed=True)),
        F6_trap_moved_up=([guarded(False), guarded(True)], guarded(True, hoisted=True)),
        F7_return_register=([two_outputs(False), two_outputs(True)], two_outputs(True, swapped=True)))


@fx.real_library_check
class LeanBinding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        root = Path(cls.tmp.name)
        cls.wrong = wrong_programs()
        pairs = {name: pair for name, (pair, _) in cls.wrong.items()}
        pairs["chain"] = [fx.block(text, "%r") for text in CHAIN]
        for k, which in enumerate(("before", "after")):
            (root / (which + ".mir")).write_text(fx.module({name: pair[k] for name, pair in pairs.items()}))
        run = gmir("diff", root / "before.mir", root / "after.mir", "--forward", "--output", root / "out")
        native_report.completed(run)
        cls.rows = native_report.functions(root / "out")
        # The same old functions against the wrong new ones, through the whole pipeline.
        (root / "wrong").mkdir()
        (root / "wrong/before.mir").write_text(fx.module({name: pair[0] for name, (pair, _) in cls.wrong.items()}))
        (root / "wrong/after.mir").write_text(fx.module({name: lines for name, (_, lines) in cls.wrong.items()}))
        run = gmir("diff", root / "wrong/before.mir", root / "wrong/after.mir", "--forward", "--output", root / "wrong/out")
        native_report.completed(run)
        cls.wrong_rows = native_report.functions(root / "wrong/out")
        cls.evidence = {p.name.split("-", 1)[1]: p for p in (root / "out/evidence").iterdir()}

    def load(self, name):
        """The correct pair must have its function theorem first: the test is about the wrong one."""
        row = self.rows[name]
        self.assertEqual((row["status"], row["function"]["status"], row["function"]["axioms"]),
                         ("PROVED", "PROVED", AXIOMS), row["function"])
        path = self.evidence[name]
        graphs = {s: loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
        records = loads((path / "instances.json").read_bytes())["instances"]
        jobs = {x["certificate"]: ((path / x["certificate"]).read_bytes(), (path / x["rewrite"]).read_bytes())
                for x in records}
        doc = region_compose.compose(graphs, loads((path / "coverage.json").read_bytes()), records)
        self.assertEqual(region_program.check(doc, graphs, jobs)["axioms"], AXIOMS)
        return doc, graphs, jobs

    def lean_rejects(self, doc, graphs, jobs, by=("Lean",)):
        """Return who rejected: `Lean`, or `renderer` when the proposal does not fit the program."""
        try:
            region_program.check(doc, graphs, jobs)
        except region_program.Rejected as exc:
            self.assertIn("Lean rejected the composition", str(exc))
            who = "Lean"
        except (RegionError, region_program.Unsupported):
            who = "renderer"
        else:
            self.fail("the wrong evidence passed")
        self.assertIn(who, by)
        return who

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_wrong_program_under_a_correct_proposal(self):
        """F2, F3, F4, F6, F7: the proposal of the correct pair, the graph of a wrong new function."""
        for name, (_, lines) in self.wrong.items():
            with self.subTest(name):
                doc, graphs, jobs = self.load(name)
                bad = project(fx.module({name: lines}), name, "new")[2].doc
                self.assertNotEqual(digest(bad), digest(graphs["new"]))
                # The forger binds the proposal to the wrong graph.
                forged = dict(loads(canonical(doc)), graphs=dict(old=digest(graphs["old"]), new=digest(bad)))
                # An edge or a PHI is checked by Lean. A changed instruction in a step that the proposal
                # calls shared, or a moved one, is found by the renderer: it compares the two lists itself.
                by = "Lean" if name in ("F2_inverted_guard", "F3_phi_inputs") else "renderer"
                pair = dict(old=graphs["old"], new=bad)
                if by == "Lean":
                    self.lean_rejects(forged, pair, jobs, ("renderer",))
                    sides = region_program.steps_of(forged, pair, region_program.programs(pair))
                    forged["edgeProofs"] = region_edges.obligations(sides["old"], sides["new"])
                self.lean_rejects(forged, pair, jobs, (by,))

    def test_the_pipeline_never_proves_a_wrong_program(self):
        for name in self.wrong:
            with self.subTest(name):
                row = self.wrong_rows[name]
                # The kernel runs both functions on one entry state and proves the difference.
                self.assertEqual((row["status"], row["function"]["status"], row["function"]["axioms"]),
                                 ("REFUTED", "REFUTED", AXIOMS))
                self.assertTrue(row["function"]["theorem"].startswith("¬ GMIR.Program.Refines"))
                # The moved division traps where the old function returns.
                self.assertEqual(row["function"]["ends"], dict(
                    old="returns", new="undefined" if name == "F6_trap_moved_up" else "returns"))

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_wrong_proposal_for_a_correct_program(self):
        """F1, F5, F12: certificates, relations and the order of the steps come from the proposal."""
        doc, graphs, jobs = self.load("chain")
        steps = [s for s in doc["blocks"][0]["steps"] if s["kind"] == "region"]
        self.assertEqual(len(steps), 2)
        self.assertNotEqual(steps[0]["certificate"], steps[1]["certificate"])

        def regions(d):
            return [s for s in d["blocks"][0]["steps"] if s["kind"] == "region"]

        def borrow(d):  # F1: one region takes the certificate of the other.
            regions(d)[1]["certificate"] = regions(d)[0]["certificate"]

        def indirect(d):  # F5: the second region reads the input of the first in place of its own.
            regions(d)[1]["ins"] = regions(d)[0]["ins"]

        def reorder(d):  # F12: the two region steps change places. The second depends on the first.
            a, b = regions(d)
            for key in ("ins", "outs", "oldConst", "newConst", "certificate"):
                a[key], b[key] = b[key], a[key]
        for name, change in dict(F1_borrowed_certificate=borrow, F5_indirect_input=indirect,
                                 F12_region_order=reorder).items():
            with self.subTest(name):
                forged = loads(canonical(doc))
                change(forged)
                self.lean_rejects(forged, graphs, jobs)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_relabelled_conclusion(self):
        """F8: the total conclusion is another theorem. A rank that Lean cannot check gives nothing."""
        doc, graphs, jobs = self.load("F2_inverted_guard")
        contract = loads((self.evidence["F2_inverted_guard"] / "contract.json").read_bytes())
        inputs = contract["entry"]["inputs"]
        total = dict(contract, conclusion=region_program.TOTAL, admissible={"and": [dict(defined=x["slot"]) for x in inputs]})
        ins = [list(x) for x in region_program.admissible(total)]
        # Each block claims stage 0: no edge decreases the rank.
        flat = [dict(defs=[], consts=[], nz=[], stage=0, pos=0, ctr=None) for _ in doc["blocks"]]
        forged = dict(loads(canonical(doc)), conclusion=region_program.TOTAL, termination=dict(inputs=ins, facts=flat))
        with self.assertRaises(region_program.Rejected) as caught:
            region_program.check(forged, graphs, jobs, contract=total)
        self.assertIn("Lean rejected the composition", str(caught.exception))
        # The label alone, without the rank, does not reach Lean at all.
        with self.assertRaises(RegionError):
            region_program.check(dict(loads(canonical(doc)), conclusion=region_program.TOTAL), graphs, jobs, contract=total)


if __name__ == "__main__":
    unittest.main()
