"""Review 2.2, RD06: a failed composition goes back to the planner.

After the composer refuses a plan, the batch asks the planner for the next
attempt: a wider region when the composer names context pairs, else the next
plan of the aligner. The contract never changes. Each round is in the report
row (`alignmentRounds`) and in `attempts.jsonl`. When no round gives the
function theorem, retain the first plan with complete local proofs.
"""
from argparse import Namespace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
import gisel
import region_compose
import region_replay
import region_schedule
import regions
from region_core.canon import digest, expand, loads
from worker import BIN

RET = "S_ENDPGM 0, implicit $vgpr0"
# A shared instruction `s` stands between the two members of the changed fragment on the old side only.
OLD = "%a = G_AND %x, #255\n%s = G_ADD %x, %y\n%b = G_AND %a, #15\n%r = G_XOR %b, %y"
NEW = "%b = G_AND %x, #15\n%r = G_XOR %b, %y\n%s = G_ADD %x, %y"
# The composer has no proof for the next three pairs. Each one is a correct change.
# The changed fragment is `%a` and `%r`. The shared instruction `s` needs `%a`, and `%r` needs `s`.
CYCLE = ("%a = G_ADD %x, %y\n%s = G_MUL %a, %y\n%r = G_XOR %s, %a",
         "%a = G_ADD %y, %x\n%s = G_MUL %a, %y\n%r = G_XOR %a, %s")
# The XOR operands exchange places. The two orders need different local statements.
OTHER = ("%a = G_AND %x, #255\n%s = G_ADD %x, %y\n%b = G_AND %a, #15\n%r = G_XOR %b, %s\n%t = G_MUL %s, %r",
         "%b = G_AND %x, #15\n%s = G_ADD %y, %x\n%r = G_XOR %s, %b\n%t = G_MUL %r, %s")
# The changed fragment needs the shared `%a`, and the shared `s` stands between them.
APART = ("%a = G_AND %x, #255\n%s = G_ADD %a, %y\n%b = G_AND %a, #15\n%r = G_XOR %b, %s",
         "%a = G_AND %x, #255\n%s = G_ADD %a, %y\n%b = G_AND %x, #15\n%r = G_XOR %b, %s")
# The same change with the shared instruction in the same place on both sides.
PLAIN = ("%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %y\n%s = G_ADD %r, %x",
         "%b = G_AND %x, #15\n%r = G_XOR %b, %y\n%s = G_ADD %r, %x")


def ended(text, outputs):
    return [*fx.block(text, outputs), RET]


def run(root, name, pair):
    """`gmir diff --forward` in this process. Return the row, the evidence directory and the output directory."""
    for k, which in enumerate(("before", "after")):
        (root / (which + ".mir")).write_text(fx.module({name: pair[k]}))
    out = Path(tempfile.mkdtemp(dir=root)) / "out"
    args = Namespace(before=root / "before.mir", after=root / "after.mir", forward=True, diff_only=False,
                     output=out, command="diff", no_cache=True)
    gisel.diff(args)
    evidence, = out.glob("evidence/*")
    return native_report.functions(out)[name], evidence, out


def attempts(path):
    return [json.loads(x) for x in (path / "attempts.jsonl").read_text().splitlines()]


@unittest.skipUnless(BIN.is_file(), "requires a built GMIR worker and Lean")
class Realign(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    @fx.real_library_check
    def test_a_shared_instruction_between_the_members_is_proved_in_the_first_round(self):
        """The composer finds an order of the block (region_schedule.py), so no other plan is necessary."""
        row, path, out = run(self.root, "inter", (ended(OLD, "%r %s"), ended(NEW, "%r %s")))
        self.assertEqual((row["status"], row["basis"], row["function"]["axioms"]),
                         ("PROVED", "function-theorem", ["Classical.choice", "Quot.sound", "propext"]))
        self.assertNotIn("alignmentRounds", row)
        self.assertIn("schedule", loads((path / "composition.json").read_bytes()))
        answer, = region_replay.strict(out)["manifests"]
        self.assertEqual((answer["status"], answer["function"]["status"], answer["claim"]["basis"]),
                         ("ACCEPTED", "PROVED", "function-theorem"))

    def retried(self, pair, outputs, step, schedule=True):
        """Run a pair that no round proves. Check the budget, the contract and the evidence. Return the rounds.

        `step` gives the second plan: `expand` (a wider region) or `realign` (the next plan of the aligner).
        Without `schedule`, the composer does not look for another order of the block (region_schedule.py).
        """
        pair = tuple(ended(t, outputs) for t in pair)
        if schedule:
            row, path, out = run(self.root, "f", pair)
        else:
            with patch.object(region_schedule, "propose", return_value=None):
                row, path, out = run(self.root, "f", pair)
        rounds = row["alignmentRounds"]
        # SHORTFALL: the change is correct, and no round gives the theorem.
        self.assertEqual((row["status"], row["basis"], row["function"]["status"]),
                         ("REGIONS_PROVED", "regions", "REGIONS_PROVED"))
        self.assertGreaterEqual(len(rounds), 2)
        self.assertLessEqual(len(rounds), 4)
        self.assertEqual([x["round"] for x in rounds], list(range(len(rounds))))
        # Only the plan changes between the rounds.
        self.assertEqual(len({x["contract"] for x in rounds}), 1)
        self.assertEqual(rounds[0]["contract"], digest(loads((path / "contract.json").read_bytes())))
        # A plan that failed without the facts of the old program can have one more try with them.
        self.assertEqual(len({(x["alignment"], x.get("facts", False)) for x in rounds}), len(rounds))
        # The evidence is the one of the first plan, with its local proof.
        self.assertEqual(row["function"]["reason"], rounds[0]["reason"])
        self.assertEqual(loads((path / "alignment.json").read_bytes())["id"], rounds[0]["alignment"])
        self.assertEqual([x["status"] for x in loads((path / "instances.json").read_bytes())["instances"]], ["PROVED"])
        self.assertFalse((path / "function.json").exists())
        log = [(x["strategy"], x["failure"], x["detail"]) for x in attempts(path)]
        self.assertIn((step, "try-other-cut", rounds[0]["reason"]), log)
        self.assertEqual(log[-1], ("realign", "try-other-cut", "no other plan gives the function theorem"))
        answer, = region_replay.strict(out)["manifests"]
        self.assertEqual((answer["status"], answer["function"], answer["claim"]["status"]),
                         ("ACCEPTED", None, "REGIONS_PROVED"))
        return rounds

    @native_report.retired(native_report.DOCUMENTS)
    @fx.real_library_check
    def test_a_real_failure_is_retried_within_the_budget_and_the_first_plan_comes_back(self):
        rounds = self.retried(CYCLE, "%r %s", "expand")
        self.assertTrue(rounds[0]["reason"].startswith("composition: try-other-cut: "), rounds[0])

    @fx.real_library_check
    def test_without_another_order_a_failure_is_retried_and_the_first_plan_comes_back(self):
        # region_schedule.py can put the two sides in one order. Without it, no later round gives the theorem.
        rounds = self.retried((OLD, NEW), "%r %s", "expand", schedule=False)
        self.assertTrue(all("try-other-cut" in x["reason"] for x in rounds))
        # The local statement of the first round has its answer. The later round proves nothing again.
        self.assertEqual((rounds[0]["reusedLocalProofs"], rounds[1]["reusedLocalProofs"], rounds[1]["newLocalProofs"]),
                         (None, 1, 0))

    @fx.real_library_check
    def test_a_later_round_uses_the_local_proof_of_the_first_round_again(self):
        rounds = self.retried(OTHER, "%r %t", "realign")
        # Producer order pairs the two ANDs and the two ADDs. Positional
        # order needs two different obligations. Widening recovers the first.
        self.assertEqual([r["status"] for r in rounds[:3]],
                         ["REGIONS_PROVED", "REGIONS_REFUTED", "REGIONS_PROVED"])
        self.assertEqual([(r["reusedLocalProofs"], r["newLocalProofs"]) for r in rounds[1:3]],
                         [(0, 2), (1, 0)])

    @fx.real_library_check
    def test_equal_producers_pair_by_dependencies(self):
        # All four producers are ANDs. The definitions of the masks depend
        # on different entry registers, even across an extra instruction.
        old = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n%c = G_AND %y, #255\n%d = G_AND %c, #7\n%r = G_XOR %b, %d"
        new = "%d = G_AND %y, #7\n%b = G_AND %x, #15\n%r = G_XOR %d, %b"
        pair = tuple(ended(t, "%r") for t in (old, new))
        row, path, out = run(self.root, "f", pair)
        self.assertEqual(row["regionCounts"], {"REGION_PROVED": 1})
        if "alignmentRounds" in row:
            self.assertNotEqual(row["alignmentRounds"][0]["status"], "REGIONS_REFUTED")
        plan = loads((path / "alignment.json").read_bytes())
        self.assertEqual([x["kind"] for x in plan["alternatives"]], ["commute"])
        self.assertEqual(region_replay.strict(out)["manifests"][0]["status"], "ACCEPTED")

    @fx.real_library_check
    def test_positional_counterexample_does_not_win(self):
        pair = tuple(ended(t, "%r %t") for t in OTHER)
        align = regions.align
        queries = []
        local, whole = regions.symbolic.refute_path, regions.symbolic.refute

        def query(kind, solve):
            def call(*args, **kwargs):
                queries.append(kind)
                return solve(*args, **kwargs)
            return call

        with (patch.object(regions, "align", lambda *args: align(*args)[::-1]),
              patch.object(regions.symbolic, "refute_path", query("path", local)),
              patch.object(regions.symbolic, "refute", query("whole", whole))):
            row, path, out = run(self.root, "f", pair)
        self.assertEqual(queries[:3], ["path", "path", "whole"])
        rounds = row["alignmentRounds"]
        self.assertEqual(rounds[0]["status"], "REGIONS_REFUTED")
        self.assertEqual(row["status"], "REGIONS_PROVED")
        self.assertNotEqual(loads((path / "alignment.json").read_bytes())["id"], rounds[0]["alignment"])
        answer, = region_replay.strict(out)["manifests"]
        self.assertEqual((answer["status"], answer["claim"]["status"]), ("ACCEPTED", "REGIONS_PROVED"))

    def veto(self, times):
        """A composer that refuses the first `times` plans and names one context pair to move."""
        real, seen = region_compose.compose, []

        def compose(graphs, coverage, instances):
            seen.append(digest(coverage))
            if len(seen) > times:
                return real(graphs, coverage, instances)
            limit = len(graphs["old"]["instrs"])
            pairs = [(a, b) for block in coverage["contextBlocks"]
                     for a, b in zip(expand(block["oldNodes"], limit), expand(block["newNodes"], len(graphs["new"]["instrs"])))]
            # The consumer of the changed fragment: the last paired instruction that defines a value.
            movable = [(a, b) for a, b in pairs if graphs["old"]["instrs"][a]["defs"]
                       and graphs["old"]["instrs"][a]["opKey"] not in ("const", "copy")]
            failure = region_compose.Failure("try-other-cut", "forced veto of this plan")
            failure.release = movable[-1:]
            raise failure
        return compose, seen

    @fx.real_library_check
    def test_after_a_refused_plan_the_next_plan_gives_the_theorem(self):
        pair = tuple(ended(t, "%s") for t in PLAIN)
        base, base_path, _ = run(self.root, "f", pair)
        self.assertEqual((base["status"], base["basis"]), ("PROVED", "function-theorem"))
        self.assertNotIn("alignmentRounds", base)
        compose, seen = self.veto(1)
        with patch.object(region_compose, "compose", compose):
            row, path, out = run(self.root, "f", pair)
        self.assertEqual(len(seen), 2)
        self.assertEqual((row["status"], row["basis"], row["function"]["axioms"]),
                         ("PROVED", "function-theorem", ["Classical.choice", "Quot.sound", "propext"]))
        first, second = row["alignmentRounds"]
        self.assertEqual((first["status"], first["reason"]),
                         ("REGIONS_PROVED", "composition: try-other-cut: forced veto of this plan"))
        self.assertEqual((second["status"], second["reason"]), ("PROVED", None))
        self.assertEqual(first["contract"], second["contract"])
        # The second plan is a child of the first one. The moved pair gives one new local proof,
        # and the proof of the first region is used again.
        plan = loads((path / "alignment.json").read_bytes())
        self.assertEqual((plan["id"], plan["parent"], len(plan["expansions"])), (second["alignment"], first["alignment"], 1))
        self.assertEqual((second["reusedLocalProofs"], second["newLocalProofs"]), (1, 1))
        self.assertNotEqual(loads((path / "regions.json").read_bytes()), loads((base_path / "regions.json").read_bytes()))
        log = [(x["strategy"], x["failure"]) for x in attempts(path)]
        self.assertIn(("expand", "try-other-cut"), log)
        self.assertEqual(log[-1], ("compose", None))
        # Strict replay runs without the patch: Lean checks the theorem of the second plan again.
        answer, = region_replay.strict(out)["manifests"]
        self.assertEqual((answer["function"]["status"], answer["claim"]["basis"]), ("PROVED", "function-theorem"))

    @fx.real_library_check
    def test_the_round_budget_ends_the_search_and_keeps_the_local_evidence(self):
        pair = tuple(ended(t, "%s") for t in PLAIN)
        compose, seen = self.veto(99)
        with patch.object(region_compose, "compose", compose):
            row, path, out = run(self.root, "f", pair)
        # maxExpansions is 2 and maxAlignments is 4: the first plan and at most three more.
        self.assertLessEqual(len(seen), 4)
        self.assertEqual(len(row["alignmentRounds"]), len(seen))
        self.assertEqual((row["status"], row["basis"]), ("REGIONS_PROVED", "regions"))
        self.assertEqual(loads((path / "alignment.json").read_bytes())["id"], row["alignmentRounds"][0]["alignment"])
        self.assertEqual({x["status"] for x in loads((path / "instances.json").read_bytes())["instances"]}, {"PROVED"})
        self.assertEqual(region_replay.strict(out)["manifests"][0]["status"], "ACCEPTED")


if __name__ == "__main__":
    unittest.main()
