"""RD04 without hints: the alignment search goes from 1:1 to 2:1 by itself, and Lean decides.

The caller gives two abstract programs and nothing else: no cut, no phase,
no hit count and no invariant. Tests marked `lean` run `lake env lean`.
"""
import unittest
from unittest.mock import patch

import test_relfind as base
from test_relfind import PH_NEW, PH_OLD, ROOT, lean
from region_core.discovery import autoalign, relfind as rf


def masked(text):
    """The loop of the plan: the accumulator takes `k & 15`."""
    return text.replace("a = add a, k", "m = and k, 15\n  a = add a, m")


def rows(result):
    return [(x["proposal"], x["status"], x["failure"]) for x in result["rounds"]]


def only(*names):
    """A proposer that keeps the automatic proposals with these names, in their order."""
    return lambda old, new: (p for p in autoalign.proposals(old, new) if p[0] in names)


class Proposals(unittest.TestCase):
    def test_control_flow_and_symbolic_strides(self):
        names = [name for name, _ in autoalign.proposals(PH_OLD, PH_NEW)]
        self.assertEqual(names, ["sync", "stop-2", "phased-B"])
        # The masked body has the same control flow, so the proposals are the same.
        self.assertEqual(list(autoalign.proposals(masked(PH_OLD), masked(PH_NEW))),
                         list(autoalign.proposals(PH_OLD, PH_NEW)))
        # Equal loops need no second proposal. The unrolled side may be the old one.
        self.assertEqual([n for n, _ in autoalign.proposals(PH_OLD, PH_OLD)], ["sync"])
        mirror = dict(autoalign.proposals(PH_NEW, PH_OLD))
        self.assertEqual(mirror["stop-2"]["arcs"][2], ("H", "H", True, True, dict(newHit=2)))
        self.assertEqual(mirror["phased-B"]["cuts"][3], ("tail", "B", "H"))
        for _, alignment in autoalign.proposals(PH_OLD, PH_NEW):
            # No proposal lets both sides wait.
            self.assertTrue(all(a[2] or a[3] for a in alignment["arcs"]))

    def test_steps_come_from_updates(self):
        triple = PH_NEW.replace("br k == 0, H, T", "jmp T").replace("T:\n", "T:\n  k = sub k, 1\n")
        self.assertEqual([n for n, _ in autoalign.proposals(PH_OLD, triple)], ["sync", "stop-3"])

    def test_different_entry_distance(self):
        shifted = PH_NEW.replace("k = copy n", "k = add n, 1")
        self.assertEqual([n for n, _ in autoalign.proposals(PH_OLD, shifted)], ["sync"])

    def test_shape(self):
        self.assertEqual(autoalign.shape(rf.Prog(PH_NEW, "new")),
                         dict(entry="P", rets=["X"], loops=dict(H=["H", "B", "T"])))


class Search(unittest.TestCase):
    def test_one_to_one_fails_and_two_to_one_is_found(self):
        for name, wrap in (("plain", str), ("masked", masked)):
            with self.subTest(name):
                result = autoalign.solve(wrap(PH_OLD), wrap(PH_NEW), total=True)
                self.assertEqual(result["status"], "DISCOVERED")
                self.assertEqual(rows(result), [("sync", "UNRESOLVED", "need-stronger-fact"),
                                                ("stop-2", "DISCOVERED", None)])
                # The fixed contract is the same in each round, and the alignment is the only change.
                self.assertEqual({x["contract"] for x in result["rounds"]}, {result["contract"]})
                self.assertNotEqual(*(x["alignment"] for x in result["rounds"]))
                self.assertEqual(result["solution"]["rank"], dict(header="H", reg="k"))
                self.assertFalse(result["solution"]["hinted"])

    def test_the_contract_digest_follows_the_programs_and_the_conclusion(self):
        old, new = (rf.Prog(t, s) for t, s in ((PH_OLD, "old"), (PH_NEW, "new")))
        seen = {autoalign.contract_digest(old, new, total) for total in (False, True)}
        seen.add(autoalign.contract_digest(old, rf.Prog(masked(PH_NEW), "new"), True))
        self.assertEqual(len(seen), 3)

    def test_phased_cuts_are_found_when_the_stop_rule_is_absent(self):
        result = autoalign.solve(PH_OLD, PH_NEW, total=True, proposer=only("sync", "phased-B"))
        self.assertEqual(rows(result), [("sync", "UNRESOLVED", "need-stronger-fact"), ("phased-B", "DISCOVERED", None)])
        self.assertEqual(base.rels(result["solution"], "half")[:2], ["o.k = (n.k - 1)", "o.a = (n.k + n.a)"])

    def test_a_lost_guard_never_succeeds(self):
        # The second body copy runs without its test. For n = 1 the new side passes zero and does not stop.
        bad = PH_NEW.replace("br k == 0, H, T", "jmp T")
        self.assertNotEqual(bad, PH_NEW)
        # The sole backedge changes k by two. An odd k can never meet the exit equality.
        self.assertEqual(rf.trip(rf.Prog(bad, "bad"), "H", "n"), ({("v", 0): 1}, [2]))
        result = autoalign.solve(PH_OLD, bad, total=True)
        # A run that reaches the step limit is not a counterexample, so the result is open, not refuted.
        self.assertEqual(result["status"], "UNRESOLVED")
        self.assertEqual({x["status"] for x in result["rounds"]}, {"UNRESOLVED"})
        first = rf.discover(PH_OLD, bad, dict(autoalign.proposals(PH_OLD, bad))["sync"], total=True)
        self.assertIn(dict(cut="H", failure="need-stronger-fact", need="coverage"), first["unresolved"])
        self.assertIsNone(first["counterexample"])

    @lean
    def test_lean_refuses_the_relation_of_a_lost_guard(self):
        # Without the check of unpaired inputs the search offers a relation that holds only for n = 0.
        bad = PH_NEW.replace("br k == 0, H, T", "jmp T")
        sol = rf.discover(PH_OLD, bad, dict(autoalign.proposals(PH_OLD, bad))["sync"], total=True)
        self.assertEqual(sol["status"], "UNRESOLVED")
        sol["status"] = "DISCOVERED"
        ok, _, out, _ = rf.lean_check(sol, ROOT)
        self.assertFalse(ok, out[-300:])

    def test_a_missed_event_is_refuted(self):
        def events(text, blocks):
            for b in blocks:
                text = text.replace(f"{b}:\n  a = add a, k\n", f"{b}:\n  a = add a, k\n  e = add e, 1\n")
            return text.replace("ret a", "ret a, e").replace("a = const 0", "a = const 0\n  e = const 0")
        old = events(PH_OLD, "T")
        result = autoalign.solve(old, events(PH_NEW, "B"))
        self.assertEqual(result["status"], "REFUTED")
        self.assertEqual(autoalign.solve(old, events(PH_NEW, "BT"))["status"], "DISCOVERED")

    def test_bad_proposals_do_not_succeed_and_the_search_recovers(self):
        phased = dict(autoalign.proposals(PH_OLD, PH_NEW))["phased-B"]
        notail = dict(cuts=[c for c in phased["cuts"] if c[0] != "tail"], arcs=[a for a in phased["arcs"] if "tail" not in a])
        stay = dict(phased, arcs=[*phased["arcs"], ("H", "H", False, False)])
        missing = dict(phased, cuts=[*phased["cuts"][:3], ("tail", "H", "nowhere"), phased["cuts"][4]])

        def bad_first(old, new):
            yield from (("no-tail", notail), ("both-stay", stay), ("no-block", missing))
            yield from autoalign.proposals(old, new)
        result = autoalign.solve(PH_OLD, PH_NEW, total=True, proposer=bad_first)
        self.assertEqual(rows(result)[:3], [("no-tail", "UNRESOLVED", "need-stronger-fact"),
                                            ("both-stay", "UNKNOWN", "try-other-cut"),
                                            ("no-block", "UNKNOWN", "try-other-cut")])
        self.assertEqual((result["status"], rows(result)[-1]), ("DISCOVERED", ("stop-2", "DISCOVERED", None)))
        # Alone, a proposal without the tail has no pair for the run of n = 1.
        alone = autoalign.solve(PH_OLD, PH_NEW, total=True, proposer=lambda o, n: [("no-tail", notail)])
        self.assertEqual(alone["status"], "UNRESOLVED")
        sol = rf.discover(PH_OLD, PH_NEW, notail, total=True)
        holes = [a["detail"] for a in sol["attempts"] if a["failure"] == "need-stronger-fact" and a.get("detail")]
        self.assertIn(dict(cut="H", need="coverage"), holes)

    def test_the_round_budget_keeps_the_local_evidence(self):
        result = autoalign.solve(PH_OLD, PH_NEW, total=True, rounds=1)
        self.assertEqual(result["status"], "UNKNOWN")
        self.assertEqual(rows(result), [("sync", "UNRESOLVED", "need-stronger-fact"), ("stop-2", "UNKNOWN", "verifier-limit")])
        self.assertIsNone(result["solution"])
        # The relations at the cut pairs that the failed round closed stay in the result.
        self.assertEqual(result["partial"]["proposal"], "sync")
        self.assertTrue(result["partial"]["relations"])

    @lean
    def test_rejected_candidate_does_not_stop_alignment(self):
        original = rf.lean_check

        def reject_first(sol, root):
            if sol["name"].endswith("stop-2"):
                return False, 0, "error: rejected", 0
            return original(sol, root)

        with patch.object(rf, "lean_check", side_effect=reject_first):
            result = autoalign.solve(PH_OLD, PH_NEW, total=True, root=ROOT)
        self.assertEqual(rows(result)[-2:], [("stop-2", "UNRESOLVED", "need-stronger-fact"),
                                            ("phased-B", "DISCOVERED", None)])
        self.assertEqual(result["status"], "CHECKED")

    @lean
    def test_lean_checks_the_found_alignment(self):
        for name, wrap in (("plain", str), ("masked", masked)):
            with self.subTest(name):
                result = autoalign.solve(wrap(PH_OLD), wrap(PH_NEW), total=True, root=ROOT)
                self.assertEqual(result["status"], "CHECKED")
                last = result["rounds"][-1]
                self.assertEqual((last["proposal"], last["lean"]["ok"], last["reusedLocalProofs"]), ("stop-2", True, []))
                text, count = rf.lean_file([("Auto", result["solution"])])
                self.assertGreaterEqual(count, 2)
                self.assertIn("FunctionTotal", text)
                self.assertNotIn("sorry", text)

    @lean
    def test_lean_refuses_a_solution_with_a_changed_relation(self):
        result = autoalign.solve(PH_OLD, PH_NEW, total=True)
        sol = result["solution"]
        # Drop the relation of the accumulator at the header. The observation no longer follows.
        sol["relations"]["H"] = sol["relations"]["H"][:1]
        ok, _, out, _ = rf.lean_check(sol, ROOT)
        self.assertFalse(ok, out[-400:])


if __name__ == "__main__":
    unittest.main()
