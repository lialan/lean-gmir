"""Values that the source leaves free, known overlaps, and the remaining lengths and spaces of copies (Phase 2.8 D).

The production classes run the pairs of free_cases.py through `gmir diff` and strict replay, and compare each verdict with a
model of the MIR text that uses nothing of the pipeline. In `Kernel` one rule of the search is wrong, and Lean refuses each
proposal. `Statement` compares the instructions of a copy with `CopyTest.program`, the program of the theorem.
"""
import json
import re
import unittest
from unittest.mock import patch

# This import gives the path of the product modules.
import byte_model
from byte_model import ModelPairs, WrongSearch, select
import bulk_cases
import free_cases
import memory_cases
import native_report
import region_bulk_search
import region_fixtures as fx
import region_free_search
import region_memory
import region_program
import region_unread
import test_loads
import test_memory
import test_stores
from flag_cases import PROVED, REFUTED

CASES = free_cases.build()


def rules(doc):
    """The rules of a composition, also those of the cases of a copy."""
    def walk(chain):
        yield from (s["rule"] for s in chain["steps"])
        for part in chain.get("cases", {}).values():
            if "chain" in part:
                yield from walk(part["chain"])
    return {r for b in doc["blocks"] for r in walk(b)}


@fx.real_library_check
class Values(test_loads.LoadPairs, unittest.TestCase):
    """28B07, 28B08 and 28C04: high bits without a rule, constant memory, and poison values of the source."""
    IDS = tuple(free_cases.VALUES)

    @classmethod
    def setUpClass(cls):
        with patch.object(test_loads, "select", lambda *ids: select(free_cases, ids)):
            super().setUpClass()

    def test_the_verdicts_agree_with_langref(self):
        cases = {n: x for n, x in self.cases.items() if n not in self.CONSTANT}
        with patch.object(type(self), "cases", cases):
            super().test_the_verdicts_agree_with_langref()

    # Correct only because of a rule of the contract, which the model of the parent does not have.
    CONSTANT = ("constant_forward", "constant_moved")

    def test_constant_memory_needs_the_rule_of_the_contract(self):
        """`MemoryContract.Entry.constant`: a byte that space 4 can read is not writable through the spaces 0 and 1."""
        class Contract(test_memory.State):
            def access(self, space, at, size, align, need):
                keys = super().access(space, at, size, align, need)
                return None if keys and space == 4 and any(self.rights[k] > 1 for k in keys) else keys

        for name in self.CONSTANT:
            source, target, expected = CASES[name]
            self.assertEqual(expected, PROVED)
            inputs, cells, rights = test_memory.word_state()
            old, new = (test_loads.run(x, test_memory.State(inputs, cells, rights), ()) for x in (source, target))
            self.assertEqual((old[0], new[0]), (7, 0x04030201))
            self.assertEqual(test_loads.run(source, Contract(inputs, cells, rights), ()), "undefined")
            inputs["$vgpr8_vgpr9"] = 0x2000
            cells[0, 0x2000] = 42
            cells.update({(0, 0x2001): 0, (0, 0x2002): 0, (0, 0x2003): 0})
            rights = dict.fromkeys(cells, 1) | rights
            old, new = (test_loads.run(x, Contract(inputs, cells, rights), ()) for x in (source, target))
            self.assertEqual(old[0], 42)
            self.assertEqual(old, new)

    def test_the_report_names_the_rule_of_constant_memory(self):
        """Only a pair that can read space 4 and write space 0 or 1 has the condition."""
        rule = "memory-constants:space-4-is-not-written-through-space-0-or-1"
        for name in self.known(*self.CONSTANT, "constant_other", "choice_masked"):
            row = self.rows[name]
            self.assertIn(row["status"], (PROVED, REFUTED), name)
            self.assertEqual(rule in row["assumptions"], name in self.CONSTANT, name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_contract_without_the_condition_is_rejected(self):
        self.rejected("constant_forward", "contract.json", lambda d: d["memory"].pop("constantRead"), "contract")

    def document(self, name, file):
        return json.loads((self.evidence(name) / file).read_bytes())

    @native_report.retired(native_report.DOCUMENTS)
    def test_each_rule_is_in_a_proof(self):
        for name, rule in dict(choice_one="fill", choice_zero="fill", poison_lshr="dead", poison_join="dead", poison_bytes="fadeBytes").items():
            self.assertIn(rule, rules(self.document(name, "memory.json")), name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_large_choice_goes_through_another_program(self):
        for name in ("choice_masked", "choice_join", "choice_later"):
            witness = self.document(name, "refutation.json")["memory"]
            self.assertEqual(len(witness["through"]["sites"]), 1, name)
        # A choice of 8 bits has its enumeration, and an unread choice goes away.
        self.assertNotIn("through", self.document("constant_other", "refutation.json")["memory"])

    def test_no_verdict_depends_on_a_poison_or_fresh_byte(self):
        for name in ("part_of_wide", "fresh_wide"):
            self.unsupported(name, self.rows[name])

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_changed_proof_is_rejected(self):
        def steps(d, rule):
            found = [s for b in d["blocks"] for s in b["steps"] if s["rule"] == rule]
            self.assertTrue(found, rule)
            return found

        def other(d):
            for s in steps(d, "fill"):
                s["value"] = 1 - s["value"]

        def shallow(d):
            for s in steps(d, "dead"):
                s["value"] = 0

        def wider(d):
            for s in steps(d, "fadeBytes"):
                s["span"]["size"] += 1
        for name, change in (("choice_one", other), ("poison_lshr", shallow), ("poison_bytes", wider)):
            self.rejected(name, "memory.json", change, "Lean rejected")

    def test_a_sure_choice_is_found_in_each_block(self):
        """`region_unread.certain`. A refutation enumerates a choice if each path to a return goes through its block."""
        def branch(a, b):
            return "brcond", 90, a, [], b, []
        ret, pick = ("ret", "end", [(32, 8)]), ("pick", 32, 8)
        load, store = (("access", dict(kind=k, place=("space", 1), addr=0, w=8, reg=7)) for k in ("load", "store"))
        extend = ("anyext", 8, 32, 8, 7)
        for name, blocks, found in (
                ("the entry", [([pick], ret)], [[0, 0]]),
                ("the next block", [([], ("br", 1, [])), ([pick], ret)], [[1, 0]]),
                ("one arm", [([], branch(1, 2)), ([pick], ("br", 2, [])), ([], ret)], []),
                ("one of two returns", [([], branch(1, 2)), ([pick], ret), ([], ret)], []),
                ("the join", [([], branch(1, 2)), ([], ("br", 2, [])), ([pick], ret)], [[2, 0]]),
                ("a loop", [([], ("br", 1, [])), ([pick], branch(1, 2)), ([], ret)], [[1, 0]]),
                ("a loaded byte", [([load], ("br", 1, [])), ([extend], ret)], [[1, 0]]),
                ("a load after a store", [([store], ("br", 1, [])), ([load, extend], ret)], []),
                ("a load before a store", [([load, store], ("br", 1, [])), ([extend], ret)], [[1, 0]]),
                ("a store later in the loop", [([], ("br", 1, [])), ([load, extend, store], branch(1, 2)), ([], ret)], []),
                ("another value", [([], ("br", 1, [])), ([extend], ret)], [])):
            with self.subTest(name):
                self.assertEqual(region_unread.certain(blocks, 14), found)
                self.assertEqual(region_unread.certain(blocks, 32), [])

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_changed_counterexample_is_rejected(self):
        """The program between the two sides is a part of the evidence."""
        def gone(d):
            del d["memory"]["through"]

        def place(d):
            d["memory"]["through"]["sites"][0][1] -= 1

        def nothing(d):
            d["memory"]["through"]["sites"] = []

        def proof(d):
            for b in d["memory"]["through"]["proof"]["blocks"]:
                b["steps"] = [s for s in b["steps"] if s["rule"] != "known"]

        def pair(d):
            d["memory"]["through"]["proof"]["graphs"]["new"] = d["graphs"]["new"]

        def positive(d):
            # The byte of a positive number: both extensions give one value, so this state is no counterexample.
            cell, = d["memory"]["cells"]
            self.assertGreaterEqual(cell[2], 128)
            cell[2] -= 128
        # Without the program, Lean must enumerate 2 ^ 24 results. The renderer refuses this before Lean starts.
        for change, reason in ((gone, "a refutation cannot enumerate a choice with more than 14 free bits"),
                               (place, "memory witness sites"), (nothing, "memory witness sites"),
                               (proof, "memory steps do not cover the block"), (pair, "memory witness proof"),
                               (positive, "Lean did not confirm the counterexample")):
            self.rejected("choice_masked", "refutation.json", change, reason)
        # The choice is in a later block of the source.
        self.assertGreater(self.document("choice_later", "refutation.json")["memory"]["through"]["sites"][0][0], 0)
        self.rejected("choice_later", "refutation.json", gone, "a refutation cannot enumerate a choice with more than 14 free bits")


@fx.real_library_check
class Copies(ModelPairs, unittest.TestCase):
    """28D01, 28D02 and 28D04: the lengths 1 and 16, the other spaces, known overlaps and a source from a join."""
    TABLE, IDS = free_cases, tuple(free_cases.COPIES)
    # The source is undefined for each entry state, so the comparison of two results has no case here.
    NEVER = ("overlap_known", "overlap_down", "overlap_back")

    def test_the_verdicts_agree_with_langref(self):
        self.assertLessEqual(set(self.NEVER), self.cases.keys())
        cases, rows = ({n: x for n, x in table.items() if n not in self.NEVER} for table in (self.cases, self.rows))
        with patch.multiple(type(self), cases=cases, rows=rows):
            super().test_the_verdicts_agree_with_langref()

    def test_a_known_overlap_is_undefined_in_the_model(self):
        for name in self.NEVER:
            source, _, expected = CASES[name]
            self.assertEqual(expected, PROVED)
            # Each byte permits each access, so only the overlap can be the reason.
            self.assertEqual(byte_model.run(source, test_stores.State(*test_memory.disjoint_state())), "undefined", name)
        # The model does not call each copy undefined: the same copy with another distance has results.
        source = self.cases["overlap_none"][0]
        inputs = {place: 0x1000 if ty[0] == "p" else 0 for ty, place in memory_cases.INPUTS.values()}
        cells = {(s, a): 7 for s in (0, 3, 5) for a in range(0x0ff0, 0x1050)}
        self.assertNotEqual(byte_model.run(source, test_stores.State(inputs, cells, dict.fromkeys(cells, 2))), "undefined")

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_known_overlap_ends_the_block(self):
        for name in ("overlap_known", "overlap_down", "overlap_back", "overlap_path"):
            doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
            self.assertEqual(sum("overlap" in b for b in doc["blocks"]), 1, name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_changed_overlap_is_rejected(self):
        def ends(d):
            return [b for b in d["blocks"] if "overlap" in b]

        def shorter(d):
            for b in ends(d):
                b["overlap"]["n"] = 4

        def gone(d):
            for b in ends(d):
                del b["overlap"]

        def added(d):
            for b in d["blocks"]:
                b["overlap"] = ends(d)[0]["overlap"]
        self.rejected("overlap_known", "memory.json", shorter, "Lean rejected")
        self.rejected("overlap_known", "memory.json", gone, "memory steps do not cover the block")
        self.rejected("overlap_path", "memory.json", added, "memory step division")

    def test_a_poison_lane_before_the_join_has_no_verdict(self):
        self.reasons(dict(join_copy_unsure="partly-undefined-copy", join_copy_unsure_other="partly-undefined-copy"))


@fx.real_library_check
class Kernel(WrongSearch, unittest.TestCase):
    """The new rules of the search are not trusted."""

    def pairs(self, *names):
        return [CASES[n] for n in names]

    def test_a_defined_value_is_not_poison(self):
        self.refused(self.pairs("poison_shl_not", "poison_lshr_not", "poison_join_not"), region_free_search, dead=lambda *_: True)

    def test_one_choice_gives_all_high_bits(self):
        def wrong(mem, site):
            _, v, w, d, a = site
            yield "0", [(w, d, ((v, a), (*range(v), "1", *"0" * (w - v - 1))))]
        # The wrong row claims that a choice of 0 sets one high bit.
        self.refused(self.pairs("choice_mixed"), region_free_search, fills=wrong)

    def test_ranges_with_an_unknown_distance_do_not_overlap(self):
        def wrong(mem, old, inst):
            division = region_bulk_search.tested(inst) if type(inst[0]) is int else None
            return division and region_bulk_search.copy_test(mem, old, division[2])
        table = bulk_cases.build()
        self.refused([table["copy_first_byte"], table["copy_deleted"]], region_free_search, overlaps=wrong)


class Statement(unittest.TestCase):
    """GMIR/MemoryBulkSpec.lean states what a copy means for `CopyTest.program`. The importer must write these instructions."""

    def program(self, side, change=0, *, refute=False):
        copy = CASES["copy_sixteen_short"][0] if side == "old" else CASES["split_copy"][0]
        inline = [re.sub(r"G_MEMCPY (.*), 0 ::", r"G_MEMCPY_INLINE \1 ::", x) for x in copy]
        self.assertNotEqual(inline, copy)
        graphs, made = test_memory.documents("f", inline, inline + [])
        sides, _ = region_memory.programs(graphs, made, refute=refute)
        insts = sides[side].blocks[0][0]
        end = next(k for k, i in enumerate(insts) if i[0] == 1 and i[2][:2] == ("op", "G_UDIV")) + 1
        part = insts[end - 9:end]
        t, c, u, m, a, e, k, o, z = (i[1] for i in part)
        w, _, (_, _, _, ((_, d, _), (_, s, _))) = part[0]
        n = (16 if side == "old" else 8) + change
        listed = ", ".join(f".pure (.det {region_program.lean_inst(i)})" for i in part)
        strict = side == ("old" if refute else "new")
        return (f"example : CopyTest.program ⟨{w}, {n}, {d}, {s}, {t}, {u}, {a}, {e}, {k}, {c}, {m}⟩ {str(strict).lower()} {o} {z} =\n"
                f"  [{listed}] := by rfl\n")

    def test_the_importer_writes_the_program_of_the_theorem(self):
        """Only the old side of a proof and the new side of a refutation permit equal inline ranges."""
        programs = [self.program(side, refute=refute) for refute in (False, True) for side in ("old", "new")]
        text = "\n".join([*region_memory.HEAD, *programs, """
example {w n : Nat} (strict : Bool) (p : BitVec w) (pos : 0 < n) :
    CopyTest.permits strict n p p ↔ strict = false := by
  simp [CopyTest.permits, Nat.not_le_of_gt pos]

example {w n : Nat} (strict : Bool) (p q : BitVec w) (ne : p ≠ q) (pos : 0 < n)
    (hp : p.toNat + n ≤ 2 ^ w) (hq : q.toNat + n ≤ 2 ^ w) :
    CopyTest.permits strict n p q ↔ p.toNat + n ≤ q.toNat ∨ q.toNat + n ≤ p.toNat := by
  rw [CopyTest.permits_iff strict p q pos hp hq]
  simp [ne]
"""])
        run, _ = region_program.run_lean(text, fx.COMMAND_LIMIT)
        self.assertEqual(run.returncode, 0, run.stdout[:2000])

    def test_another_length_is_another_program(self):
        for side in ("old", "new"):
            run, _ = region_program.run_lean("\n".join([*region_memory.HEAD, self.program(side, 1)]), fx.COMMAND_LIMIT)
            self.assertNotEqual(run.returncode, 0, side)


class Table(unittest.TestCase):
    def test_join_sign_extends_the_byte_on_the_load_edge(self):
        source, target, expected = CASES["choice_join"]
        self.assertEqual(expected, REFUTED)
        inputs, cells, rights = test_memory.word_state()
        cells[0, 4096], cells[0, 4097] = 0x80, 0
        inputs["$vgpr6"] = 1
        # The sign of 0x0080 differs at widths 8 and 16. The free high bits are discarded.
        self.assertEqual(test_loads.outcome(source, inputs, cells, rights, (1,)), (0xffffff80, cells))
        self.assertEqual(test_loads.outcome(target, inputs, cells, rights), (128, cells))
        inputs["$vgpr6"] = 0
        inputs["$vgpr4"] = 7
        self.assertEqual(test_loads.outcome(source, inputs, cells, rights), (7, cells))
        self.assertEqual(test_loads.outcome(target, inputs, cells, rights), (7, cells))

    def test_mask_preserves_only_the_loaded_byte(self):
        source, target, expected = CASES["choice_masked"]
        self.assertEqual(expected, REFUTED)
        inputs, cells, rights = test_memory.word_state()
        cells[0, 4096] = 0x80
        self.assertEqual(test_loads.outcome(source, inputs, cells, rights, (1,)), (128, cells))
        self.assertEqual(test_loads.outcome(target, inputs, cells, rights), (0xffffff80, cells))

    def test_poison_gone_permits_the_old_bytes(self):
        source, target, expected = CASES["poison_gone"]
        self.assertEqual(expected, PROVED)
        inputs, cells, rights = test_memory.word_state()
        old, new = (test_loads.run(lines, test_memory.State(inputs, cells, rights), ()) for lines in (source, target))
        self.assertEqual(old, (7, dict.fromkeys(cells)))
        self.assertEqual(new, (7, cells))
        self.assertTrue(test_loads.allowed(old, new))

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(free_cases, free_cases.ID)), set(CASES))
        for i in free_cases.ID:
            self.assertLessEqual({PROVED, REFUTED}, {x[2] for x in select(free_cases, (i,)).values()}, i)

    def test_each_operation_has_each_frozen_length(self):
        """The rows bulk-copy, bulk-move and bulk-set of docs/phase26/coverage.json name the lengths 0, 1, 4, 8 and 16."""
        found = {}
        for old, new, want in (*CASES.values(), *bulk_cases.build().values()):
            if want in (PROVED, REFUTED):
                lengths = {m[1]: int(m[2]) for x in old for m in [re.search(r"(%\d+):_\(i(?:32|64)\) = G_CONSTANT i(?:32|64) (\d+)$", x)] if m}
                for m in (re.search(r"(G_MEM(?:CPY|MOVE|SET)) .*?(%\d+)\(i\d+\), 0 ::", x) for x in old):
                    if m and m[2] in lengths:
                        found.setdefault(m[1], {}).setdefault(lengths[m[2]], set()).add(want)
        for op in ("G_MEMCPY", "G_MEMMOVE", "G_MEMSET"):
            self.assertLessEqual({0, 1, 4, 8, 16}, found[op].keys(), op)
            for n in (1, 4, 8, 16):
                self.assertEqual(found[op][n], {PROVED, REFUTED}, (op, n))


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = free_cases


if __name__ == "__main__":
    unittest.main()
