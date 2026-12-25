"""The named assumptions about the addresses of objects (28A01, 28A04), in the contract, the report and strict replay.

An equal stack table does not give equal frames: the slots for callee-saved registers come before the other objects and
are not in the table. `Pressure` shows this with llc. So a claim about a frame address compares both functions
at one address for each index, and it says so. A refutation with one global says that a linker can select its place.
"""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import object_cases
import region_fixtures as fx
import region_graph
from region_core import contract as contracts
from region_core.canon import loads
from slots import each
import test_memory_contract     # The class alone would make unittest run its tests here too.
from test_region_replay import edit, rebuild
from test_region_report import replay
from test_regions import gmir

FRAME, SYMBOL, LINKER = "frame-index-has-one-address", "symbol-has-one-address", "symbol-can-have-each-aligned-address"
# Name in object_cases.py to (verdict, assumptions of the claim, assumptions in the contract).
CLAIMS = dict(frame_chain=("PROVED", [FRAME], [FRAME]), frame_offsets=("REFUTED", [FRAME], [FRAME]),
              frame_objects=("REFUTED", [FRAME], [FRAME]), global_chain=("PROVED", [SYMBOL], [SYMBOL, LINKER]),
              global_offsets=("REFUTED", [SYMBOL, LINKER], [SYMBOL, LINKER]),
              # The mask changes nothing if the linker gives 16 bytes of alignment. So this claim needs the last assumption.
              global_mask_weak=("REFUTED", [SYMBOL, LINKER], [SYMBOL, LINKER]),
              assert_add_p1=("REFUTED", [], None), assert_drop_p5=("PROVED", [], None))


def diff(root, name, sides):
    paths = [root / f"{name}.{k}.mir" for k in ("before", "after")]
    for path, text in zip(paths, sides, strict=True):
        path.write_text(text)
    run = gmir("diff", *paths, "--forward", "--output", root / name)
    if run.returncode:
        raise AssertionError(run.stdout + run.stderr)
    index = json.loads((root / name / "run.json").read_text())
    return (json.loads((root / name / "report.json").read_text())["functions"],
            {x["function"]: root / name / x["path"] for x in index["manifests"]})


@fx.real_library_check
class Names(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cases = object_cases.build()

        def run(name):
            return diff(cls.root, name, [object_cases.module({name: x}) for x in cases[name][:2]])
        cls.found = dict(zip(CLAIMS, each(run, CLAIMS)))

    def test_the_report_and_strict_replay_show_the_names(self):
        for name, (code, answer, error) in zip(CLAIMS, each(lambda n: replay(self.root / n), CLAIMS)):
            verdict, claim, stated = CLAIMS[name]
            with self.subTest(name):
                self.assertEqual(code, 0, error)
                rows, where = self.found[name]
                if any(x["origin"] == "physicalLiveIn" for x in rows[name]["entry"]["inputs"]):
                    claim = [*claim, "entry:gmir-entry-v2"]
                self.assertEqual((rows[name]["status"], rows[name]["assumptions"]), (verdict, claim))
                self.assertEqual(rows[name]["function"]["assumptions"], claim)
                again, = answer["manifests"]
                self.assertEqual((again["function"]["status"], again["function"]["assumptions"]), (verdict, claim))
                self.assertEqual(loads((where[name] / "contract.json").read_bytes()).get("placement"), stated)

    def test_resealed_placed_inputs(self):
        from test_entry_contract import reject_inputs
        import legal_mir
        name = "frame_offsets"
        sides = []
        for lines in object_cases.build()[name][:2]:
            lines[-1:-1] = ["%90:_(i32) = COPY $vgpr9", "$vgpr9 = COPY %90(i32)"]
            lines[-1] += ", implicit $vgpr9"
            text = object_cases.module({name: lines})
            self.assertIsNone(legal_mir.errors(fx.LLC, text))
            sides.append(text)
        rows, paths = diff(self.root, "placed-input", sides)
        self.assertEqual(rows[name]["status"], "REFUTED")
        self.assertEqual(replay(self.root / "placed-input")[0], 0)
        reject_inputs(self, paths[name])

    def test_other_names_are_rejected(self):
        """The digests of each forged directory are correct. Strict replay makes the names again from the MIR."""
        def drop(doc):
            doc.pop("placement")
        changes = dict(missing=("global_offsets", drop, "other parts: placement"),
                       missing_frame=("frame_chain", drop, "other parts: placement"),
                       fewer=("global_offsets", lambda d: d["placement"].remove(LINKER), "contract.placement"),
                       other=("frame_offsets", lambda d: d.update(placement=[SYMBOL]), "contract.placement"),
                       new=("assert_add_p1", lambda d: d.update(placement=[FRAME]), "other parts: placement"),
                       word=("frame_chain", lambda d: d.update(placement=["frames-are-equal"]), "placement"))

        def forge(case):
            name, change, _ = changes[case]
            out = self.root / ("forged-" + case)
            subprocess.run(["cp", "-r", self.root / name, out], check=True)
            where = out / "evidence" / self.found[name][1][name].name
            edit(where, "contract.json", change)
            rebuild(where)
            test_memory_contract.Replay.seal(out)
            return replay(out)
        for case, (code, _, error) in zip(changes, each(forge, changes)):
            with self.subTest(case):
                self.assertNotEqual(code, 0)
                self.assertIn("REPLAY_REJECTED", error)
                self.assertIn(changes[case][2], error)


class Rule(unittest.TestCase):
    def test_only_a_refutation_needs_the_linker(self):
        ends = dict(old=dict(kind="returns"), new=dict(kind="returns"))
        both = dict(placement=[FRAME, SYMBOL, LINKER])
        self.assertEqual(contracts.assumptions(both), [FRAME, SYMBOL])
        self.assertEqual(contracts.assumptions(both, ends), [FRAME, SYMBOL, LINKER])
        self.assertEqual(contracts.assumptions({}, dict(ends, old=dict(kind="diverges"))), ["source-divergence-is-defined"])

    def test_a_memory_claim_names_its_assumptions_with_each_model(self):
        """The names follow the accesses and not the gap, so a later stage that gives an access a meaning keeps them."""
        part = dict(interference="no-other-agent", bytes="defined-or-poison")
        want = ["memory-interference:no-other-agent", "memory-bytes:defined-or-poison"]
        for accesses, names in (("none", []), ("unmodeled", want), ("a-later-model", want)):
            self.assertEqual(contracts.assumptions(dict(memory=dict(part, accesses=accesses))), names)


def pressure(count, early):
    """LLVM IR: the address of %a and `count` sums. With `early`, all sums are live at the same time."""
    sums = [f"%v{k} = add i32 %x, {k + 1}" for k in range(count)]
    mixed = ["%t0 = xor i32 %a32, %v0", *(f"%t{k} = xor i32 %t{k - 1}, %v{k}" for k in range(1, count))]
    body = sums + mixed if early else [x for pair in zip(sums, mixed) for x in pair]
    return "\n".join(["define i32 @f(i32 %x) #0 {", "  %a = alloca i32, align 4, addrspace(5)",
                      "  %a32 = ptrtoint ptr addrspace(5) %a to i32", *("  " + x for x in body), f"  ret i32 %t{count - 1}", "}",
                      'attributes #0 = { noinline optnone "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }', ""])


@unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
@fx.real_library_check
class Pressure(unittest.TestCase):
    """Two functions with one stack table and another register pressure."""

    @staticmethod
    def compile(count, early, stop):
        run = subprocess.run([fx.LLC, "-O0", "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-global-isel", "-stop-after=" + stop,
                              "-o", "-", "-"], input=pressure(count, early), capture_output=True, text=True)
        if run.returncode:
            raise AssertionError(run.stderr)
        return run.stdout

    def test_one_table_has_two_frames(self):
        captures = [self.compile(80, early, "ir-translator") for early in (True, False)]
        frames = [region_graph.pointers(a, "f", b).pair[0] for a, b in (captures, captures[::-1])]
        self.assertIsNotNone(frames[0])
        self.assertEqual(*frames)
        offsets = []
        for early in (True, False):
            table = re.search(r"^stack:.*?^\w", self.compile(80, early, "prolog-epilog"), re.M | re.S)[0]
            offsets.append(int(re.search(r"id: 0, name: a, type: default, offset: (-?\d+)", table)[1]))
        self.assertEqual(offsets, [4, 0])

    def test_no_claim_hides_the_assumption(self):
        """The large pair has two frames and the small pair has one, and nothing in the captures separates the two.

        The sides differ only in the order of independent instructions. The composition keeps the program order, so the result
        is UNKNOWN today. A later search can prove the pairs, and then the claim must show the assumption.
        """
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def run(job):
                count, first = job
                name = f"p{count}-{first}"
                rows, where = diff(root, name, [self.compile(count, early, "ir-translator") for early in (first, not first)])
                return rows["f"], loads((where["f"] / "contract.json").read_bytes()), replay(root / name)
            jobs = [(count, first) for count in (3, 80) for first in (True, False)]
            for (count, first), (row, made, (code, answer, error)) in zip(jobs, each(run, jobs)):
                with self.subTest(count=count, first=first):
                    self.assertEqual(code, 0, error)
                    self.assertEqual((made["placement"], row["assumptions"]), ([FRAME], [FRAME, "entry:gmir-entry-v2"]))
                    self.assertIn(row["status"], ("UNKNOWN", "PROVED"))
                    claim, = answer["manifests"]
                    self.assertEqual(bool(claim.get("function")), row["status"] == "PROVED")
                    if row["status"] == "PROVED":
                        self.assertEqual(claim["function"]["assumptions"], [FRAME, "entry:gmir-entry-v2"])


if __name__ == "__main__":
    unittest.main()
