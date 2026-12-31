"""Fixed-length integer vectors: acceptance cases 27C01 to 27C09.

`Meaning` compares the typed operations of GMIR/Vector.lean with the stated results of tests/data/vector-results.txt. `Import` checks
forms without a claim. `Production` runs the pairs of vector_cases.py
through `gmir diff` and strict replay.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import legal_mir
import native_report
import region_fixtures as fx
import test_flags
import vector_cases
from vector_cases import lanes_of

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def entry_types(*sides):
    return {m[2]: m[1] for lines in sides for s in lines if (m := re.search(r"_\((.*)\) = COPY (\$\w+)$", s))}


def place_of(name):
    """The register and the lane of an input of a counterexample. `$vgpr0[1:2xi16]` is the lane 1 of two lanes."""
    register, _, lane = name.partition("[")
    return register, int(lane.partition(":")[0]) if lane else None


def machine_errors(functions):
    """The exit code of `llc`, the errors of MachineVerifier and the end of the text. The input is that of `Production`."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "pairs.mir"
        path.write_text(legal_mir.declared(functions))
        done = subprocess.run([fx.LLC, "-run-pass=none", "-verify-machineinstrs", str(path), "-o", os.devnull],
                              capture_output=True, text=True)
    return done.returncode, re.findall(r"^\*\*\* Bad machine code: (.*?) \*\*\*$", done.stderr, re.M), done.stderr[-600:]


def lean(body):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Vectors.lean"
        path.write_text("import GMIR\nopen GMIR\nset_option maxRecDepth 8192\n" + body)
        done = subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT, capture_output=True, text=True,
                              env={"LEAN_NUM_THREADS": "4", **os.environ})
    if done.returncode:
        raise AssertionError(done.stdout[:3000] + done.stderr[:1000])
    return done.stdout


LANES = """
def given (rows : List (Nat × List (Option Nat))) : Regs := fun w r =>
  match (rows.flatMap fun row => row.2.map fun x => (row.1, x))[r]? with
  | some (v, some x) => if v = w then .val (BitVec.ofNat w x) else .poison
  | _ => .poison
def lanes (w : Nat) (xs : List (Option Nat)) : Lanes w := xs.map fun x =>
  match x with | none => .poison | some y => .val (BitVec.ofNat w y)
def shown {w : Nat} (xs : Lanes w) : String := " ".intercalate (xs.map fun x =>
  match x with | .poison => "p" | .val y => toString y.toNat)
"""


def agree(name):
    """Compare Lean with each line `expression = lanes` of a table in tests/data. Return the number of lines."""
    lines = [x for x in (fx.ROOT / f"tests/data/{name}.txt").read_text().splitlines() if not x.startswith("#")]
    rows = [x.rpartition(" = ") for x in lines]
    found = lean(LANES + "\n".join(f"#eval IO.println ({x})" for x, _, _ in rows)).splitlines()
    wrong = [(line, got) for line, (_, _, want), got in zip(lines, rows, found, strict=True) if got != want]
    if wrong:
        raise AssertionError(wrong[:10])
    return len(rows)



def function_of(types, code, to):
    """A function for the readers. The register names only number the inputs: their sizes are not those of the types."""
    lines = [f"%o{k}:_({t}) = COPY $vgpr{40 * k}" for k, t in enumerate(types)]
    lines += [f"%k{k}:_(i32) = G_CONSTANT i32 {int(k)}" for k in re.findall(r"%k(\d+)", code)]
    return fx.number([*lines, f"%r:_({to}) = {code}", f"S_ENDPGM 0, implicit %r({to})"])


class Meaning(unittest.TestCase):
    def test_the_theorems(self):
        """The theorems use the standard axioms only, and the files have no unproved part."""
        names, text = [], ""
        for file in ("Vector", "Reorder", "ChoiceReorder", "Indexed"):
            source = (fx.ROOT / f"GMIR/{file}.lean").read_text()
            self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", source))
            space = []
            for m in re.finditer(r"^(namespace|end|theorem) ([\w.]+)", source, re.M):
                if m[1] == "namespace":
                    space.append(m[2])
                elif m[1] == "end":
                    space.pop()
                else:
                    names.append(".".join([*space, m[2]]))
        for name in ("GMIR.VectorOp.lower_sound", "GMIR.Lanes.splat_freeze_to_freeze_splat", "GMIR.Program.Refines.reorder",
                     "GMIR.ChoiceProgram.Refines.reorder"):
            self.assertIn(name, names)
        text = lean("\n".join(f"#print axioms {n}" for n in names))
        for name in names:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def test_the_typed_operations_give_the_stated_results(self):
        """`VectorOp.eval` on defined and poison lanes, and on each kind of index."""
        self.assertEqual(agree("vector-results"), 406)


class Import(unittest.TestCase):
    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_pairs_are_legal_machine_code(self):
        """MachineVerifier accepts each pair of this stage. It rejects the index of 64 bits with the reason of the importer."""
        cases = {**vector_cases.build(), **vector_cases.rejected()}
        wide = cases.pop("wide_index_lanes")
        for side in (0, 1):
            code, found, text = machine_errors({n: c[side] for n, c in cases.items()})
            self.assertEqual((code, found), (0, []), text)
        self.assertEqual(machine_errors({"wide": wide[0]})[1], ["Index type must match VectorIdxTy"])


@fx.real_library_check
class Production(test_flags.Pairs, unittest.TestCase):
    CASES = vector_cases
    # The text that MachineVerifier accepts (`machine_errors`). AMDGPU has no legal operation on several of these types.
    MODULE = staticmethod(legal_mir.declared)
    # Each shard checks the library twice, so more shards cost more than they save.
    SHARDS = 8

    # The refutation of a local statement is no claim about the function.
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

    def test_verdicts_and_strict_replay(self):
        same = {n for n, c in self.cases.items() if c[2] == vector_cases.SAME}
        for name in sorted(same):
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["function"]), (vector_cases.SAME, None))
        everything = self.cases, self.rows
        self.cases, self.rows = ({n: x for n, x in part.items() if n not in same} for part in everything)
        super().test_verdicts_and_strict_replay()

    def given(self, name, types):
        """The input of the kernel theorem. A register that it does not name is poison."""
        out = {r: None if lanes_of(t)[0] is None else [None] * lanes_of(t)[0] for r, t in types.items()}
        for place, x in self.rows[name]["function"]["inputs"].items():
            register, lane = place_of(place)
            if lane is None:
                out[register] = x
            else:
                out[register][lane] = x
        return out

    def diff(self, folder, cases):
        """The output directory and the report rows of one more run."""
        here = Path(tempfile.mkdtemp(prefix=folder + "-", dir=self.root))
        for side, which in enumerate(("before", "after")):
            (here / (which + ".mir")).write_text(self.MODULE({n: c[side] for n, c in cases.items()}))
        done = test_flags.gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out",
                               env=test_flags.environment({}))
        native_report.completed(done)
        return here / "out", native_report.functions(here / "out")

    def test_pairs_without_a_claim(self):
        """Two names of one register, and an index that the verifier rejects."""
        cases = vector_cases.rejected()
        illegal = {"wide_index_lanes": cases.pop("wide_index_lanes")}
        self.unclaimed(cases)
        run = self.refused(illegal)
        self.assertIn("Index type must match VectorIdxTy", run.stderr)

    def refused(self, cases):
        """LLVM does not accept the file, so the driver gives no report."""
        here = Path(tempfile.mkdtemp(prefix="refused-", dir=self.root))
        run = self.compare(here, *(self.MODULE({n: c[side] for n, c in cases.items()}) for side in (0, 1)))
        self.assertEqual((run.returncode, run.stdout), (2, ""), run.stderr)
        self.assertFalse((here / "out/report.json").exists())
        return run

    def unclaimed(self, cases):
        """The report rows of one more run, in which no function has a claim."""
        _, rows = self.diff("rejected", cases)
        self.assertEqual(rows.keys(), cases.keys())
        for name, row in rows.items():
            with self.subTest(name):
                self.assertNotIn(row["status"], ("PROVED", "REFUTED"))
                self.assertNotIn((row.get("function") or {}).get("status"), ("PROVED", "REFUTED"))
        return rows


if __name__ == "__main__":
    unittest.main()
