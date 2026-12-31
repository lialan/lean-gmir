"""Vectors in the complete pipeline: acceptance cases 27C17 to 27C20.

`run` interprets MIR text with blocks, vectors and unspecified values from the rules of LangRef. It uses nothing of the
pipeline. `Expectations` compares it with the expectations of vector_flow_cases.py. `Scalar` checks that a lane has the
rule of the scalar operation. `Production` runs the pairs through `gmir diff` and strict replay. `Passes` runs the AMDGPU
legalizer and the pre-legalizer combiner on tests/codegen/vectors.mir with `gmir pass` and the compiler of the driver.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import legal_mir
import native_report
import test_vector
import test_vector_ops
import vector_flow_cases
from vector_passes import (CHANGED_UPSTREAM, COMBINER, INPUT, LEGALIZER, PIN, POSTLEGALIZER, PASSES, SAME, UPSTREAM, UPSTREAM_CASES, UPSTREAM_PATH, VARIANTS,
                           differences, functions_of, lanes, variant, wrong)
from flag_cases import PROVED, REFUTED
from slots import each
from test_flags import AXIOMS
from test_region_report import environment, replay
from test_regions import gmir
from test_vector import entry_types, flat, lanes_of, machine_errors
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

# `gmir pass` accepts no other compiler.
LLC = fx.ROOT / ".build/mir/mir-llc"
TRAP = test_vector_ops.TRAP


def run(lines, inputs, coins=()):
    """Execute one function. `coins` has the unspecified values, in the order of their use."""
    blocks, here, coins = {}, "bb.0", iter(coins)
    for s in (x.strip() for x in lines):
        if re.fullmatch(r"bb\.\d+:", s):
            here = s[:-1]
        elif s and not s.startswith(("successors", "liveins")):
            blocks.setdefault(here, []).append(s)
    regs, types, came, here = dict(inputs), {}, None, "bb.0"
    for _ in range(100):
        jump, phis = None, {}
        for s in blocks[here]:
            if "G_PHI" not in s:  # All PHIs of a block read the values from before it.
                regs.update(phis)
                phis = {}
            if s.startswith(("S_ENDPGM", "SI_RETURN")):
                # The position is the name of an output: the two sides can number a virtual register differently.
                return dict(enumerate(regs[x] for x in re.findall(r"implicit ([$%]\w+)", s)))
            if s.startswith("G_BR"):
                if s.startswith("G_BRCOND"):
                    condition = regs[re.search(r"%\d+", s)[0]]
                    if condition is None:
                        return TRAP
                    if not condition:
                        continue
                jump = re.search(r"%(bb\.\d+)", s)[1]
                break
            left, _, code = s.partition(" = ")
            names = re.findall(r"%\d+|\$\w+", code)
            *flags, op = re.match(r"(?:[a-z]+ )*(?:G_[A-Z_]+|COPY)", code)[0].split()
            if left[0] == "$":
                regs[left] = regs[names[0]]
                continue
            places, to = zip(*re.findall(r"(%\d+):\w+\(([^)]*)\)", left))
            types.update(zip(places, to))
            n, w = lanes_of(to[0])
            if op == "G_PHI":
                phis[places[0]] = regs[next(v for v, b in re.findall(r"(%\d+)(?:\([^)]*\))?, %(bb\.\d+)", code) if b == came)]
                continue
            args = [regs[x] for x in names]
            if op == "COPY":
                found = args
            elif op == "G_CONSTANT":
                found = [int(code.split()[-1]) % (1 << w)]
            elif op == "G_FREEZE":
                rows = [next(coins) if x is None else x for x in flat(args[0])]
                found = [rows if n else rows[0]]
            elif op == "G_MERGE_VALUES":
                found = test_vector_ops.gather(test_vector_ops.spread(args, lanes_of(types[names[0]])[1]), w)
            elif "_VECTOR" in op:
                numbers = [int(x) for x in re.findall(r", (-?\d+)(?=,|$)", code)]
                found = [test_vector.vector_op(op, to[0], args, numbers, test_vector.split_mask(code))]
            else:
                key = op + ":" + re.search(r"intpred\((\w+)\)", code)[1] if op == "G_ICMP" else op
                found = test_vector_ops.operation(key, flags, to, args, [types[x] for x in names])
            if TRAP in found:
                return TRAP
            regs.update(zip(places, found, strict=True))
        came, here = here, jump
    raise AssertionError("the reference needs a terminating program")


def allowed(source, target, inputs):
    """A split target may choose distinct bits. A shared source has equal lanes."""
    return test_vector.allowed(run(source, inputs, (0, 0)), run(target, inputs, (0, 1)))


class Expectations(unittest.TestCase):
    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_pairs_are_legal_machine_code(self):
        for side in (0, 1):
            code, found, text = machine_errors({n: c[side] for n, c in vector_flow_cases.build().items()})
            self.assertEqual((code, found), (0, []), text)
        # The check has an effect: a COPY of 2 bits from a register of 32 bits is illegal.
        self.assertTrue(machine_errors({"f": ["bb.0:", "liveins: $vgpr0", "%0:_(i2) = COPY $vgpr0", "S_ENDPGM 0, implicit %0(i2)"]})[1])

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_forms_without_a_meaning(self):
        """27C19: MachineVerifier accepts each legal form, and it rejects each illegal one because of the form."""
        for name, (*sides, error) in vector_flow_cases.outside().items():
            for lines in sides:
                with self.subTest(name):
                    code, found, text = machine_errors({"f": lines})
                    self.assertEqual((bool(code), set(found)), (error is not None, {error} - {None}), text)

    def test_the_product_and_the_verifier_get_one_text(self):
        """Each function declares the registers that it reads, for itself and in its entry block."""
        for test in (test_vector.Production, test_vector_ops.Production, Production):
            self.assertIs(test.MODULE, legal_mir.declared)
        text = legal_mir.declared({"f": ["bb.0:", "successors: %bb.1", "%0:_(<2 x i32>) = COPY $vgpr2_vgpr3", "$vgpr0 = COPY $vgpr5", "bb.1:",
                                         "S_ENDPGM 0, implicit $vgpr0"], "g": ["S_ENDPGM 0"]})
        self.assertIn("liveins:\n  - { reg: '$vgpr2' }\n  - { reg: '$vgpr3' }\n  - { reg: '$vgpr5' }\nbody:", text)
        self.assertIn("    successors: %bb.1\n    liveins: $vgpr2, $vgpr3, $vgpr5\n", text)
        self.assertEqual(text.count("liveins:         []\n"), 1)


class Meaning(unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionVectors.lean, and its theorems use the standard axioms only."""
        source = (fx.ROOT / "tests/RegionVectors.lean").read_text()
        output = test_vector.lean(source.replace("import GMIR\n", "", 1))
        named = re.findall(r"^#print axioms (\S+)$", source, re.M)
        self.assertGreater(len(named), 20)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, set(AXIOMS), name)


class Provenance(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("LLVM_SRC"), "set LLVM_SRC to a checkout of LLVM that has the model pin")
    def test_the_upstream_input_is_the_file_of_the_pin(self):
        done = subprocess.run(["git", "-C", os.environ["LLVM_SRC"], "show", f"{PIN}:{UPSTREAM_PATH}"], capture_output=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout, UPSTREAM.read_bytes())


@real_library_check
class Production(test_vector.Production):
    CASES = vector_flow_cases
    SHARDS = 4

    def test_the_verdicts_agree_with_langref(self):
        """The input of each refutation is a counterexample in the interpreter too, for every choice of the source."""
        for name, (source, target, expected) in self.cases.items():
            if expected == REFUTED:
                with self.subTest(name):
                    self.assertFalse(allowed(source, target, self.given(name, entry_types(source, target))))

    def test_forms_outside_the_model(self):
        """27C19: the same function with a form of the model has a proof, so the form is the reason of each refusal.

        The memory model of Phase 2.8 gives the ordinary vector load a meaning. The volatile load stays outside.
        """
        cases = vector_flow_cases.outside()
        illegal = {n: cases.pop(n) for n in list(cases) if cases[n][2] is not None}
        # Floating-point lanes are modeled. Both sides keep the same G_FADD.
        controls = {n: cases.pop(n) for n in vector_flow_cases.CONTROLS}
        out, found = self.diff("supported", controls)
        self.assertEqual({n: (r["status"], r["scope"]) for n, r in found.items()}, dict.fromkeys(controls, (PROVED, "Function")))
        self.assertEqual({x["name"]: x["function"]["status"] for x in native_report.accepted(out, replay(out))}, dict.fromkeys(controls, PROVED))
        for name, row in self.unclaimed(cases).items():
            with self.subTest(name):
                self.unsupported(name, row)
        for name, pair in illegal.items():
            with self.subTest(name):
                self.assertIn(pair[2], self.refused({name: pair}).stderr)

    # These need compositions and pairs of vector_cases.py.
    test_an_order_is_checked = None
    test_equal_outputs_are_checked = None
    test_the_counterexamples = None
    test_pairs_without_a_claim = None


@unittest.skipUnless(LLC.is_file(), "build the C++ driver")
@real_library_check
class Passes(unittest.TestCase):
    """27C18: `gmir pass` runs both passes and checks their changes. Nothing in the evidence comes from this file."""
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.runs, (cls.upstream,) = each(lambda job: cls.finish(*job), (
            (cls.root / "out", "pass", INPUT, "--llc", LLC), (cls.root / "out-upstream", "pass", UPSTREAM, "--llc", LLC)))

        def changed(k):
            """The snapshots of the compiler with the changes of VARIANTS in the functions of one run."""
            sides = [cls.root / f"changed-{k}-{side}.mir" for side in ("base", "head")]
            for path, text in zip(sides, variant(k, *cls.captured(k))):
                path.write_text(text)
            cls.finish(cls.root / f"wrong-{k}", "diff", *sides, "--forward")
            return native_report.functions(cls.root / f"wrong-{k}")
        cls.wrong = {n: r for x in each(changed, (LEGALIZER, COMBINER, POSTLEGALIZER)) for n, r in x.items()}

    @classmethod
    def captured(cls, k):
        """The two snapshots of one run of the compiler."""
        folder, run = (cls.root / "out-upstream", cls.upstream) if k == POSTLEGALIZER else (cls.root / "out", cls.runs[k])
        return [(folder / run.get("directory", "") / run[side]["dump"]).read_text() for side in ("base", "head")]

    @staticmethod
    def finish(out, *args):
        """The runs of the report. Strict replay accepts the evidence."""
        native_report.completed(gmir(*args, "--output", out, env=environment({})))
        code, _, err = replay(out)
        if code:
            raise AssertionError(err)
        return native_report.batch(out) if args[0] == "pass" and args[1] == INPUT else native_report.load(out)["runs"]

    def test_the_passes_are_proved(self):
        """All lanes are observed. A function without a change has no row."""
        for k, run in enumerate(self.runs):
            for name, row in run["functions"].items():
                with self.subTest(run=k, name=name):
                    self.assertEqual((row["status"], row.get("scope")), (PROVED, "Function"), row)
        for name, (k, *_) in VARIANTS.items():
            run = self.upstream if k == POSTLEGALIZER else self.runs[k]
            self.assertEqual(run["functions"][name]["status"], PROVED, name)
        unchanged = sorted(n for n, status in UPSTREAM_CASES.items() if status == SAME)
        self.assertEqual(self.upstream["unchangedFunctions"], unchanged)
        self.assertEqual({n: row["status"] for n, row in self.upstream["functions"].items()},
                         {n: status for n, status in UPSTREAM_CASES.items() if status != SAME})

    def test_only_the_result_of_the_upstream_case_is_changed(self):
        """27C18: the old side is the capture of the untouched LLVM test. MachineVerifier accepts both sides of each variant."""
        self.assertEqual({where for _, where, *_ in CHANGED_UPSTREAM.values()}, {"head"})
        for name, (k, *_) in VARIANTS.items():
            sides = [(self.root / f"changed-{k}-{side}.mir").read_text() for side in ("base", "head")]
            with self.subTest(name):
                self.assertEqual([*differences(name, self.captured(k), sides)], [])
                self.assertTrue([*differences(name, self.captured(k), sides[::-1])])
                # The module part counts too: another byte order gives the lanes another meaning.
                other = [x.replace('target datalayout = "e-', 'target datalayout = "E-') for x in sides]
                self.assertTrue(all(a != b for a, b in zip(sides, other, strict=True)))
                self.assertEqual(len([*differences(name, self.captured(k), other)]), 2)
        for path in self.root.glob("changed-*.mir"):
            self.assertIsNone(legal_mir.errors(LLC, path.read_text()), path.name)

    def test_the_combiner_uses_facts_of_lanes(self):
        """The combiner removes a mask of a vector because of another block. Free inputs refute the region of the PHI."""
        row = self.runs[COMBINER]["functions"]["masked_join"]
        self.assertEqual(row["status"], PROVED, row)
        self.assertIn("REGION_REFUTED", [x["status"] for x in row["regions"]])

    def test_one_wrong_lane_is_refuted(self):
        """The witness of each mutant, with all observed lanes in the interpreter. Exactly the changed lane is wrong."""
        self.assertEqual(set(self.wrong), set(VARIANTS))
        for name, (k, *_, changed) in VARIANTS.items():
            with self.subTest(name):
                row = self.wrong[name]
                self.assertEqual((row["status"], row["scope"]), (REFUTED, "Function"), row)
                sides = [functions_of((self.root / f"changed-{k}-{side}.mir").read_text())[name] for side in ("base", "head")]
                old, new = lanes(sides, row["function"]["inputs"])
                self.assertEqual(wrong(old, new), changed, (row["function"]["inputs"], old, new))

    def test_the_evidence_names_the_compiler(self):
        """The snapshots come from one run of the real pass. No file was changed by hand."""
        digest = hashlib.sha256(LLC.read_bytes()).hexdigest()
        runs = [*self.runs, self.upstream]
        self.assertEqual([x["native"]["passes"] for x in runs], PASSES)
        for run in runs:
            self.assertEqual(run["native"]["compiler"], digest)
            self.assertEqual({(r["captureSource"], r["pairCheck"]) for r in run["functions"].values()}, {("native", "pass")})


if __name__ == "__main__":
    unittest.main()
