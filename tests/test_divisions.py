"""Division and remainder in the function theorem (I04): acceptance cases B15 to B20.

`Meaning` compares the Lean evaluator on the rendered text, the untrusted executor and the reference of
test_flags.py. `Statement` checks the local form for divisions that can trap. `Production` runs the pairs of
division_cases.py through `gmir diff` and strict replay.
"""
import re
import unittest

import division_cases
import legal_pairs
import native_report
import region_fixtures as fx
import region_program
import region_replay
import test_flags
import traps
from mir import Invalid, Unsupported, encode_inputs, read_rewrite
from test_worker import evaluate
from region_core.canon import RegionError, digest, loads
from test_region_replay import edit, reseal

SOURCE = (fx.ROOT / "tests/RegionDivisions.lean").read_text()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
KEYS = ("G_UDIV", "G_SDIV", "G_UREM", "G_SREM", "G_UDIV+exact", "G_SDIV+exact")


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionDivisions.lean, and its theorems use the standard axioms only."""
        self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", SOURCE.replace("#print axioms", "")))
        output = "\n".join(self.lean(SOURCE.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", SOURCE, re.M)
        self.assertGreater(len(named), 20)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def test_the_rendered_text_is_the_definition(self):
        """`rfl` between each rendered division and tests/RegionDivisions.lean. The renderer has no other division."""
        body = [SOURCE.replace("import GMIR\n", "", 1)]
        for op in KEYS[:4]:
            name = f"RegionDivisions.{'quotient' if op.endswith('DIV') else 'remainder'} {'true' if op[2] == 'S' else 'false'}"
            for w in (1, 7, 8, 16, 32, 64, 96):
                for args in ([("in", 3, w), ("in", 5, w)], [("in", 3, w), ("lit", w, format((1 << w) - 1, f"0{(w + 3) // 4}x"))]):
                    given = " ".join(region_program.lean_atom(a) for a in args)
                    body.append(f"example : ({region_program.lean_expr(('op', op, w, args))} : Expr {w}) = {name} {given} := rfl")
        self.lean("\n".join(body))

    def test_lean_the_executor_and_langref_agree(self):
        self.agree([(key, w, w) for key in KEYS for w in (1, 2, 3, 4, 5)])

    def test_they_agree_at_the_limits_of_each_width(self):
        self.agree([(key, w, w) for key in KEYS for w in (7, 8, 16, 32, 64, 96, 128)])


class Statement(unittest.TestCase):
    """The first line `undefined division` of a local statement (integration/traps.py)."""
    PLAIN = "inputs %x:_(i32), %y:_(i32)\n%r:_(i32) = {}\nret %r\n=>\n{}ret {}\n"
    LOWER = "%q:_(i32) = G_UDIV %x, %y\n%m:_(i32) = G_MUL %q, %y\n%s:_(i32) = G_SUB %x, %m\n"

    def test_the_line_is_necessary(self):
        """Without it, `Expr.eval` would give a value to `x / 0`, and the decoder does not accept the statement."""
        text = self.PLAIN.format("G_UREM %x, %y", self.LOWER, "%s")
        with self.assertRaisesRegex(Unsupported, "unsupported divisor"):
            read_rewrite(text)
        read_rewrite(traps.HEADER + "\n" + text)
        # It is for divisions that can trap, and for nothing else.
        for bad in (self.PLAIN.format("G_UREM %x, i32 7", "", "%x"), self.PLAIN.format("G_ADD %x, %y", "", "%x")):
            with self.subTest(bad), self.assertRaises((Invalid, Unsupported)):
                read_rewrite(traps.HEADER + "\n" + bad)

    def test_the_form(self):
        """The source values count only where no source division traps. The last output is about the target."""
        names, dag, _ = read_rewrite(traps.HEADER + "\n" + self.PLAIN.format("G_SREM %x, %y", self.LOWER, "%s"))
        self.assertEqual(len(dag["outputs"]), 2)
        minimum, ones = 1 << 31, (1 << 32) - 1
        points = ((5, 0), (minimum, ones), (7, 2))
        rows = [evaluate(dag, encode_inputs(names, dag, {n: f"{v:08x}" for n, v in zip(names, p, strict=True)}))
                for p in points]
        self.assertTrue(all(r["guard"] and r["refines"] for r in rows), rows)
        zero, overflow, plain = ([tuple(None if v == "poison" else int(v, 16) for v in o) for o in r["outputs"]] for r in rows)
        # Each output is (source, target). The unsigned target traps on zero only, so it is defined on the overflow.
        self.assertEqual([s for s, _ in zero + overflow], [None] * 4)
        self.assertEqual((zero[1][1], overflow[1][1]), (None, 1))
        self.assertEqual(plain, [(1, 1), (1, 1)])


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = division_cases
    SHARDS = 14

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            if expected == test_flags.flag_cases.OPEN:
                continue
            with self.subTest(name):
                entry = test_flags.registers((None, None))
                if expected == "REFUTED":
                    entry.update(self.rows[name]["function"]["inputs"])
                else:
                    # A negative dividend and positive divisor with a nonzero remainder.
                    entry.update(test_flags.registers((2**32 - 7, 3)))
                self.assertEqual(test_flags.allowed(test_flags.run(source, entry), test_flags.run(target, entry)),
                                 expected != "REFUTED")

    def inputs(self, name):
        given = super().inputs(name)
        return [test_flags.signed(given[x], 32) if x in given else None for x in ("$vgpr0", "$vgpr1")]

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def test_the_counterexamples_are_at_the_limit(self):
        """B16 and B20: the input of the theorem traps in the target, or it shows the rounding."""
        for op in division_cases.OPS:
            x, y = self.inputs(f"{op.lower()}_unused_register")
            with self.subTest(op):
                self.assertTrue(y in (None, 0) or op[0] == "S" and y == -1 and x in (None, division_cases.MIN))
        for name in ("sdiv_unused_minus_one", "srem_unused_minus_one", "srem_minus_one_back"):
            # Poison may also trigger the trap. Check the signed overflow independently.
            self.assertIn(self.inputs(name)[0], (None, division_cases.MIN))
            old, new, _ = self.cases[name]
            overflow = test_flags.registers((1 << 31, 0))
            self.assertNotEqual(test_flags.run(old, overflow), test_flags.TRAP)
            self.assertEqual(test_flags.run(new, overflow), test_flags.TRAP)
        for name, divisor in (("sdiv_4_is_no_shift", 4), ("srem_4_is_no_mask", 4), ("srem_3_is_no_modulo", 3)):
            x, _ = self.inputs(name)
            with self.subTest(name):
                self.assertTrue(x < 0 and x % divisor)
        x, y = self.inputs("sdiv_exact_add")
        self.assertTrue(abs(x) % abs(y))

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_theorem_has_the_condition(self):
        """B19: each trap of the new side has a reason in the composition.

        A changed division has a local statement about its conditions. A division that both sides run has the
        condition of the old side as its reason (`shared`), also if a changed region computes the divisor.
        """
        for name, changed in (("srem_lowered", True), ("arm_urem_lowered", True), ("urem_lowered_changed_divisor", True),
                              ("udiv_changed_divisor", False), ("srem_changed_divisor", False)):
            with self.subTest(name):
                path = self.evidence(name)
                composition = loads((path / "composition.json").read_bytes())
                step, = [s["traps"] for b in composition["blocks"] for s in b["steps"] if "traps" in s]
                self.assertTrue(step["all"])
                self.assertEqual((bool(step["show"]), bool(step["shared"])), (changed, not changed))
                marked = [p for p in path.glob("*.mir") if p.read_bytes().startswith(traps.HEADER.encode() + b"\n")]
                self.assertEqual(bool(marked), changed)

    @native_report.retired(native_report.DOCUMENTS)
    def test_evidence_about_another_division_is_rejected(self):
        """Another reason for a trap, no reason, a step without conditions, and a graph with another operation."""
        def step(change):
            def apply(doc):
                here, = [s for b in doc["blocks"] for s in b["steps"] if "traps" in s]
                change(here)
            return "composition.json", apply

        def exchange(doc):
            found = [x for x in doc["instrs"] if x["opKey"] == "G_SDIV"]
            self.assertTrue(found)
            for ins in found:
                ins["opKey"] = "G_UDIV"
        path = self.evidence("srem_lowered")
        before = {p: p.read_bytes() for p in path.rglob("*") if p.is_file()}
        for name, (file, change) in dict(
                no_conditions=step(lambda s: s.pop("traps")), no_reason=step(lambda s: s["traps"].update(all=[])),
                not_shown=step(lambda s: s["traps"].update(show=[])),
                not_assumed=step(lambda s: s["traps"].update(assume=[])),
                other_position=step(lambda s: s["traps"].update(all=[1])),
                other_field=step(lambda s: s["traps"].update(why="safe")),
                unsigned_graph=("graph.new.json", exchange)).items():
            try:
                edit(path, file, change)
                if file == "composition.json":
                    composition = loads((path / file).read_bytes())
                    edit(path, "function.json", lambda d: d.update(composition=digest(composition)))
                reseal(path)
                with self.subTest(name), self.assertRaises((RegionError, region_replay.proof.Rejected)):
                    region_replay.strict(path)
            finally:
                for p, data in before.items():
                    p.write_bytes(data)
        self.assertEqual(region_replay.strict(path)["status"], "ACCEPTED")


if __name__ == "__main__":
    unittest.main()
