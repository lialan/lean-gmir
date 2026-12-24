"""Both directions of a local statement with premises or with divisions that can trap (`--equiv`).

The reverse direction has the same premises as the forward direction, and its outputs count where no division of its
own source traps (integration/traps.py). `Encoding` compares each direction with the meaning below on the named premise and trap cases. The meaning uses nothing of the pipeline. `Certificate` checks which evidence the decoder of
replay accepts. `Search` runs `gmir verify --equiv` and strict replay.
"""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import proof
from mir import Unsupported, encode_inputs, read_rewrite
from test_worker import evaluate

XY = "inputs %x:_(i4), %y:_(i4)\n"
X = "inputs %x:_(i4)\n"
TRAP = "undefined division\n"
BELOW = "%c:_(i1) = G_ICMP intpred(ult), %x, i4 "
CASES = dict(
    # The reviewed defect: without the premise, x = 15 refuted the reverse direction.
    extend="given 1\n" + X + BELOW + "-8\n%r:_(i8) = G_ZEXT %x\nret %c, %r\n=>\n%r:_(i8) = G_SEXT %x\nret i1 true, %r\n",
    nuw="given 1\n" + X + BELOW + "-8\n%r:_(i4) = nuw G_ADD %x, i4 1\nret %c, %r\n=>\n"
        "%r:_(i4) = G_ADD %x, i4 1\nret i1 true, %r\n",
    exact="given 1\n" + X + BELOW + "4\n%r:_(i4) = exact G_LSHR %x, i4 1\nret %c, %r\n=>\n"
          "%r:_(i4) = G_LSHR %x, i4 1\nret i1 true, %r\n",
    remainder=TRAP + XY + "%r:_(i4) = G_UREM %x, %y\nret %r\n=>\n%q:_(i4) = G_UDIV %x, %y\n%m:_(i4) = G_MUL %q, %y\n"
              "%r:_(i4) = G_SUB %x, %m\nret %r\n",
    by_one=TRAP + "given 1\n" + XY + "%c:_(i1) = G_ICMP intpred(eq), %y, i4 1\n%r:_(i4) = G_UDIV %x, %y\nret %c, %r\n=>\n"
           "ret i1 true, %x\n",
    by_zero_or_one=TRAP + "given 1\n" + XY + "%c:_(i1) = G_ICMP intpred(ult), %y, i4 2\n%r:_(i4) = G_UDIV %x, %y\n"
                   "ret %c, %r\n=>\nret i1 true, %x\n")


def lift(f):
    """An operation whose result is poison if an operand is poison. `f` can also return None."""
    return lambda *v: None if None in v else f(*v)


def trapping(y):
    return y in (None, 0)


# For each case: the premise, then for each side the undefined behavior and the value. None is poison.
MEANING = dict(
    extend=(lift(lambda x: x < 8), (None, lambda x: x), (None, lift(lambda x: x | 0xf0 if x & 8 else x))),
    nuw=(lift(lambda x: x < 8), (None, lift(lambda x: x + 1 if x < 15 else None)), (None, lift(lambda x: (x + 1) % 16))),
    exact=(lift(lambda x: x < 4), (None, lift(lambda x: None if x & 1 else x >> 1)), (None, lift(lambda x: x >> 1))),
    remainder=(lambda x, y: True, (lambda x, y: trapping(y), lift(lambda x, y: x % y)),
               (lambda x, y: trapping(y), lift(lambda x, y: x - x // y * y))),
    by_one=(lambda x, y: None if y is None else y == 1, (lambda x, y: trapping(y), lift(lambda x, y: x // y)),
            (None, lambda x, y: x)),
    by_zero_or_one=(lambda x, y: None if y is None else y < 2,
                    (lambda x, y: trapping(y), lift(lambda x, y: x // y)), (None, lambda x, y: x)))
# The reverse direction is false only where the premise holds and the values differ.
REVERSE = dict(extend="PROVED", nuw="PROVED", exact="REFUTED", remainder="PROVED", by_one="PROVED", by_zero_or_one="REFUTED")


def holds(name, direction, point):
    """The meaning of one direction at one input."""
    premise, *sides = MEANING[name]
    (trap, value), (new_trap, new_value) = sides if direction == "forward" else sides[::-1]
    if premise(*point) is not True or trap and trap(*point):
        return True
    if new_trap and new_trap(*point):
        return False
    return value(*point) is None or value(*point) == new_value(*point)


def directions(name):
    text = CASES[name]
    return dict(zip(proof.DIRECTIONS, proof.obligations((text, *read_rewrite(text))), strict=True))


class Encoding(unittest.TestCase):
    def test_each_direction_is_its_meaning(self):
        for name in CASES:
            for direction, (_, names, dag, _) in directions(name).items():
                def check(purpose, point, expected):
                    values = {n: "poison" if v is None else f"{v:x}" for n, v in zip(names, point, strict=True)}
                    with self.subTest(name=name, direction=direction, purpose=purpose):
                        self.assertEqual(holds(name, direction, point), expected)
                        row = evaluate(dag, encode_inputs(names, dag, values))
                        self.assertEqual(row["refines"], expected)

                if name in ("extend", "nuw"):
                    check("last value satisfying the premise", (7,), True)
                    check("excluded sign extension or wrap", (15,), True)
                    check("poison premise", (None,), True)
                elif name == "exact":
                    check("discarded low bit", (3,), direction == "forward")
                    check("even input", (2,), True)
                elif name == "remainder":
                    check("nonzero remainder", (7, 3), True)
                    check("both sides trap", (7, 0), True)
                else:
                    check("unit divisor", (7, 1), True)
                    check("zero divisor", (7, 0), name == "by_one" or direction == "forward")

    def test_a_premise_with_a_division_that_can_trap_has_no_reverse(self):
        text = (TRAP + "given 1\n" + XY + "%q:_(i4) = G_UDIV %x, %y\n%c:_(i1) = G_ICMP intpred(eq), %q, i4 1\nret %c, %x\n"
                "=>\nret i1 true, %x\n")
        _, back = proof.obligations((text, *read_rewrite(text)))
        self.assertIsInstance(back, Unsupported)
        self.assertIn("premise", str(back))

    def check_reverse_limit(self, text, last, reason):
        good = text(last)
        _, back = proof.obligations((good, *read_rewrite(good)))
        self.assertEqual(tuple(back[1:]), tuple(read_rewrite(good, reverse=True)))
        over = text(last + 1)
        _, back = proof.obligations((over, *read_rewrite(over)))
        self.assertIsInstance(back, Unsupported)
        self.assertEqual(str(back), reason)

    def test_a_reverse_above_the_expression_budget_is_unsupported(self):
        """The forward statement is in the budget. The conditions of the other direction exceed it."""
        def text(count):
            doubled = "".join(f"%d{k + 1}:_(i32) = G_ADD %d{k}, %d{k}\n" for k in range(count))
            return (TRAP + "given 1\ninputs %x:_(i32), %y:_(i32)\n%c:_(i1) = G_ICMP intpred(ult), %x, i32 4\n"
                    "%r:_(i32) = G_UDIV %x, %y\nret %c, %r\n=>\n"
                    f"%d0:_(i32) = G_UDIV %x, %y\n{doubled}ret i1 true, %d{count}\n")
        # Six doublings give cost 255 before require adds the conditions.
        self.check_reverse_limit(text, 5, "expression budget")

    def test_a_reverse_above_the_instruction_limit_is_unsupported(self):
        """Each output of the new source gets its conditions. Equal nodes become one node only after the limit."""
        def text(count):
            old, new = (", ".join([x] * count) for x in ("%x", "%q"))
            return (f"{TRAP}given 1\n{XY}{BELOW}4\nret %c, {old}\n=>\n%q:_(i4) = G_UDIV %x, %y\n"
                    f"ret i1 true, {new}\n")
        # Three instructions and two requires per result including the trap condition.
        self.check_reverse_limit(text, 29, "too many instructions")


@fx.real_library_check
class Certificate(unittest.TestCase):
    """The decoder of a certificate with two directions. No Lean elaboration."""

    def decode(self, name, encoding):
        """Decode a certificate whose reverse direction is a refutation of the given encoding."""
        text = CASES[name]
        item = (text, *read_rewrite(text))
        back = encoding(item)
        _, names, dag, layout = back
        # Explicit fixtures for a missing premise, an inexact shift and a trapping divisor.
        values = dict(extend=["f"], nuw=["f"], exact=["1"], by_zero_or_one=["1", "0"])
        witness = dict(zip(names, values[name], strict=True))
        observed = evaluate(dag, encode_inputs(names, dag, witness))
        proposal = dict(witness=witness, observed=observed, output=int(name == "by_zero_or_one"))
        _, evidence = proof.certify(text, names, dag, proposal, layout)
        records = dict(forward=proof.direction_record("forward", item, None),
                       reverse=proof.direction_record("reverse", back, dict(evidence, axioms=[])))
        data = proof.canonical(proof.envelope(item, records)) + b"\n"
        return proof.decode_certificate(data, text.encode(), allow_pair=True)[1]

    @fx.real_library_check
    def test_the_encoding_without_the_premise_is_rejected(self):
        """The certificates that the exchanged outputs gave: the input violates the premise."""
        for name in ("extend", "nuw"):
            with self.subTest(name), self.assertRaises(proof.Rejected):
                self.decode(name, lambda item: (*item[:2], proof.reverse_dag(item[2]), item[3]))

    def test_a_true_refutation_is_decoded(self):
        for name in ("exact", "by_zero_or_one"):
            with self.subTest(name):
                answer = self.decode(name, lambda item: list(proof.obligations(item))[1])
                self.assertEqual((answer["status"], answer["reverse"]["status"]), ("REFUTED", "REFUTED"))


@fx.real_library_check
class Search(unittest.TestCase):
    def gmir(self, *args):
        p = subprocess.run([fx.ROOT / ".lake/build/bin/gmir", *args], capture_output=True, text=True, timeout=fx.COMMAND_LIMIT)
        self.assertIn(p.returncode, (0, 3), (p.stdout[-800:], p.stderr[-800:]))
        return json.loads(p.stdout)

    @fx.real_library_check
    def test_both_directions_and_strict_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            paths = [work / f"{name}.mir" for name in CASES]
            for path, text in zip(paths, CASES.values(), strict=True):
                path.write_text(text)
            rows = self.gmir("verify", *paths, "--equiv", "--output", work / "out")["results"]
            for name, row in zip(CASES, rows, strict=True):
                with self.subTest(name):
                    self.assertEqual((row["replay"], row["forward"]["status"], row["reverse"]["status"]),
                                     ("ACCEPTED", "PROVED", REVERSE[name]))
                    if REVERSE[name] == "REFUTED":
                        # The counterexample satisfies the premise.
                        found = row["reverse"]["proof"]["witness"]
                        point = [int(found[n][0], 16) for n in ("%x", "%y") if n in found]
                        self.assertFalse(holds(name, "reverse", point), point)
            self.assertEqual(self.gmir("replay", "--strict", "--evidence", work / "out")["status"], "ACCEPTED")


if __name__ == "__main__":
    unittest.main()
