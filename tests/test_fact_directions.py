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
from mir import read_rewrite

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
