"""Both directions of a local statement with premises or with divisions that can trap (`--equiv`).

The reverse direction has the same premises as the forward direction, and its outputs count where no division of its
own source traps. `Search` runs `gmir verify --equiv` and strict replay.
"""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx

XY = "inputs %x:_(i4), %y:_(i4)\n"
X = "inputs %x:_(i4)\n"
CASES = dict(
    # The reviewed defect: without the premise, x = 15 refuted the reverse direction.
    extend=X + "pre %x KnownBits:0??? && %x defined\n%r:_(i8) = G_ZEXT %x\nret %r\n=>\n%r:_(i8) = G_SEXT %x\nret %r\n",
    nuw=X + "pre %x KnownBits:0??? && %x defined\n%r:_(i4) = nuw G_ADD %x, i4 1\nret %r\n=>\n%r:_(i4) = G_ADD %x, i4 1\nret %r\n",
    exact=X + "pre %x KnownBits:00?? && %x defined\n%r:_(i4) = exact G_LSHR %x, i4 1\nret %r\n=>\n%r:_(i4) = G_LSHR %x, i4 1\nret %r\n",
    remainder=XY + "%r:_(i4) = G_UREM %x, %y\nret %r\n=>\n%q:_(i4) = G_UDIV %x, %y\n%m:_(i4) = G_MUL %q, %y\n"
              "%r:_(i4) = G_SUB %x, %m\nret %r\n",
    by_one=XY + "pre %y KnownBits:0001 && %y defined\n%r:_(i4) = G_UDIV %x, %y\nret %r\n=>\nret %x\n",
    by_zero_or_one=XY + "pre %y KnownBits:000? && %y defined\n%r:_(i4) = G_UDIV %x, %y\nret %r\n=>\nret %x\n")


# The reverse direction is false only where the premise holds and the values differ.
REVERSE = dict(extend="PROVED", nuw="PROVED", exact="REFUTED", remainder="PROVED", by_one="PROVED", by_zero_or_one="REFUTED")
# The inputs that refute a reverse direction: (number of the operand, its possible values). LangRef gives poison for `lshr exact`
# if the shift removes a bit that is not zero, and undefined behavior for `udiv` by zero.
REFUTING = dict(exact=(0, (1, 3)), by_zero_or_one=(1, (0,)))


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
                    found = {k: row.get(k, {}).get("status") for k in ("forward", "reverse")}
                    self.assertEqual((row.get("replay"), found), ("ACCEPTED", dict(forward="PROVED", reverse=REVERSE[name])), row.get("reason"))
                    if REVERSE[name] == "REFUTED":
                        # The counterexample satisfies the premise.
                        point = [native_report.number(x) for x in row["reverse"]["witness"][0]]
                        operand, values = REFUTING[name]
                        self.assertIn(point[operand], values, point)
            self.assertEqual(self.gmir("replay", "--strict", "--evidence", work / "out")["status"], "ACCEPTED")


if __name__ == "__main__":
    unittest.main()
