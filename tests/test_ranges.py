"""The bounds that keep an operation in the range of LLVM (GMIR/InRange.lean, Phase 2.7, B2 and B3).

Check transfer rules at a signed wrap and certificates for bounded fields and products.
Both need the built library only. No test here runs `gmir diff`.
"""
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

import region_fixtures as fx
import region_partial
import region_program
import region_replay


LOOP = """bb.0:
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
%z:_(i32) = G_CONSTANT i32 0
%o:_(i32) = G_CONSTANT i32 1
%k:_(i32) = G_CONSTANT i32 {limit}
G_BR %bb.1
bb.1:
%i:_(i32) = G_PHI %z(i32), %bb.0, %j(i32), %bb.2
%s:_(i32) = G_PHI %y(i32), %bb.0, %t(i32), %bb.2
%c:_(i1) = G_ICMP intpred(ult), %i(i32), %k
G_BRCOND %c(i1), %bb.2
G_BR %bb.3
bb.2:
%r:_(i32) = G_UBFX %x, %i(i32), %o
%t:_(i32) = G_ADD %s, %r
%j:_(i32) = G_ADD %i, %o
G_BR %bb.1
bb.3:
$vgpr0 = COPY %s(i32)
S_ENDPGM 0, implicit $vgpr0"""


def program(lines):
    return region_program.program(region_replay.project(fx.module({"f": lines}), "f", "old")[2].doc)


def certificate(p):
    """The Lean arguments, or None if the search has no proof."""
    try:
        return region_partial.range_proof(p, region_program.target)
    except LookupError:
        return None


def check_ranges(rows):
    """Prove InRange for positive fixtures and rejection of each invalid certificate."""
    body = ["import GMIR", "open GMIR", "set_option maxRecDepth 100000"]
    for k, (p, registers, facts, valid) in enumerate(rows):
        blocks = [f"⟨{region_program.lean_list(map(region_program.lean_inst, insts))}, {region_program.lean_term(term)}⟩"
                  for insts, term in p.blocks]
        body.append(f"def p{k} : Program := ⟨{region_program.lean_list(blocks)}, by decide +kernel⟩")
        if valid:
            body += [f"example : p{k}.withChoices.InRange :=",
                     f"  ChoiceProgram.inRange_of_rangesOK (T := {registers}) (Γ := {facts}) (by decide +kernel)"]
        else:
            body.append(f"example : p{k}.withChoices.rangesOK {registers} {facts} = false := by decide +kernel")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Ranges.lean"
        path.write_text("\n".join(body) + "\n")
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT, capture_output=True, text=True,
                             env={"LEAN_NUM_THREADS": "4", **os.environ})
    if run.returncode:
        raise AssertionError(run.stdout[:3000] + run.stderr[:1000])


class Search(unittest.TestCase):
    def test_masked_offset_and_small_product(self):
        prefix = "%m = G_AND %x, #15\n%n = G_LSHR %y, #28\n%r = "
        rows = []
        for operation in ("G_UBFX %x, %m, #4", "G_SBFX %x, %m, #4", "G_UMULFIX %m, %n, 0", "G_SMULFIX %m, %n, 0"):
            p = program(fx.block(prefix + operation, "%r"))
            proof = certificate(p)
            self.assertIsNotNone(proof, operation)
            rows.append((p, *proof, True))
        check_ranges(rows)
        self.assertIsNone(certificate(program(fx.block("%r = G_UBFX %x, %y, #4", "%r"))))

    def test_a_loop_counter(self):
        """The bound of a counter comes from the comparison in the header. The certificate has one fact list for each block."""
        def loop(limit):
            return program(fx.number(LOOP.format(limit=limit).splitlines()))
        good, bad = loop(32), loop(33)
        found = certificate(good)
        self.assertIsNotNone(found)
        self.assertIsNone(certificate(bad))
        weaker = found[1].replace("⟨0, 31, 0, 31⟩", "⟨0, 30, 0, 30⟩")
        # The certificate of one program is no evidence for the other one, and a changed bound is no invariant.
        rows = [(good, *found, True), (bad, *found, False), (good, found[0], "[]", False), (good, "[]", found[1], False)]
        if weaker != found[1]:
            rows.append((good, found[0], weaker, False))
        check_ranges(rows)


if __name__ == "__main__":
    unittest.main()
