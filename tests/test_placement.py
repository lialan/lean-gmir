"""Claims about the addresses of objects (28A01, 28A04), in the report and in strict replay.

An equal stack table does not give equal frames: the slots for callee-saved registers come before the other objects and
are not in the table. `Pressure` shows this with llc. So a claim about a frame address compares both functions
at one address for each index. A refutation with one global needs an address that a linker can select.
"""
from pathlib import Path
import subprocess
import tempfile
import unittest

import native_report
import object_cases
import region_fixtures as fx
from slots import each
from test_memory_contract import diff
from test_region_report import replay

# Name in object_cases.py to verdict. The mask of global_mask_weak changes nothing if the linker gives 16 bytes of alignment.
CLAIMS = dict(frame_chain="PROVED", frame_offsets="REFUTED", frame_objects="REFUTED", global_chain="PROVED", global_offsets="REFUTED",
              global_mask_weak="REFUTED", assert_add_p1="REFUTED", assert_drop_p5="PROVED")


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

    def test_the_verdicts_and_strict_replay(self):
        for name, reply in zip(CLAIMS, each(lambda n: replay(self.root / n), CLAIMS)):
            with self.subTest(name):
                self.assertEqual(self.found[name][name]["status"], CLAIMS[name], self.found[name][name].get("reason"))
                again, = native_report.accepted(self.root / name, reply)
                self.assertEqual(again["function"]["status"], CLAIMS[name])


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

    def test_the_order_of_the_instructions_is_no_counterexample(self):
        """The large pair has two frames and the small pair has one, and nothing in the captures separates the two.

        The sides differ only in the order of independent instructions, so a REFUTED row is wrong. Strict replay accepts each row.
        """
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def run(job):
                count, first = job
                name = f"p{count}-{first}"
                rows = diff(root, name, [self.compile(count, early, "ir-translator") for early in (first, not first)])
                return rows["f"], native_report.accepted(root / name, replay(root / name))
            jobs = [(count, first) for count in (3, 80) for first in (True, False)]
            for (count, first), (row, (claim,)) in zip(jobs, each(run, jobs)):
                with self.subTest(count=count, first=first):
                    self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN", "PROVED"))
                    self.assertEqual(bool(claim["function"]), row["status"] == "PROVED")


if __name__ == "__main__":
    unittest.main()
