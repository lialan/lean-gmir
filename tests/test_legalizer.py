"""Integer functions through the real AMDGPU legalizer: `gmir pass`, function verdicts and strict replay.

The compiler makes the new side, so this test does not choose the legal form. An operation that the legalizer splits,
widens or lowers needs the results of packages B, C and D together: carries, parts of a value, shifts and poison.
"""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import region_replay
from test_regions import gmir

RUN = "llc -mtriple=amdgcn-amd-amdhsa -mcpu={} -run-pass=legalizer %s"
CPUS = "gfx900", "gfx1250"
X64, Y64 = "%x:_(i64) = COPY $vgpr0_vgpr1", "%y:_(i64) = COPY $vgpr2_vgpr3"
X, Y = "%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1"
LOW = [X, Y, "%a:_(i16) = G_TRUNC %x(i32)", "%b:_(i16) = G_TRUNC %y(i32)"]
BYTES = [X, Y, "%a:_(i8) = G_TRUNC %x(i32)", "%b:_(i8) = G_TRUNC %y(i32)"]
OUT64, OUT = "$vgpr0_vgpr1 = COPY %r(i64)", "$vgpr0 = COPY %r(i32)"


def wide(op):
    return [X64, Y64, f"%r:_(i64) = {op}", OUT64]


def narrow(head, width, op):
    return [*head, f"%n:_(i{width}) = {op}", "%r:_(i32) = G_ZEXT %n(i" + str(width) + ")", OUT]


def overflow(op):
    return [X, Y, f"%s:_(i32), %c:_(i1) = {op} %x, %y", "%e:_(i32) = G_ZEXT %c(i1)", OUT.replace("%r", "%s"),
            "$vgpr1 = COPY %e(i32)"]


FUNCTIONS = dict(
    add_i64=wide("G_ADD %x, %y"), sub_i64=wide("G_SUB %x, %y"), and_i64=wide("G_AND %x, %y"), xor_i64=wide("G_XOR %x, %y"),
    add_i8=narrow(BYTES, 8, "G_ADD %a, %b"), sub_i8=narrow(BYTES, 8, "G_SUB %a, %b"), mul_i8=narrow(BYTES, 8, "G_MUL %a, %b"),
    and_i8=narrow(BYTES, 8, "G_AND %a, %b"), add_nuw_i8=narrow(BYTES, 8, "nuw G_ADD %a, %b"),
    shl_i8=narrow(BYTES, 8, "G_SHL %a, %b(i8)"), lshr_i8=narrow(BYTES, 8, "G_LSHR %a, %b(i8)"),
    ashr_i8=narrow(BYTES, 8, "G_ASHR %a, %b(i8)"), shl_i16=narrow(LOW, 16, "G_SHL %a, %b(i16)"),
    add_i17=[X, Y, "%a:_(i17) = G_TRUNC %x(i32)", "%b:_(i17) = G_TRUNC %y(i32)", "%n:_(i17) = G_ADD %a, %b",
             "%r:_(i32) = G_SEXT %n(i17)", OUT],
    zext_i64=[X, "%r:_(i64) = G_ZEXT %x(i32)", OUT64], sext_i64=[X, "%r:_(i64) = G_SEXT %x(i32)", OUT64],
    freeze_i8=narrow(BYTES, 8, "G_FREEZE %a"), select_i8=[
        *BYTES, "%c:_(i1) = G_ICMP intpred(ult), %x(i32), %y", "%n:_(i8) = G_SELECT %c(i1), %a, %b",
        "%r:_(i32) = G_ZEXT %n(i8)", OUT],
    saddo=overflow("G_SADDO"), ssubo=overflow("G_SSUBO"), umulo=overflow("G_UMULO"), smulo=overflow("G_SMULO"),
    extract_i16=[X64, "%n:_(i16) = G_EXTRACT %x(i64), 32", "%r:_(i32) = G_ZEXT %n(i16)", OUT],
    insert_i32=[X64, "%y:_(i32) = COPY $vgpr2", "%r:_(i64) = G_INSERT %x, %y(i32), 32", OUT64],
    unmerge_i8=[X, "%a:_(i8), %b:_(i8), %c:_(i8), %d:_(i8) = G_UNMERGE_VALUES %x(i32)", "%r:_(i32) = G_ZEXT %c(i8)", OUT])


def source():
    """The input of the pass. Each function returns the registers that it writes."""
    bodies = {}
    for name, body in FUNCTIONS.items():
        written = ", ".join("implicit " + s.partition(" = ")[0] for s in body if s.startswith("$"))
        bodies[name] = fx.number(["bb.0:", *body, "SI_RETURN " + written])
    return fx.module(bodies, legalized=False)


# The types of these functions are legal already.
LEGAL = {"add_i64", "sub_i64", "and_i64", "xor_i64", "shl_i16", "zext_i64", "sext_i64"}
# Correct changes without a function verdict. The legalizer extends i8 with G_ANYEXT, so the high bits are free. The
# mask removes them, but the search has no proof when arithmetic is between the free bits and the mask.
CHOICE = "UNSUPPORTED", "nondeterministic-value"
OPEN = {**{f"{op}_i8": CHOICE for op in ("add", "sub", "mul", "add_nuw", "shl", "lshr", "ashr", "freeze")},
        "extract_i16": ("UNSUPPORTED", "register-alias")}     # $vgpr0 is a part of the live-in register.
PROVED = FUNCTIONS.keys() - LEGAL - OPEN.keys()


def setUpModule():
    fx.real_library_checks()


@unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
class Legalizer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        (cls.root / "input.mir").write_text(source())

        def run(cpu):
            result = gmir("pass", cls.root / "input.mir", "--llc", fx.LLC, "--run", RUN.format(cpu), "--output", cls.root / cpu)
            assert result.returncode == 0, result.stderr
            data, = json.loads((cls.root / cpu / "report.json").read_text())["runs"]
            return data["functions"]
        with ThreadPoolExecutor(len(CPUS)) as pool:
            cls.rows = dict(zip(CPUS, pool.map(run, CPUS)))

    def test_the_verdicts(self):
        for cpu, rows in self.rows.items():
            self.assertEqual(rows.keys(), FUNCTIONS.keys())
            for name, row in rows.items():
                with self.subTest(name, cpu=cpu):
                    if name in PROVED:
                        self.assertEqual((row["status"], row["basis"], row["scope"]), ("PROVED", "function-theorem", "Function"),
                                         row.get("reason") or row.get("function"))
                    elif name in LEGAL:
                        self.assertEqual(row["status"], "NO_GMIR_CHANGE")
                    else:
                        self.assertEqual((row["status"], row["reason"]), OPEN[name])

    def test_strict_replay(self):
        with ThreadPoolExecutor(len(CPUS)) as pool:
            answers = dict(zip(CPUS, pool.map(lambda cpu: region_replay.strict(self.root / cpu), CPUS)))
        for cpu, answer in answers.items():
            with self.subTest(cpu):
                self.assertEqual(answer["status"], "ACCEPTED")
                proved = {Path(x["evidence"]).name.partition("-")[2] for x in answer["manifests"]
                          if (x["function"] or {}).get("status") == "PROVED"}
                self.assertEqual(proved, PROVED)


if __name__ == "__main__":
    unittest.main()
