"""The compiler captures of the floating-point forms, the frozen numbers and rejections.

The tests of the captures need the compiler of tests/data/float-captures.json. Without it they are skipped, or they fail if
GMIR_TEST_FLOAT_REQUIRED is set.
"""
import functools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import float_captures as fc
import float_reject_cases as rejects
import native_report
import region_fixtures as fx
from slots import each

BIN = fx.ROOT / ".lake/build/bin/gmir"


@functools.cache
def documents():
    return {name: json.loads((fx.ROOT / f"tests/data/float-{name}.json").read_text()) for name in ("forms", "captures", "ledger")}


def need(found, what):
    """Skip the tests of a class without its tools. A gate sets GMIR_TEST_FLOAT_REQUIRED, and then a missing tool is a failure."""
    if not found:
        raise (AssertionError if os.environ.get("GMIR_TEST_FLOAT_REQUIRED") else unittest.SkipTest)(what)
    return found


def makes_the_captures(llc):
    """Another build of the same revision has another digest. Then its complete captures must be equal to the stored ones."""
    found, _ = fc.record(llc, json.loads(fc.FORMS.read_text()))
    stored = documents()["captures"]
    return all(found[k] == stored[k] for k in found if k != "llcSha256")


@functools.cache
def compiler():
    """The compiler of the captures: GMIR_TEST_FLOAT_LLC, or LLC if it is the same program."""
    want, own = documents()["captures"]["llcSha256"], os.environ.get("GMIR_TEST_FLOAT_LLC")
    if own and (not Path(own).is_file() or fc.identity(own) != want and not makes_the_captures(own)):
        raise AssertionError(f"GMIR_TEST_FLOAT_LLC={own} is not the compiler of tests/data/float-captures.json")
    return own or (fx.LLC if fx.LLC and Path(fx.LLC).is_file() and fc.identity(fx.LLC) == want else None)


class Compiler(unittest.TestCase):
    """The frozen forms against a real AMDGPU compiler."""
    @classmethod
    def setUpClass(cls):
        cls.llc = need(compiler(), "the compiler of tests/data/float-captures.json (GMIR_TEST_FLOAT_LLC)")
        cls.doc = documents()["forms"]
        cls.rows = list(fc.forms(cls.doc))

    def test_mandatory_forms_are_legal(self):
        """The compiler accepts every mandatory shape."""
        from float_verdicts import illegal

        cases = {n: fc.with_registers(op, f) for n, op, f in self.rows if f["status"] == "mandatory"}
        self.assertEqual(len(cases), 822)
        self.assertIsNone(illegal(fx.module(cases)))

    def test_legalizer(self):
        """29G03: the end of each concrete form on nine subtargets, and the recorded answers."""
        seen = fc.observe(self.llc, self.doc)
        self.assertEqual(fc.differences(self.doc, seen), [])
        self.assertEqual(fc.compact(seen), documents()["captures"]["answers"])
        self.assertEqual(len(seen), 830)

    def test_verifier(self):
        """The machine verifier accepts each form before the legalizer."""
        self.assertEqual({n: x for n, x in fc.verified(self.llc, self.rows).items() if x}, {})

    def test_modes(self):
        self.assertEqual(fc.moded(self.llc), [m[4] for m in fc.MODES])

    def test_printed_modes(self):
        """29G03: the mode text shows preservesign for each of the four fields, and it does not show positivezero and dynamic."""
        self.assertEqual(fc.printed_modes(self.llc), [set(off) for _, off in fc.ATTRIBUTES])

    def test_translator(self):
        """29G02 and 29G03: the IR translator prints the format of each operand, and `origin` names the forms that it makes."""
        found = fc.translated(self.llc, self.rows)
        self.assertEqual({n for n, _, f in self.rows if f["origin"] == "ir-translator"}, {n for n, lines in found.items() if lines})
        self.assertEqual({op for n, op, _ in self.rows if n not in found}, fc.NO_IR | {"G_FCMP", "G_FCOPYSIGN"})
        for name, op, form in self.rows:
            if name in found:
                line, = found[name]
                for t in {form["dst"], form.get("src") or form["dst"]}:
                    self.assertIn(f"({t})" if form["lanes"] == 1 else f"(<{form['lanes']} x {t}>)", line, name)

    def test_flags(self):
        """29G02: the IR translator prints each flag that the opcode accepts."""
        lost = fc.flags_kept(self.llc, self.doc)
        self.assertEqual({k: v for k, v in lost.items() if v}, {})
        self.assertGreater(len(lost), 15)


class Reference(unittest.TestCase):
    """29G04: the frozen numbers of the ledger."""

    def test_exact_finite_ledger(self):
        """29D10. The kernel gives the frozen result of each named finite example."""
        from float_cases import INFINITY, LEAN
        from float_verdicts import run_lean
        proofs, covered = [], set()
        for case, name, args, expected in documents()["ledger"]["vectors"]:
            if name not in ("convert", "add", "sub", "mul", "div", "sqrt", "fma", "fmad"):
                continue
            fmt, *tail = args
            dst = tail.pop(0) if name == "convert" else None
            nums = [int(x, 16) for x in tail]
            # A NaN operand or result has a choice, and an infinity is no finite example.
            if expected == "nan" or any(x & INFINITY[fmt] == INFINITY[fmt] for x in nums):
                continue
            result = int(expected, 16)
            covered.add(name)
            f, values = LEAN[fmt], " ".join(map(str, nums))
            if dst:
                term = f"some (castValue {f} {LEAN[dst]} {values})"
            elif name == "fmad":
                term = f"some (fmadRun .none {f} {values} 0)"
            elif name in ("fma", "sqrt"):
                op = "fused" if name == "fma" else "root"
                term = f"FPFormat{f}.{op} {values}"
            else:
                term = f"FPFormat{f}.arith .{name} {values}"
            proofs.append(f"-- {case}\nexample : {term} = some {result} := by decide +kernel")
        self.assertEqual(covered, {"convert", "add", "sub", "mul", "div", "sqrt", "fma", "fmad"})
        run_lean(self, text="import GMIR.FPProgram\nopen GMIR\n" + "\n".join(proofs))


class Tables(unittest.TestCase):
    def test_comparison_table(self):
        self.assertEqual(len(rejects.build()), 15)


def snapshot(bodies, attributes):
    """A snapshot of the functions. `attributes` goes to the IR functions, and None removes the IR functions."""
    text = fx.module({n: fx.number(["bb.0:", *b, "S_ENDPGM 0, implicit $vgpr0"]) for n, b in bodies.items()}, legalized=False)
    if attributes is None:
        return re.sub(r"  define void @\w+\(\) #0 \{\n    unreachable\n  \}\n", "", text)
    return text.replace("attributes #0 = { ", f"attributes #0 = {{ {attributes} ") if attributes else text


def dump(text, position):
    """The machine code of the function `f` as mir-llc prints it before the legalizer. `position` replaces "Before" in the header."""
    run = subprocess.run([str(fx.ROOT / ".build/mir/mir-llc"), "-run-pass=legalizer", "-print-before=legalizer", "-x", "mir", "-o",
                          os.devnull, "-"], input=text, capture_output=True, text=True, timeout=fx.COMMAND_LIMIT)
    if run.returncode or run.stderr.count("*** IR Dump Before ") != 1:
        raise AssertionError(run.stderr[-2000:])
    return run.stderr.replace("*** IR Dump Before ", f"*** IR Dump {position} ", 1)


@fx.real_library_check
class Rejected(unittest.TestCase):
    """29G02: `gmir diff` for functions whose floating-point meaning is not in the MIR."""
    WITHOUT_IR = "attributes_missing"       # LLVM refuses the file, so the command has no report.

    @classmethod
    def setUpClass(cls):
        groups = {}
        for name, (old, new, a, b, _) in rejects.REJECT.items():
            if name != cls.WITHOUT_IR:
                groups.setdefault((a, b), {})[name] = old, new
        for name, (old, new) in rejects.FLAG_ONLY.items():
            groups.setdefault(("", ""), {}).update({name: (old, new), name + "_added": (new, old)})
        with tempfile.TemporaryDirectory() as tmp:
            parts = each(lambda x: cls.answers(Path(tmp, str(x[0])), *x[1]), enumerate(groups.items()))
        cls.rows = {k: v for part in parts for k, v in part.items()}

    @staticmethod
    def compare(folder, attributes, pairs):
        folder.mkdir()
        for k, side in enumerate(("old", "new")):
            (folder / f"{side}.mir").write_text(snapshot({n: p[k] for n, p in pairs.items()}, attributes[k]))
        return subprocess.run([str(BIN), "diff", str(folder / "old.mir"), str(folder / "new.mir"), "--forward", "--output", str(folder / "out")],
                              capture_output=True, text=True, timeout=fx.COMMAND_LIMIT)

    @classmethod
    def answers(cls, folder, attributes, pairs):
        run = cls.compare(folder, attributes, pairs)
        report = folder / "out/report.json"
        if not report.exists():
            raise AssertionError(f"gmir diff, exit code {run.returncode}: {run.stderr[-2000:]}")
        return native_report.functions(folder / "out")

    def test_no_verdict(self):
        """A stage that models these operations must keep each pair without a verdict."""
        names = set(rejects.REJECT) - {self.WITHOUT_IR}
        self.assertLessEqual(names, set(self.rows))
        for name in sorted(names):
            with self.subTest(name):
                row = self.rows[name]
                if name in rejects.SIGN_ONLY and row["status"] == "REFUTED":
                    continue
                self.assertIn(row["status"], native_report.OPEN)
                self.assertTrue(row.get("reason"))

    def test_a_function_without_its_ir_is_refused(self):
        """The environment is a part of the IR function. LLVM does not read a machine function without it."""
        old, new, a, b, _ = rejects.REJECT[self.WITHOUT_IR]
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp, "pair")
            code, reason = native_report.rejected(self.compare(folder, (a, b), {self.WITHOUT_IR: (old, new)}))
            self.assertFalse((folder / "out/report.json").exists())
        self.assertEqual(code, "LLVM_CAPTURE")
        self.assertIn(f"function '{self.WITHOUT_IR}' isn't defined in the provided LLVM IR", reason)

    def test_a_capture_that_lost_a_flag(self):
        """29G02: the pass log has the original MI. A snapshot of the same side without one of its flags gets no answer."""
        old, new = (rejects.add(" ".join([*rejects.FLAGS, op])) for op in ("G_FADD", "G_FMUL"))
        sides = {"before": snapshot({"f": old}, ""), "after": snapshot({"f": new}, "")}
        log = dump(sides["before"], "Before") + dump(sides["after"], "After")

        def answer(item):
            folder, texts = item
            source = fx.offline(folder / "in", dict(base=dict(texts, log=log)), name="legalizer")
            return subprocess.run([str(BIN), "offline", str(source), "--output", str(folder / "out")], capture_output=True, text=True,
                                  timeout=fx.COMMAND_LIMIT)
        with tempfile.TemporaryDirectory() as tmp:
            jobs = {("complete", ""): sides}
            for side, text in sides.items():
                for flag in rejects.FLAGS:
                    lost = text.replace(f" {flag} ", " ")
                    self.assertNotEqual(lost, text)
                    jobs[side, flag] = {**sides, side: lost}
            found = dict(zip(jobs, each(answer, [(Path(tmp, "-".join(k)), v) for k, v in jobs.items()])))
            native_report.completed(found.pop(("complete", "")))
            row = native_report.functions(Path(tmp, "complete-", "out"))["f"]
        self.assertEqual(row["pairCheck"], "pass")
        self.assertIn(row["status"], ("REFUTED", *native_report.OPEN))
        for key, run in found.items():
            with self.subTest(key):
                self.assertEqual(native_report.rejected(run), ("INVALID_REQUEST", "snapshot differs from its dump frame"))

    def test_evidence_that_lost_a_flag(self):
        """29G02: strict replay reads the flags from the captured MIR again. A capture that lost one is rejected."""
        flags = rejects.FLAGS
        old, new = (rejects.add(" ".join([*flags, op])) for op in ("G_FADD", "G_FMUL"))
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            row = self.answers(top / "pair", ("", ""), {"f": (old, new)})["f"]
            self.assertIn(row["status"], ("REFUTED", *native_report.OPEN))

            def replay(path):
                return subprocess.run([str(BIN), "replay", "--evidence", str(path), "--strict"], capture_output=True, text=True,
                                      timeout=fx.COMMAND_LIMIT)
            run = replay(top / "pair/out")
            self.assertEqual((run.returncode, json.loads(run.stdout)["status"]), (0, "ACCEPTED"), run.stderr[-2000:])
            for file in ("input.mir", "right.mir"):
                for flag in flags:
                    with self.subTest(file, flag=flag):
                        copy = native_report.forged(top / "pair/out", top / f"{file}-{flag}", file, lambda s: s.replace(f" {flag} ", " "))
                        native_report.rejected(replay(copy))

    def test_a_flag_is_a_change(self):
        for name in rejects.FLAG_ONLY:
            for row in (name, name + "_added"):
                with self.subTest(row):
                    self.assertIn(self.rows[row]["status"], ("PROVED", "REFUTED", *native_report.OPEN))


if __name__ == "__main__":
    unittest.main()
