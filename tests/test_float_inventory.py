"""The frozen scope of Phase 2.9 (29G01 to 29G05): documents, compiler captures, the independent reference and rejections.

The tests need the compiler of docs/phase29/captures.json and two checkouts. Without them they are skipped, or they fail if
GMIR_TEST_FLOAT_REQUIRED is set.
"""
import ast
import copy
import functools
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
import unittest

import float_captures as fc
import float_reference as ref
import float_reject_cases as rejects
import region_fixtures as fx
import proof
import region_capture
import region_replay
from region_core.canon import loads
from slots import each
from test_region_replay import edit, reseal

DOCS = fx.ROOT / "docs/phase29"
BIN = fx.ROOT / ".lake/build/bin/gmir"
# The checkouts that have the pinned commits. They are only read.
LLVM = Path(os.environ.get("GMIR_LLVM_CHECKOUT", "/home/nod/llvm-project"))
ARITH = Path(os.environ.get("GMIR_ARITH_CHECKOUT", "/home/nod/lean-migration-4.37.0/lean-rj-arith"))


def load_freeze():
    spec = importlib.util.spec_from_file_location("float_freeze", DOCS / "freeze.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


freeze = load_freeze()


@functools.cache
def documents():
    return freeze.load()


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
        raise AssertionError(f"GMIR_TEST_FLOAT_LLC={own} is not the compiler of docs/phase29/captures.json")
    return own or (fx.LLC if fx.LLC and Path(fx.LLC).is_file() and fc.identity(fx.LLC) == want else None)


class Freeze(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        need((LLVM / ".git").exists() and (ARITH / ".git").exists(), "the checkouts of LLVM and lean-rj-arith")
        cls.repos = freeze.Repo(LLVM, freeze.LLVM), freeze.Repo(ARITH, freeze.ARITH), freeze.Repo(fx.ROOT, freeze.GMIR_SOURCES)

    def problems(self, change=None):
        docs = documents()
        if change:
            docs = copy.deepcopy(docs)
            change(docs)
        return freeze.problems(docs, *self.repos)

    def test_comparison_table(self):
        import verdicts
        table, = [pairs for name, pairs, _ in verdicts.tables() if name == "floats"]
        self.assertEqual(len(table), 15)
        self.assertEqual(table, rejects.build())

    def test_the_real_files(self):
        self.assertEqual(self.problems(), [])

    def test_each_missing_or_wrong_entry_is_an_error(self):
        """The two blocking findings of the preparatory review are the first four changes."""
        def forms(d, op):
            return d["forms"]["opcodes"][op]["forms"]

        def drop(op, keep):
            def change(d):
                d["forms"]["opcodes"][op]["forms"] = [f for f in forms(d, op) if keep(f)]
            return change

        def cite(**new):
            def change(d):
                c = d["forms"]["opcodes"]["G_FADD"]["definition"]
                c.update(new)
                for k in [k for k, v in new.items() if v is None]:
                    del c[k]
            return change

        def case(name, key, **new):
            return lambda d: d["ledger"]["items"][name]["cases"][key].update(new)

        changes = {
            "G_FCMP i32 vectors": (drop("G_FCMP", lambda f: f["dst"] != "i32" or f["lanes"] == 1), "'i32', 'f16', 2"),
            "G_FCMP i32 scalars": (drop("G_FCMP", lambda f: f["dst"] != "i32" or f["lanes"] != 1), "'i32', 'f32', 1"),
            "citation without file": (cite(file=None, line=1), "needs file, line and text"),
            "citation without text": (cite(text=None), "definition"),
            "citation without line": (cite(line=None), "needs file, line and text"),
            "wrong line": (cite(line=1), "does not contain the cited text"),
            "wrong blob": (lambda d: d["forms"]["files"].update({"llvm/docs/LangRef.md": "0" * 40}), "has not the blob"),
            "s16 as a format": (lambda d: next(f for f in forms(d, "G_FADD") if f["dst"] == "s16").update(status="mandatory"), "does not identify a format"),
            "deferred mandatory form": (lambda d: forms(d, "G_FADD")[0].update(status="deferred"), "is in the matrix"),
            "excluded form that LLVM IR makes": (lambda d: next(f for f in forms(d, "G_FDIV") if f["dst"] == "bf16").update(status="version-inapplicable"), "so it is mandatory"),
            "excluded conversion to bf16": (lambda d: next(f for f in forms(d, "G_SITOFP") if (f["dst"], f["src"]) == ("bf16", "i32")).update(status="version-inapplicable"), "so it is mandatory"),
            "excluded form without evidence": (lambda d: next(f for f in forms(d, "G_FMINNUM_IEEE") if f["dst"] == "bf16").pop("evidence"), "so it is mandatory"),
            "hidden failure of the legalizer": (lambda d: next(f for f in forms(d, "G_FDIV") if f["dst"] == "bf16").update(legalizes=True), "legalizes does not agree"),
            "form without an origin": (lambda d: forms(d, "G_FADD")[0].pop("origin"), "needs an origin"),
            "G_FCOPYSIGN with another sign format": (drop("G_FCOPYSIGN", lambda f: (f["dst"], f.get("src")) != ("f64", "f32")), "('f64', 'f32', 2)"),
            "G_FCOPYSIGN without the ambiguous sign": (drop("G_FCOPYSIGN", lambda f: f.get("src") != "s16"), "wrong operand"),
            "excluded memory opcode": (lambda d: forms(d, "G_FPEXTLOAD")[0].update(status="version-inapplicable"), "needs an action, or evidence"),
            "capture with another answer": (lambda d: d["captures"]["answers"].update(G_FADD_f32_x1="fssssssss"), "gfx600 answers fails"),
            "capture without a form": (lambda d: d["captures"]["answers"].pop("G_FADD_f32_x1"), "other subtargets or forms"),
            "source difference without a reason": (lambda d: next(r for r in d["captures"]["compiler"]["sources"].values() if not r["same"]).pop("difference"), "a difference without a reason"),
            "wrong theorem line": (lambda d: d.update(assets=d["assets"].replace("RoundTheory.lean:479", "RoundTheory.lean:480")), "does not declare"),
            "theorem without an audit": (lambda d: d["arith-build"]["audit"]["declarations"].pop("RjArith.Float.Format.IsIeee.decode_encode"), "no audit"),
            "missing acceptance ID": (lambda d: d["ledger"]["items"].pop("29B07"), "the IDs differ"),
            "PASS without evidence": (case("29A01", "f32", status="PASS", evidence=[]), "PASS needs evidence"),
            "evidence that does not exist": (case("29A01", "f32", status="PASS", evidence=["test_float_inventory.Freeze.test_nothing"]), "does not exist"),
            "waiting without an owner": (case("29G05", "reuse", status="WAITS FOR 2.8", closes=None), "needs the stage that closes it"),
            "marker without an owner": (lambda d: d["ledger"]["waits"][0].update(closes=""), "the stage that closes it")}
        self.assertGreater(len(changes), 25)
        for name, (change, text) in changes.items():
            with self.subTest(name):
                found = self.problems(change)
                self.assertTrue(any(text in x for x in found), found[:5])

    def fails(self, check, document, change, text):
        """One check of freeze.py rejects the changed document."""
        doc = copy.deepcopy(documents()[document])
        change(doc)
        found = list(check(doc))
        self.assertTrue(any(text in x for x in found), found[:5])

    def test_each_part_of_the_environment_is_necessary(self):
        """29G03: without a value, a use, a mode pair or an open point the freeze fails."""
        doc = documents()["forms"]
        for name, entry in doc["environmentValues"].items():
            for value in entry["values"]:
                with self.subTest(name, value=value):
                    self.fails(freeze.check_forms, "forms", lambda d: d["environmentValues"][name]["values"].pop(value), "environmentValues")
        for op, entry in doc["opcodes"].items():
            for part in ("rounding", "input", "output", "ieee"):
                with self.subTest(op, part=part):
                    self.fails(lambda d: freeze.check_environment(op, d["opcodes"][op], d), "forms", lambda d: d["opcodes"][op]["environment"].pop(part),
                               "the environment is not complete")
            for pair in entry["environment"]["modes"]:
                with self.subTest(op, pair=pair):
                    self.fails(lambda d: freeze.check_environment(op, d["opcodes"][op], d), "forms",
                               lambda d: d["opcodes"][op]["environment"]["modes"].pop(pair), "the denormal modes")
        # The extension from bf16 to f32 reads the base pair and writes with the f32 pair.
        self.assertEqual(doc["opcodes"]["G_FPEXT"]["environment"]["modes"]["f32<-bf16"], {"input": "base", "output": "float"})
        for k, point in enumerate(doc["openPoints"]):
            with self.subTest(point["id"]):
                self.fails(freeze.check_forms, "forms", lambda d: d["openPoints"].pop(k), "the open points differ")

    def test_each_case_of_the_assignment_is_necessary(self):
        items = documents()["ledger"]["items"]
        self.assertEqual(list(freeze.REQUIRED), list(items))
        for name, cases in freeze.REQUIRED.items():
            self.assertTrue(cases, name)
            for case in cases:
                with self.subTest(name, case=case):
                    self.fails(freeze.check_ledger, "ledger", lambda d: d["items"][name]["cases"].pop(case), f"{name}.{case}: this case")


class Compiler(unittest.TestCase):
    """The frozen forms against a real AMDGPU compiler."""
    @classmethod
    def setUpClass(cls):
        cls.llc = need(compiler(), "the compiler of docs/phase29/captures.json (GMIR_TEST_FLOAT_LLC)")
        cls.doc = documents()["forms"]
        cls.rows = list(fc.forms(cls.doc))

    def test_mandatory_programs(self):
        """Every mandatory shape has a typed production program with all result lanes observable."""
        from float_verdicts import graph_of, illegal, run_lean
        from region_float import FPProgram
        from region_float_memory import pair_of

        cases = {n: fc.with_registers(op, f) for n, op, f in self.rows if f["status"] == "mandatory"}
        self.assertEqual(len(cases), 822)
        self.assertIsNone(illegal(fx.module(cases)))
        definitions = ["import GMIR", "open GMIR"]
        for name, body in cases.items():
            if name.startswith(("G_FPEXTLOAD_", "G_FPTRUNCSTORE_")):
                text = fx.module({name: body})
                program = pair_of((text, text), name)[0][0]
            else:
                program = FPProgram(graph_of(name, body))
            self.assertTrue(program.blocks[0][0], name)
            definitions.append(f"def {name} : {type(program).__name__} := {program.lean()}")
        run_lean(self, text="\n".join(definitions))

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

    def test_a_lost_flag_in_the_pass_log(self):
        """29G02: a snapshot that lost one flag of an operation is not the program that the compiler printed."""
        body = {op: rejects.add(" ".join([*rejects.FLAGS, op])) for op in ("G_FADD", "G_FMUL")}
        text = snapshot(body, "").replace("  bb.0:\n", "  bb.0:\n    liveins: $vgpr0, $vgpr1\n\n")
        before, after, log = fc.pass_log(self.llc, text, "amdgpu-prelegalizer-combiner")
        for op in body:
            def status(a, b):
                return region_capture.pair_check(a, b, log, op, passes=["amdgpu-prelegalizer-combiner"])
            self.assertEqual(status(before, after)["status"], "pass")
            for flag in rejects.FLAGS:
                with self.subTest(op, flag=flag):
                    lost = [re.sub(rf"\b{flag} (?=[a-z ]*{op}\b)", "", x) for x in (before, after)]
                    self.assertTrue(lost[0] != before and lost[1] != after)
                    for texts in ((lost[0], after), (before, lost[1])):
                        found = status(*texts)
                        self.assertEqual((found["status"], found["checks"]["reason"]), ("fail", "snapshot differs from its dump frame"))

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


def bits(kind, x):
    return int.from_bytes(struct.pack(">" + kind, x), "big")


def number(kind, x):
    return struct.unpack(">" + kind, x.to_bytes(struct.calcsize(kind), "big"))[0]


class Reference(unittest.TestCase):
    """29G04: tests/float_reference.py against the host processor, and the frozen numbers against the reference."""
    HOST = {"f16": "e", "f32": "f", "f64": "d"}

    def test_independence(self):
        tree = ast.parse(Path(ref.__file__).read_text())
        names = {a.name for n in ast.walk(tree) if isinstance(n, ast.Import) for a in n.names} | {n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom)}
        self.assertEqual(names, {"fractions", "math"})
        users = [p for d in ("integration", "region-core/python") for p in (fx.ROOT / d).rglob("*.py") if "float_reference" in p.read_text()]
        self.assertEqual(users, [])

    def expect(self, fmt, x):
        """The host result in the format, rounded once more. That is exact for one operation, because f64 has enough bits."""
        kind = self.HOST[fmt]
        if math.isnan(x):
            return ref.NAN
        try:
            return bits(kind, x)
        except OverflowError:
            return ref.infinity(fmt, x < 0)

    def test_host_arithmetic(self):
        from float_arith_cases import arithmetic_cases, comparison_cases, roots
        for fmt, kind in self.HOST.items():
            for purpose, (op, a, b, expected) in arithmetic_cases(fmt).items():
                x, y = number(kind, a), number(kind, b)
                want = ref.NAN if expected is None else expected
                if op != "div" or y:
                    run = {"add": float.__add__, "sub": float.__sub__, "mul": float.__mul__, "div": float.__truediv__}[op]
                    self.assertEqual(self.expect(fmt, run(x, y)), want, purpose)
                self.assertEqual(ref.FUNCTIONS[op](fmt, a, b), want, purpose)
            for purpose, (x, expected) in roots(fmt).items():
                if expected is not None:
                    self.assertEqual(self.expect(fmt, math.sqrt(number(kind, x))), expected, purpose)
                self.assertEqual(ref.sqrt(fmt, x), ref.NAN if expected is None else expected, purpose)
            for a, b, bit in comparison_cases(fmt).values():
                self.assertEqual([ref.compare(fmt, p, a, b) for p in ("olt", "oeq", "ogt", "uno")],
                                 [bit == 4, bit == 1, bit == 2, bit == 8])

    def test_host_conversions(self):
        # Exact widening of the least half and an odd tie on narrowing.
        self.assertEqual(ref.convert("f16", "f32", 1), bits("f", 2.0 ** -24))
        self.assertEqual(ref.convert("f32", "f16", 0x3f803000), bits("e", 1 + 3 * 2.0 ** -11))
        self.assertEqual(ref.convert("f64", "f32", 0x3ff0000010000000), bits("f", 1.0))
        self.assertEqual(ref.convert("f64", "f16", 0x40effe0000000000), 0x7c00)
        self.assertEqual(ref.convert("f32", "f64", 0x80000000), bits("d", -0.0))
        self.assertEqual(ref.from_int(False, 64, "f64", 2 ** 53 + 1), bits("d", 2.0 ** 53))
        self.assertEqual(ref.to_int(True, 32, "f64", bits("d", -1.75)), 0xffffffff)
        self.assertIsNone(ref.to_int(True, 32, "f64", bits("d", 2.0 ** 31)))

    def test_bfloat_is_the_upper_half_of_binary32(self):
        # The least subnormal has exponent -133. Extension preserves its magnitude.
        self.assertEqual(ref.decode("bf16", 1), ref.decode("f32", 0x10000))
        self.assertEqual(ref.decode("bf16", 0xff81), (ref.NAN, True, None))
        self.assertEqual(ref.decode("bf16", 0x8000), ("num", True, 0))

    def test_host_fma(self):
        # The exact residual of (1+u)(1-u)-1 is -u².
        u = 2.0 ** -52
        self.assertEqual(math.fma(1 + u, 1 - u, -1), -u * u)
        self.assertEqual(ref.fma("f64", bits("d", 1 + u), bits("d", 1 - u), bits("d", -1)), bits("d", -u * u))
        self.assertEqual(ref.fma("f64", 0x7fefffffffffffff, bits("d", 2.0), 0), 0x7ff0000000000000)

    def test_exact_finite_ledger(self):
        """29D10. Evaluate the named finite examples in the kernel against exact rationals."""
        from float_format import FORMATS
        from float_verdicts import run_lean
        proofs, covered = [], set()
        for case, name, args, expected in documents()["ledger"]["vectors"]:
            if name not in ("convert", "add", "sub", "mul", "div", "sqrt", "fma", "fmad"):
                continue
            fmt, *tail = args
            dst = tail.pop(0) if name == "convert" else None
            nums = [int(x, 16) for x in tail]
            if any(ref.decode(fmt, x)[0] != "num" for x in nums):
                continue
            result = ref.FUNCTIONS[name](fmt, *([dst] if dst else []), *nums)
            if result == ref.NAN:
                continue
            self.assertEqual(result, int(expected, 16), case)
            covered.add(name)
            f, values = FORMATS[fmt].lean, " ".join(map(str, nums))
            if dst:
                term = f"some (castValue {f} {FORMATS[dst].lean} {values})"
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

    def test_ledger_vectors(self):
        """29G04: each frozen number of the ledger, and the two double roundings of forms.json."""
        def read(x):
            return int(x, 16) if isinstance(x, str) and x.startswith("0x") else x
        rows = documents()["ledger"]["vectors"]
        for case, name, args, want in rows:
            got = ref.FUNCTIONS[name](*map(read, args))
            self.assertEqual((type(got), got), (type(read(want)), read(want)), (case, name, args))
        self.assertGreaterEqual(len(rows), 100)
        points = {p["id"]: p for p in documents()["forms"]["openPoints"]}
        narrow, extend = points["bf16-narrow"], points["flush-widened"]["extension"]
        c = narrow["conversion"]
        self.assertEqual(ref.convert(c["from"], c["to"], read(c["operand"])), read(c["once"]))
        self.assertEqual(ref.convert(c["through"], c["to"], ref.convert(c["from"], c["through"], read(c["operand"]))), read(c["twice"]))
        c = narrow["integer"]
        self.assertEqual(ref.from_int(c["signed"], c["bits"], c["to"], c["operand"]), read(c["once"]))
        self.assertEqual(ref.convert(c["through"], c["to"], ref.from_int(c["signed"], c["bits"], c["through"], c["operand"])), read(c["twice"]))
        self.assertEqual(ref.convert(extend["from"], extend["to"], read(extend["operand"])), read(extend["lowering"]))
        points = {k: p["case"] for k, p in points.items() if "case" in p}
        self.assertEqual(set(points), {"bf16-fused", "fused-f16-widened"})
        for c in points.values():
            xs = [read(x) for x in c["operands"]]
            wide = ref.fma("f32", *(ref.convert(c["format"], "f32", x) for x in xs))
            self.assertEqual((ref.fma(c["format"], *xs), ref.convert("f32", c["format"], wide)), (read(c["once"]), read(c["throughF32"])))


    def test_exchanged_and_negated_predicates(self):
        """29B02: exchanged operands need the swapped predicate, and a negated result needs the inverse predicate."""
        less = {"lt": "gt", "gt": "lt", "le": "ge", "ge": "le"}
        negated = {"eq": "ne", "ne": "eq", "lt": "ge", "ge": "lt", "gt": "le", "le": "gt"}
        plain = {"true": "false", "false": "true", "ord": "uno", "uno": "ord"}
        names = [*plain, *(k + r for k in "ou" for r in negated)]
        self.assertEqual(len(names), 16)
        from float_arith_cases import comparison_cases
        for p in names:
            swapped = p if p in plain else p[0] + less.get(p[1:], p[1:])
            inverse = plain.get(p) or ("u" if p[0] == "o" else "o") + negated[p[1:]]
            for a, b, bit in comparison_cases("f32").values():
                result = ref.compare("f32", p, a, b)
                self.assertEqual(ref.compare("f32", swapped, b, a), result, p)
                self.assertEqual(ref.compare("f32", inverse, a, b), not result, p)


def snapshot(bodies, attributes):
    """A snapshot of the functions. `attributes` goes to the IR functions, and None removes the IR functions."""
    text = fx.module({n: fx.number(["bb.0:", *b, "S_ENDPGM 0, implicit $vgpr0"]) for n, b in bodies.items()}, legalized=False)
    if attributes is None:
        return re.sub(r"  define void @\w+\(\) #0 \{\n    unreachable\n  \}\n", "", text)
    return text.replace("attributes #0 = { ", f"attributes #0 = {{ {attributes} ") if attributes else text


def dump(body, position):
    """The machine code of the function `f` as the pass manager prints it."""
    return (f"# *** IR Dump {position} Combiner ({fx.PASS}) ***:\n# Machine code for function f: IsSSA, TracksLiveness\n\n"
            + "\n".join(body) + "\n\n# End machine code for function f.\n\n")


@fx.real_library_check
class Rejected(unittest.TestCase):
    """29G02: `gmir diff` for functions whose floating-point meaning is not in the MIR."""
    @classmethod
    def setUpClass(cls):
        groups = {}
        for name, (old, new, a, b, _) in rejects.REJECT.items():
            groups.setdefault((a, b), {})[name] = old, new
        for name, (old, new) in rejects.FLAG_ONLY.items():
            groups.setdefault(("", ""), {}).update({name: (old, new), name + "_added": (new, old)})
        with tempfile.TemporaryDirectory() as tmp:
            parts = each(lambda x: cls.answers(Path(tmp, str(x[0])), *x[1]), enumerate(groups.items()))
        cls.rows = {k: v for part in parts for k, v in part.items()}

    @staticmethod
    def answers(folder, attributes, pairs):
        folder.mkdir()
        for k, side in enumerate(("old", "new")):
            (folder / f"{side}.mir").write_text(snapshot({n: p[k] for n, p in pairs.items()}, attributes[k]))
        run = subprocess.run([str(BIN), "diff", str(folder / "old.mir"), str(folder / "new.mir"), "--forward", "--output", str(folder / "out")],
                             capture_output=True, text=True, timeout=fx.COMMAND_LIMIT)
        report = folder / "out/report.json"
        if not report.exists():
            raise AssertionError(f"gmir diff, exit code {run.returncode}: {run.stderr[-2000:]}")
        return json.loads(report.read_text())["functions"]

    def test_no_verdict(self):
        """A stage that models these operations must keep each pair without a verdict."""
        self.assertLessEqual(set(rejects.REJECT), set(self.rows))
        for name in rejects.REJECT:
            with self.subTest(name):
                self.assertIn(self.rows[name]["status"], ("UNSUPPORTED", "UNKNOWN"))
                self.assertTrue(self.rows[name].get("reason"))

    def test_a_capture_that_lost_a_flag(self):
        """29G02: the pass log has the original MI. A snapshot of the same side without one of its flags gets no answer."""
        old, new = (rejects.add(" ".join([*rejects.FLAGS, op])) for op in ("G_FADD", "G_FMUL"))
        body = {side: fx.number(["bb.0:", *b, "S_ENDPGM 0, implicit $vgpr0"]) for side, b in (("before", old), ("after", new))}
        log = dump(body["before"], "Before") + dump(body["after"], "After")

        def answer(item):
            folder, texts = item
            source = fx.offline(folder / "in", dict(base=dict(texts, log=log)))
            run = subprocess.run([str(BIN), "offline", str(source), "--output", str(folder / "out")], capture_output=True, text=True,
                                 timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 0, run.stderr[-2000:])
            return json.loads((folder / "out/report.json").read_text())["runs"][0]
        sides = {"before": snapshot({"f": old}, ""), "after": snapshot({"f": new}, "")}
        with tempfile.TemporaryDirectory() as tmp:
            jobs = {("complete", ""): sides}
            for side, text in sides.items():
                for flag in rejects.FLAGS:
                    lost = text.replace(f" {flag} ", " ")
                    self.assertNotEqual(lost, text)
                    jobs[side, flag] = {**sides, side: lost}
            found = dict(zip(jobs, each(answer, [(Path(tmp, "-".join(k)), v) for k, v in jobs.items()])))
        row = found.pop(("complete", ""))["functions"]["f"]
        self.assertEqual(row["pairCheck"], "pass")
        self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN", "REFUTED"))
        for key, run in found.items():
            with self.subTest(key):
                self.assertEqual((run["status"], run["reason"], run["functions"]), ("PAIR_UNVERIFIED", "snapshot differs from its dump frame", {}))

    def test_evidence_that_lost_a_flag(self):
        """29G02: strict replay reads the flags from the snapshot again. A graph, or a snapshot, that lost one is rejected."""
        flags = rejects.FLAGS
        old, new = (rejects.add(" ".join([*flags, op])) for op in ("G_FADD", "G_FMUL"))
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            row = self.answers(top / "pair", ("", ""), {"f": (old, new)})["f"]
            self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN", "REFUTED"))

            def changed(name, change=None):
                shutil.copytree(top / "pair/out", top / name)
                path, = (top / name / "evidence").iterdir()
                if change:
                    change(path)
                    reseal(path)
                return path

            def replay(path):
                run = subprocess.run([str(BIN), "replay", "--evidence", str(path), "--strict"], capture_output=True, text=True,
                                     timeout=fx.COMMAND_LIMIT)
                return run.returncode, run.stdout + run.stderr
            code, text = replay(changed("complete"))
            self.assertEqual((code, '"ACCEPTED"' in text), (0, True), text[-2000:])

            def graph(side, flag):
                # The importer writes each flag as instructions (integration/float_flags.py). The change removes the part of one flag.
                bit = dict(nnan=3, ninf=516).get(flag, 0)
                part = "519" if bit else "FP_FLIP" if flag == "nsz" else "FP_HOLE"

                def drop(doc):
                    row = next(x for x in doc["instrs"] if part in x["opKey"])
                    before = row["opKey"]
                    if flag == "nsz":
                        row.update(opKey="COPY", valueIdentity="structural", effects=None)
                    elif bit:
                        row["opKey"] = before.replace(part, str(519 - bit))
                    else:
                        # The last part of the key is the list of the flags.
                        *head, given = before.split(":")
                        row["opKey"] = ":".join([*head, ",".join(f for f in given.split(",") if f != flag)])
                    self.assertNotEqual(row["opKey"], before)
                return lambda path: edit(path, f"graph.{side}.json", drop)

            def stored(side, flag):
                def change(path):
                    name = "base.before" if side == "old" else "base.after"
                    root = path.parents[1]
                    data = (root / "snapshots" / loads((path / "capture.json").read_bytes())["snapshots"][name]["sha256"]).read_text()
                    lost = data.replace(f" {flag} ", " ")
                    self.assertNotEqual(lost, data)
                    sha = region_capture.store(root, lost.encode())
                    edit(path, "capture.json", lambda d: d["snapshots"][name].update(sha256=sha))
                return change
            for side in ("old", "new"):
                for k, flag in enumerate(flags):
                    for kind, change in (("graph", graph), ("snapshot", stored)):
                        with self.subTest(kind, side=side, flag=flag):
                            path = changed(f"{kind}-{side}-{k}", change(side, flag))
                            with self.assertRaisesRegex(proof.Rejected, rf"graph\.{side}\.json"):
                                region_replay.strict(path)
                            if k == 0:                    # The command does the same.
                                code, text = replay(path)
                                self.assertNotEqual(code, 0, text)
                                self.assertIn(f"graph.{side}.json", text)

    def test_a_flag_is_a_change(self):
        for name in rejects.FLAG_ONLY:
            for row in (name, name + "_added"):
                with self.subTest(row):
                    self.assertIn(self.rows[row]["status"], ("PROVED", "REFUTED", "UNSUPPORTED", "UNKNOWN"))


if __name__ == "__main__":
    unittest.main()
