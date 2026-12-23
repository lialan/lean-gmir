"""The frozen scope of Phase 2.9 (29G01 to 29G05): documents, compiler captures, the independent reference and rejections."""
import ast
from concurrent.futures import ThreadPoolExecutor
import copy
import functools
import importlib.util
import json
import math
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import tempfile
import unittest

import float_captures as fc
import float_reference as ref
import float_reject_cases as rejects
import region_fixtures as fx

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


def compiler():
    """The compiler of the captures: GMIR_FLOAT_LLC, or LLC if it is the same program."""
    want = documents()["captures"]["llcSha256"]
    for name in filter(None, (os.environ.get("GMIR_FLOAT_LLC"), fx.LLC)):
        if Path(name).is_file() and (name == os.environ.get("GMIR_FLOAT_LLC") or fc.identity(name) == want):
            return name
    return None


@unittest.skipUnless((LLVM / ".git").exists() and (ARITH / ".git").exists(), "needs the checkouts of LLVM and lean-rj-arith")
class Freeze(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repos = freeze.Repo(LLVM, freeze.LLVM), freeze.Repo(ARITH, freeze.ARITH), freeze.Repo(fx.ROOT, freeze.BASE)

    def problems(self, change=None):
        docs = documents()
        if change:
            docs = copy.deepcopy(docs)
            change(docs)
        return freeze.problems(docs, *self.repos)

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
            "mandatory form that no subtarget completes": (lambda d: next(f for f in forms(d, "G_FDIV") if f["dst"] == "bf16").update(status="mandatory"), "does not agree with the ends"),
            "excluded memory opcode": (lambda d: forms(d, "G_FPEXTLOAD")[0].update(status="version-inapplicable"), "needs an action, or evidence"),
            "capture with another answer": (lambda d: d["captures"]["answers"].update(G_FADD_f32_x1="fssssssss"), "gfx600 answers fails"),
            "capture without a form": (lambda d: d["captures"]["answers"].pop("G_FADD_f32_x1"), "other subtargets or forms"),
            "source difference without a reason": (lambda d: next(r for r in d["captures"]["compiler"]["sources"].values() if not r["same"]).pop("difference"), "a difference without a reason"),
            "wrong theorem line": (lambda d: d.update(assets=d["assets"].replace("RoundTheory.lean:479", "RoundTheory.lean:480")), "does not declare"),
            "theorem without an audit": (lambda d: d["arith-build"]["audit"]["declarations"].pop("RjArith.Float.Format.IsIeee.decode_encode"), "no audit"),
            "missing acceptance ID": (lambda d: d["ledger"]["items"].pop("29B07"), "the IDs differ"),
            "PASS without evidence": (case("29A01", "f32", status="PASS"), "PASS needs evidence"),
            "evidence that does not exist": (case("29A01", "f32", status="PASS", evidence=["test_float_inventory.Freeze.test_nothing"]), "does not exist"),
            "waiting without an owner": (case("29G05", "reuse", closes=None), "needs the stage that closes it"),
            "marker without an owner": (lambda d: d["ledger"]["waits"][0].update(closes=""), "the stage that closes it")}
        self.assertGreater(len(changes), 20)
        with ThreadPoolExecutor(8) as pool:
            found = dict(zip(changes, pool.map(lambda c: self.problems(c[0]), changes.values())))
        for name, (_, text) in changes.items():
            with self.subTest(name):
                self.assertTrue(any(text in x for x in found[name]), found[name][:5])


@unittest.skipUnless(compiler(), "needs the compiler of docs/phase29/captures.json (GMIR_FLOAT_LLC)")
class Compiler(unittest.TestCase):
    """The frozen forms against a real AMDGPU compiler."""
    @classmethod
    def setUpClass(cls):
        cls.llc, cls.doc = compiler(), documents()["forms"]
        cls.rows = list(fc.forms(cls.doc))

    def test_legalizer(self):
        """29G03: the end of each concrete form on nine subtargets, and the recorded answers."""
        seen = fc.observe(self.llc, self.doc)
        self.assertEqual(fc.differences(self.doc, seen), [])
        self.assertEqual(fc.compact(seen), documents()["captures"]["answers"])
        self.assertEqual(len(seen), 782)

    def test_verifier(self):
        """The machine verifier accepts each form before the legalizer."""
        self.assertEqual({n: x for n, x in fc.verified(self.llc, self.rows).items() if x}, {})

    def test_modes(self):
        self.assertEqual(fc.moded(self.llc), [m[4] for m in fc.MODES])

    def test_translator(self):
        """29G02: the IR translator prints the format of each operand."""
        found = fc.translated(self.llc, self.rows)
        self.assertEqual({op for n, op, _ in self.rows if n not in found}, fc.NO_IR | {"G_FCMP"})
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

    def operands(self, fmt, rng, count):
        e, m = ref.FORMATS[fmt]
        edges = [0, 1, (1 << m) - 1, 1 << m, ref.infinity(fmt) - 1, ref.infinity(fmt), ref.infinity(fmt) + 1, (1 << e - 1) - 1 << m]
        edges += [x | 1 << e + m for x in edges]
        near = [((1 << e - 1) - 1 << m) + rng.randrange(-(4 << m), 4 << m) for _ in range(count)]
        return edges + near + [rng.randrange(1 << ref.width(fmt)) for _ in range(count)]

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
        rng = random.Random(29)
        host = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b}
        for fmt, kind in self.HOST.items():
            xs = self.operands(fmt, rng, 60)
            for a in xs:
                x = number(kind, a)
                if not math.isnan(x) and not x < 0:
                    self.assertEqual(ref.sqrt(fmt, a), self.expect(fmt, math.sqrt(x)), (fmt, hex(a)))
                for b in rng.sample(xs, 40):
                    y = number(kind, b)
                    for name, f in host.items():
                        self.assertEqual(ref.FUNCTIONS[name](fmt, a, b), self.expect(fmt, f(x, y)), (fmt, name, hex(a), hex(b)))
                    if y:
                        self.assertEqual(ref.div(fmt, a, b), self.expect(fmt, x / y), (fmt, "div", hex(a), hex(b)))
                    self.assertEqual([ref.compare(fmt, p, a, b) for p in ("olt", "oeq", "ogt", "une")], [x < y, x == y, x > y, x != y])

    def test_host_conversions(self):
        rng = random.Random(30)
        for src, dst in (("f64", "f32"), ("f64", "f16"), ("f32", "f16"), ("f16", "f32"), ("f32", "f64")):
            for a in self.operands(src, rng, 400):
                self.assertEqual(ref.convert(src, dst, a), self.expect(dst, number(self.HOST[src], a)), (src, dst, hex(a)))
        for n in [0, 1, 2 ** 53 + 1, 2 ** 63, 2 ** 64 - 1, *(rng.randrange(2 ** 64) for _ in range(200))]:
            self.assertEqual(ref.from_int(False, 64, "f64", n), bits("d", float(n)))
        for a in self.operands("f64", rng, 200):
            x = number("d", a)
            want = int(x) % 2 ** 32 if math.isfinite(x) and -2 ** 31 <= int(x) < 2 ** 31 else None
            self.assertEqual(ref.to_int(True, 32, "f64", a), want, hex(a))

    def test_bfloat_is_the_upper_half_of_binary32(self):
        for a in range(1 << 16):
            self.assertEqual(ref.decode("bf16", a), ref.decode("f32", a << 16))

    @unittest.skipUnless(hasattr(math, "fma"), "needs math.fma (Python 3.13)")
    def test_host_fma(self):
        rng = random.Random(31)
        xs = [a for a in self.operands("f64", rng, 60) if math.isfinite(number("d", a))]
        for _ in range(3000):
            a, b, c = rng.choices(xs, k=3)
            try:
                want = bits("d", math.fma(number("d", a), number("d", b), number("d", c)))
            except OverflowError:
                self.assertEqual(ref.fma("f64", a, b, c) & ~(1 << 63), ref.infinity("f64"))
                continue
            self.assertEqual(ref.fma("f64", a, b, c), want, (hex(a), hex(b), hex(c)))

    def test_ledger_vectors(self):
        """29G04: each frozen number of the ledger, and the two double roundings of forms.json."""
        def read(x):
            return int(x, 16) if isinstance(x, str) and x.startswith("0x") else x
        rows = documents()["ledger"]["vectors"]
        for case, name, args, want in rows:
            got = ref.FUNCTIONS[name](*map(read, args))
            self.assertEqual((type(got), got), (type(read(want)), read(want)), (case, name, args))
        self.assertGreaterEqual(len(rows), 100)
        points = {p["id"]: p["case"] for p in documents()["forms"]["openPoints"] if "case" in p}
        self.assertEqual(set(points), {"bf16-fused", "fused-f16-widened"})
        for c in points.values():
            xs = [read(x) for x in c["operands"]]
            wide = ref.fma("f32", *(ref.convert(c["format"], "f32", x) for x in xs))
            self.assertEqual((ref.fma(c["format"], *xs), ref.convert("f32", c["format"], wide)), (read(c["once"]), read(c["throughF32"])))


def snapshot(bodies, attributes):
    """A snapshot of the functions. `attributes` goes to the IR functions, and None removes the IR functions."""
    text = fx.module({n: fx.number(["bb.0:", *b, "S_ENDPGM 0, implicit $vgpr0"]) for n, b in bodies.items()}, legalized=False)
    if attributes is None:
        return re.sub(r"  define void @\w+\(\) #0 \{\n    unreachable\n  \}\n", "", text)
    return text.replace("attributes #0 = { ", f"attributes #0 = {{ {attributes} ") if attributes else text


class Rejected(unittest.TestCase):
    """29G02: `gmir diff` for functions whose floating-point meaning is not in the MIR."""
    @classmethod
    def setUpClass(cls):
        groups = {}
        for name, (old, new, a, b, _) in rejects.REJECT.items():
            groups.setdefault((a, b), {})[name] = old, new
        for name, (old, new) in rejects.FLAG_ONLY.items():
            groups.setdefault(("", ""), {}).update({name: (old, new), name + "_added": (new, old)})
        with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(4) as pool:
            parts = list(pool.map(lambda x: cls.answers(Path(tmp, str(x[0])), *x[1]), enumerate(groups.items())))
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

    def test_a_flag_is_a_change(self):
        for name in rejects.FLAG_ONLY:
            for row in (name, name + "_added"):
                with self.subTest(row):
                    self.assertIn(self.rows[row]["status"], ("PROVED", "REFUTED", "UNSUPPORTED", "UNKNOWN"))


if __name__ == "__main__":
    unittest.main()
