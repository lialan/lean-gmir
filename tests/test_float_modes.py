"""Rounding, denormal modes and the floating-point environment in the function pipeline (Phase 2.9, 29A09 to 29A12).

`Semantics` uses Python only. `Compiler` reads the output of the pinned llc. `Lean` runs
tests/RegionFloatMode.lean and compares the Python results with the Lean definitions. `Production` runs `gmir diff` and
strict replay on each pair of mode_cases.py. A method `test_29aNN` has the acceptance ID 29ANN.
"""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
import unittest.mock

import region_fixtures as fx
import float_cases
import float_model
import mode_cases
import native_report
from float_verdicts import run_legal, unanswered
from float_format import FORMATS
from mode_cases import LIMITS, limited, moded
from slots import each, slot
from test_flags import AXIOMS, environment, gmir, replay
from test_float_inventory import compiler, need

PROVED, REFUTED = "PROVED", "REFUTED"
CASES = mode_cases.build()
SHARDS = 4


def texts(cases):
    """The two snapshots of some pairs of `CASES`."""
    return [moded({n: (CASES[n][k], CASES[n][1]) for n in cases}) for k in (2, 3)]


class Semantics(unittest.TestCase):
    """The Python tables against float_model.py, which has the text of LangRef.md and no code of the product."""

    def test_the_path_of_canonicalize(self):
        """The lowered path can produce +0 from a negative bf16 subnormal with a sign-preserving input flush."""
        t = float_model.target_for("positivezero|preservesign")
        self.assertEqual(float_model.canonical_path(0x8001, float_model.Target()), {0x8001})
        self.assertEqual(float_model.canonicalize("bf16", 0x8001, t), [0x8000])
        self.assertIn(0, float_model.canonical_path(0x8001, t))

    def test_the_expected_verdicts(self):
        for name, (_, attribute, old, new, want) in CASES.items():
            state = {"$vgpr0": mode_cases.live_in(name)} if "COPY $" in "".join(old) else {}
            if want in (PROVED, REFUTED):
                target = float_model.target_for(attribute)
                self.assertEqual(float_model.allows(old, new, state, target), want == PROVED, name)
                if name.startswith("pair_"):
                    lowered = target._replace(widened=True)
                    self.assertEqual(float_model.allows(old, new, state, lowered), want == PROVED, name)
                    if name.startswith("pair_f64_bf16"):
                        self.assertEqual(float_model.allows(old, new, state, lowered._replace(stepped=True)), want == PROVED, name)
            elif name.startswith("pair_") and name.endswith("_open"):
                direct = float_model.target_for(attribute)
                self.assertNotEqual(float_model.allows(old, new, state, direct),
                                    float_model.allows(old, new, state, direct._replace(widened=True)), name)

    def test_the_cases_are_complete(self):
        """29A10: each pair of formats with one mode for all formats, without f32 and with f32 only. Each has both verdicts."""
        found = {(n, c[4]) for n, c in CASES.items() if n.startswith("pair_")}
        for a, b in mode_cases.PAIRS:
            for key in mode_cases.SPLITS:
                self.assertLessEqual({(f"pair_{a}_{b}_{key}", PROVED), (f"pair_{a}_{b}_{key}_wrong", REFUTED)}, found)
        # The answer depends on `flush-widened` only for these conversions. Between bf16 and f32 the mode of the operand decides, from
        # bf16 to f64 the difference between the modes of bf16 and f32, and from f64 to bf16 an output flush of f32 without one of
        # bf16 or an input flush of f32. The cases `via_*` have each other mode. From f64 to f16 only the sign of a zero is open.
        self.assertEqual({n for n, want in found if want is None}, {f"pair_{pair}_{key}_open" for pair, keys in (
            ("bf16_f32", ("all", "base", "plus")), ("f32_bf16", ("all", "single", "plus")), ("bf16_f64", ("base", "single")),
            ("f64_bf16", ("all", "single", "plus")), ("f64_f16", ("plus",)))
            for key in keys})
        rows = json.loads((fx.ROOT / "tests/data/float-ledger.json").read_text())["items"]
        want = {f"{i}.{k}" for i in ("29A09", "29A10") for k in rows[i]["cases"]} | {"29A11.changed", "29A12.dynamic"}
        self.assertEqual({x for ids, *_ in CASES.values() for x in ids}, want)
        # 29A10: the values that the ledger names, with both signs.
        self.assertEqual([x & 0x7fff for x in mode_cases.HALF_EDGE[::2]], [1, 0x3ff, 0x400])


class Compiler(unittest.TestCase):
    """The printed form of the pinned llc, so the reader and `moded` agree with real input."""

    def test_the_lowering(self):
        """The reading `widened` (`float_env.site_modes`): the floating-point instructions of each conversion after the legalizer."""
        llc = need(compiler(), "the compiler of tests/data/float-captures.json")
        words = {v: k for k, v in float_model.WORDS.items()}
        # From f64 to bf16 the f32 value goes back to f64. G_FCMP and G_FABS are the two comparisons with the operand.
        want = {("bf16", "f32"): [], ("bf16", "f64"): ["G_FPEXT f32 f64"], ("f32", "bf16"): ["G_FCMP"], ("f64", "f16"): [],
                ("f64", "bf16"): ["G_FPTRUNC f64 f32", "G_FPEXT f32 f64", "G_FCMP", "G_FABS", "G_FABS", "G_FCMP", "G_FCMP"],
                ("f16", "f64"): ["G_FPEXT f16 f32", "G_FPEXT f32 f64"], ("f16", "f32"): ["G_FPEXT f16 f32"],
                ("f32", "f16"): ["G_FPTRUNC f32 f16"], ("f32", "f64"): ["G_FPEXT f32 f64"], ("f64", "f32"): ["G_FPTRUNC f64 f32"]}
        self.assertEqual(set(want), set(mode_cases.PAIRS))
        # The table of the paths in the document has the same rows.
        rows = re.findall(r"^\| `(\w+)` to `(\w+)` \| (None|`G_[^|]*`) \|", (fx.ROOT / "docs/families/floats.md").read_text(), re.M)
        self.assertEqual({(a, b): re.findall("`(.*?)`", ops) for a, b, ops in rows}, want)
        self.assertEqual(len(rows), len(want))
        ir = 'target triple = "amdgcn-amd-amdhsa"\n'
        for a, b in want:
            op = "fpext" if float_cases.WIDTH[a] < float_cases.WIDTH[b] else "fptrunc"
            ir += (f"define amdgpu_gfx void @{a}_{b}({words[a]} %x, ptr addrspace(1) %p) denormal_fpenv(float: ieee|preservesign) {{\n"
                   f"  %e = {op} {words[a]} %x to {words[b]}\n  store {words[b]} %e, ptr addrspace(1) %p\n  ret void\n}}\n")

        def lowered(cpu):
            with slot():
                run = subprocess.run([llc, "-global-isel", "-mcpu=" + cpu, "-stop-after=legalizer", "-o", "-", "-"], input=ir,
                                     capture_output=True, text=True, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 0, run.stderr[-2000:])
            found = {}
            for part in run.stdout.split("---\nname:")[1:]:
                rows = found[tuple(part.split()[0].split("_"))] = []
                for to, op, source in re.findall(r"_\((\w+)\) = (?:\w+ )*?(G_F(?!CONSTANT)\w+) (.*)", part):
                    src = re.search(r"\((\w+)\)", source)
                    rows.append(f"{op} {src[1]} {to}" if op in ("G_FPEXT", "G_FPTRUNC") else op)
            return found
        for cpu, found in zip(cpus := ("gfx900", "gfx950", "gfx1100", "gfx1250"), each(lowered, cpus), strict=True):
            with self.subTest(cpu):
                self.assertEqual(found, want)


class Lean(unittest.TestCase):
    def lean(self, *paths, text=None):
        with tempfile.TemporaryDirectory() as tmp, slot():
            if text is not None:
                paths = Path(tmp) / "Test.lean",
                paths[0].write_text(text)
            run = subprocess.run(["lake", "env", "lean", *map(str, paths)], cwd=fx.ROOT, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[:3000])
        return run.stdout

    def test_theorems(self):
        """29A09, 29A10 and 29A11: the theorems, and their axioms."""
        self.assertEqual(self.lean("tests/RegionFloatMode.lean").strip(), "11 theorems here, 25 in the library")

    def test_the_python_results_are_the_lean_results(self):
        rows = []
        names = {"ieee": ".ieee", "preservesign": ".preserveSign", "positivezero": ".positiveZero"}
        for a, b, x, modes, reading, n, want, stable in mode_cases.SITES.values():
            given = " ".join(names[m] for m in modes)
            formats = " ".join(FORMATS[t].lean for t in (a, b) if t)
            kind = "castIn" if b else "canonIn"
            result = f"some {stable}" if stable is not None else "none"
            rows.append(f"(FPOp.fixed (.{kind} {given} {formats}) {x} {n} == {result})")
            flags = ", ".join(str(r).lower() for r in reading)
            env = "⟨fun _ _ _ => false, fun _ => .none, " + flags + ", false, false, false, false, fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩"
            rows.append(f"({kind} {env} {given} {formats} {x} {n} == {want})")
        parts = [rows[k:k + 150] for k in range(0, len(rows), 150)]
        self.lean(text="import GMIR.FPProgram\nopen GMIR\nset_option maxRecDepth 100000\n" + "".join(
            f"example : ([{', '.join(p)}] : List Bool).all id = true := by decide +kernel\n" for p in parts))


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        parts = each(lambda k: run_legal(cls.root / str(k), texts(list(CASES)[k::SHARDS])), range(SHARDS))
        cls.enterClassContext(slot())
        cls.rows = {n: r for rows, _ in parts for n, r in rows.items()}
        cls.replays = {x["name"]: x for _, found in parts for x in found}

    def check(self, *names):
        """The verdict of `gmir diff`, its scope, its theorem, its axioms and the same verdict from strict replay."""
        self.assertTrue(names)
        for name in names:
            with self.subTest(name):
                want, row, again = CASES[name][4], self.rows[name], self.replays[name]
                if want not in (PROVED, REFUTED):
                    self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN"), row)
                    self.assertTrue(row["reason"], row)      # An open pair also names a reason.
                    unanswered(self, row, again)
                    continue
                self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]), ("ACCEPTED", want, want))
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])

    def of(self, item):
        """Each case of an item. Each part of the item with the kind P R has both verdicts."""
        rows = json.loads((fx.ROOT / "tests/data/float-ledger.json").read_text())["items"][item]["cases"]
        found = {k: [n for n, c in CASES.items() if f"{item}.{k}" in c[0]] for k in rows}
        for part, names in found.items():
            wants = {CASES[n][4] for n in names}
            for kind, want in (("P", PROVED), ("R", REFUTED)):
                if names and kind in rows[part]["kind"].split():
                    self.assertIn(want, wants, part)
        return sorted({n for names in found.values() for n in names})

    def test_a_counterexample_only_for_a_wrong_pair(self):
        """An open pair has no counterexample either, because one reading permits it."""
        self.check(*(n for n, c in CASES.items() if c[4] in (PROVED, REFUTED, None)))

    def test_no_wrong_verdict(self):
        self.assertEqual((set(self.rows), set(self.replays)), (set(CASES),) * 2)
        self.check(*CASES)

    def test_29a09(self):
        self.check(*self.of("29A09"))

    def test_29a10(self):
        self.check(*self.of("29A10"))


@fx.real_library_check
class RealCanonicalize(unittest.TestCase):
    """G_FCANONICALIZE of bf16 in the output of the pinned llc, with `gmir diff` and strict replay."""
    # Name: the attribute, the constant of the new side, the verdict. None: the result depends on the reading of the mode, so there is no
    # verdict. The old side returns canonicalize(0x8001).
    PAIRS = dict(review=("positivezero|preservesign", 0x0000, None), single=("float: preservesign", 0x8001, None),
                 same=(None, 0x8001, PROVED), other=(None, 0x0000, REFUTED))

    def module(self, new):
        ir = 'target triple = "amdgcn-amd-amdhsa"\n'
        for name, (attribute, value, _) in self.PAIRS.items():
            extra = f" denormal_fpenv({attribute})" if attribute else ""
            body = f"  ret i32 {value}\n" if new else (
                "  %c = call bfloat @llvm.canonicalize.bf16(bfloat 0xR8001)\n  %b = bitcast bfloat %c to i16\n"
                "  %z = zext i16 %b to i32\n  ret i32 %z\n")
            ir += f"define i32 @{name}(){extra} {{\n{body}}}\n"
        return ir

    def compile(self, ir, stop):
        llc = need(compiler(), "the compiler of tests/data/float-captures.json")
        with slot():
            run = subprocess.run([llc, "-global-isel", "-mcpu=gfx1100", "-O0", "-stop-after=" + stop, "-o", "-", "-"], input=ir,
                                 capture_output=True, text=True, timeout=fx.COMMAND_LIMIT)
        self.assertEqual(run.returncode, 0, run.stderr[-2000:])
        return run.stdout

    def test_canonicalize_of_bf16(self):
        old, new = self.module(False), self.module(True)
        # The path of the legalizer has the operation in f32 only.
        lowered = self.compile(old, "legalizer")
        texts = [self.compile(ir, "ir-translator") for ir in (old, new)]
        for text, ty in ((texts[0], "bf16"), (lowered, "f32")):
            actual = {part.split()[0]: re.findall(r"_\((\w+)\) = G_FCANONICALIZE", part)
                      for part in text.split("---\nname:")[1:]}
            self.assertEqual(actual, {name: [ty] for name in self.PAIRS})
        with tempfile.TemporaryDirectory() as tmp:
            with slot():
                rows, manifests = run_legal(Path(tmp) / "0", texts)
            replays = {x["name"]: x for x in manifests}
        self.assertEqual((set(rows), set(replays)), (set(self.PAIRS),) * 2)
        for name, (_, _, want) in self.PAIRS.items():
            row, again = rows[name], replays[name]
            with self.subTest(name):
                if want in (PROVED, REFUTED):
                    self.assertEqual((row["status"], again["status"], again["function"]["status"]), (want, "ACCEPTED", want), row)
                else:
                    self.assertEqual((row["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2)
                    self.assertFalse(again.get("function"))
                    self.assertTrue(row["reason"], row)


@fx.real_library_check
class Limits(unittest.TestCase):
    """Pairs without a function verdict: 29A11 with two environments, 29A12, and the statements of `gmir verify`."""
    NEGATED = ["bb.0:", "liveins: $vgpr0", "%0:_(i32) = COPY $vgpr0", "%1:_(f32) = G_BITCAST %0(i32)"]
    ADDED = [*NEGATED, "%2:_(f32) = G_FADD %1, %1", "$vgpr0 = COPY %2(f32)"]
    # This opcode has no meaning in each environment, so the two graphs are the same.
    SINE = [*NEGATED, "%2:_(f32) = G_FSIN %1", "$vgpr0 = COPY %2(f32)"]
    # `x + -0` is `x`, but not if the operation reads a subnormal `x` as zero.
    NEUTRAL = [*NEGATED, "%2:_(f32) = G_FCONSTANT float -0.0", "%3:_(f32) = G_FADD %1, %2", "$vgpr0 = COPY %3(f32)"]

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        fold = float_cases.live(float_cases.trip("f16"), float_cases.keep("f16"))
        # Name: (old body, old attribute), (new body, new attribute).
        cls.pairs = {
            "two_modes": ((fold[0], None), (fold[1], "preservesign")),
            "two_modes_single": ((fold[0], "preservesign"), (fold[1], "preservesign, float: ieee")),
            # Equal instructions. The status "no change" would hide the other environment.
            "equal_sine": ((cls.SINE, None), (cls.SINE, "preservesign")),
            "equal_addition": ((cls.ADDED, None), (cls.ADDED, "preservesign")),
            "equal_conversion": ((fold[0], None), (fold[0], "preservesign")),
        }
        for name, (_, _, line) in LIMITS.items():
            cls.pairs["removed_" + name] = (limited(line), None), (limited(), None)
            cls.pairs["kept_" + name] = (limited(line), None), (limited(line, twice=True), None)
        cls.pairs["neutral_flush"] = (cls.NEUTRAL, "preservesign"), ([*cls.NEGATED, "$vgpr0 = COPY %1(f32)"], "preservesign")
        cls.pairs["same_mode"] = (cls.ADDED, "preservesign"), (cls.ADDED, "preservesign")
        with slot():
            cls.rows, manifests = run_legal(cls.root / "0", [moded({n: p[k] for n, p in cls.pairs.items()}) for k in (0, 1)])
        cls.replays = {x["name"]: x for x in manifests}

    def refused(self, *names):
        for name in names:
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                self.assertEqual((row["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2)
                self.assertFalse(again.get("function"))
                self.assertTrue(row["reason"], row)

    def test_29a11(self):
        self.refused("two_modes", "two_modes_single", "equal_sine", "equal_addition", "equal_conversion")
        self.assertNotIn(self.rows["neutral_flush"]["status"], (PROVED, REFUTED))
        self.assertNotIn(self.replays["neutral_flush"]["claim"]["status"], (PROVED, REFUTED))
        # Equal functions in two modules with a different text have a claim (c558532b).
        self.assertEqual(self.rows["same_mode"]["status"], PROVED)

    def test_29a12(self):
        """Also if only one side has the instruction and nothing uses its result."""
        names = [n for n in self.pairs if n.startswith(("removed_", "kept_"))]
        self.assertEqual(len(names), 2 * len(LIMITS))
        self.refused(*names)


@fx.real_library_check
class Statements(unittest.TestCase):
    """`gmir verify` compares the NaN results that each side can have. It proves no pair whose new side can have another one."""
    X = "inputs %x:_(f32)\n"
    ONE, TWO = "%e:_(f64) = G_FPEXT %x\n", "%e:_(f64) = G_FPEXT %x\n%f:_(f64) = G_FPEXT %x\n"
    SNAN = "%e:_(f64) = G_FPEXT i32 0x7fa00000\n"
    BITS = "%b:_(i64) = G_BITCAST %e\n"
    QUIET = BITS + "%q:_(i64) = G_OR %b, i64 0x0008000000000000\n"
    # Name: the text, the answer and the answer of the opposite direction. All these pairs are equal if a conversion has one result only.
    CHOICES = dict(
        constant_added=("ret i64 0x7ffc000000000000\n=>\n" + SNAN + "ret %e\n", "UNKNOWN", PROVED),
        # Two reads of one choice, and two choices. The new side can return two different NaNs.
        split=(X + ONE + "ret %e, %e\n=>\n" + TWO + "ret %e, %f\n", REFUTED, PROVED),
        both_twice=(X + TWO + "ret %e, %f\n=>\n" + TWO + "ret %e, %f\n", PROVED, PROVED),
        # One side sets the quiet bit, so it never returns the unchanged NaN. This proof does not use that in either direction.
        quiet_removed=(SNAN + QUIET + "ret %q\n=>\n" + SNAN + BITS + "ret %b\n", "UNKNOWN", "UNKNOWN"),
        # The old side returns one value two times, and the new side returns a constant beside another NaN.
        half_folded=(SNAN + "ret %e, %e\n=>\n" + SNAN + "ret %e, i64 0x7ffc000000000000\n", "UNKNOWN", "UNKNOWN"),
        # A number has one result.
        number_added=("ret i64 0x3ff0000000000000\n=>\n%e:_(f64) = G_FPEXT i32 0x3f800000\nret %e\n", PROVED, PROVED))

    # A fact about the result of a conversion is refused. The first two texts are the example of the review: the fact is false for one
    # permitted NaN and true for another one, and then the two sides return 1 and 2. A fact about an input has one value.
    EQUAL = "%p:_(i1) = G_ICMP intpred(eq), %b, i64 0x7ff8000000000000\n"
    ENDS = "ret %p, i32 1\n=>\nret i1 true, i32 2\n"
    FACTS = dict(
        fact_decided=("pre nonzero(%p)\n" + SNAN + BITS + EQUAL + ENDS, "INVALID_INPUT"),
        fact_operand=(X + "pre nonzero(%p)\n" + ONE + BITS + EQUAL + ENDS, "INVALID_INPUT"),
        fact_beside=("inputs %c:_(i1), %x:_(f32)\npre nonzero(%c)\n" + ONE + "ret %c, %e\n=>\n" + ONE + "ret i1 true, %e\n", PROVED))

    def test_statements(self):
        """The defects `statement-half` and `statement-s16` of the ledger: `gmir verify` refutes no permitted NaN result, and it
        reads no format from a width."""
        fold = "inputs %x:_({0})\n\n%e:_({1}) = G_FPEXT %x\n%r:_({0}) = G_FPTRUNC %e\nret %r\n\n=>\n\nret %x\n"
        texts = dict(half=(fold.format("f16", "f32"), PROVED), single=(fold.format("f32", "f64"), PROVED),
                     s16=(fold.format("s16", "s32"), "INVALID_INPUT"), lanes=(fold.format("<2 x s16>", "<2 x s32>"), "UNSUPPORTED"),
                     # A wrong number is a counterexample.
                     tie=("%r:_(f16) = G_FPTRUNC i32 0x3f803000\nret %r\n=>\nret i16 0x3c01\n", REFUTED),
                     # The new side adds the conversion, so it can return a quiet NaN that the old side cannot return.
                     added=("inputs %x:_(f16)\nret %x\n=>\n%e:_(f32) = G_FPEXT %x\n%r:_(f16) = G_FPTRUNC %e\nret %r\n", REFUTED),
                     **self.FACTS, **{n: (t, want) for n, (t, want, _) in self.CHOICES.items()})
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        paths, out = [], Path(tmp.name) / "statements"
        for name, (text, _) in texts.items():
            paths.append(Path(tmp.name) / (name + ".txt"))
            paths[-1].write_text(text)
        with slot():
            run = gmir("verify", *paths, "--output", out, env=environment({}))
        self.assertTrue((out / "report.json").is_file(), run.stderr)
        rows = {Path(r["file"]).stem: r for r in json.loads((out / "report.json").read_text())["results"]}
        for name, (_, want) in texts.items():
            with self.subTest(name):
                self.assertEqual(rows[name]["status"], want, rows[name])
                if want not in (PROVED, REFUTED):
                    self.assertTrue(rows[name]["reason"], rows[name])
        with slot():
            code, _, err = replay(out)
        self.assertEqual(code, 0, err)
        # Both directions of each pair.
        pairs = Path(tmp.name) / "pairs"
        with slot():
            run = gmir("verify", *(p for p in paths if p.stem in self.CHOICES), "--equiv", "--output", pairs, env=environment({}))
        self.assertTrue((pairs / "report.json").is_file(), run.stderr)
        rows = {Path(r["file"]).stem: r for r in json.loads((pairs / "report.json").read_text())["results"]}
        self.assertEqual({n: (r["forward"]["status"], r["reverse"]["status"]) for n, r in rows.items()},
                         {n: (want, back) for n, (_, want, back) in self.CHOICES.items()})
        with slot():
            code, _, err = replay(pairs)
        self.assertEqual(code, 0, err)


if __name__ == "__main__":
    unittest.main()
