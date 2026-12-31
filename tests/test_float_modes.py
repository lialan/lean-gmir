"""Rounding, denormal modes and the floating-point environment in the function pipeline (Phase 2.9, 29A09 to 29A12).

`Semantics`, `Environment` and `Import` use Python only. `Compiler` reads the output of the pinned llc. `Lean` runs
tests/RegionFloatMode.lean and compares the Python results with the Lean definitions. `Production` runs `gmir diff` and
strict replay on each pair of mode_cases.py. A method `test_29aNN` has the acceptance ID 29ANN. `Forgery` moves evidence to
another mode.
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
import proof
import region_float
import region_program
import region_replay
from float_verdicts import run_legal
from float_format import FORMATS
from mode_cases import LIMITS, limited, moded
from slots import each, slot
import traps
from test_flags import AXIOMS, environment, gmir, replay
from test_float_inventory import compiler, need

PROVED, REFUTED = "PROVED", "REFUTED"
CASES = mode_cases.build()
SHARDS = 4
# One operation on the f32 value `%1`.
ARITHMETIC = dict(add="%2:_(f32) = G_FADD %1, %1", divide="%2:_(f32) = G_FDIV %1, %1", root="%2:_(f32) = G_FSQRT %1",
                  compare="%2:_(i1) = G_FCMP floatpred(oeq), %1(f32), %1", **{"class": "%2:_(i1) = G_IS_FPCLASS %1(f32), 3"})


def texts(cases):
    """The two snapshots of some pairs of `CASES`."""
    return [moded({n: (CASES[n][k], CASES[n][1]) for n in cases}) for k in (2, 3)]


def graph(lines, attribute=None, change=None):
    """The graph of the production path. Generation and strict replay both call `region_replay.project`."""
    text = moded({"f": (lines, attribute)})
    return region_replay.project(change(text) if change else text, "f", "old")[2].doc


def unknowns(doc):
    return [u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())]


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


class Import(unittest.TestCase):

    def test_arithmetic_in_another_mode(self):
        for name, line in ARITHMETIC.items():
            body = [*Limits.NEGATED, line, "$vgpr0 = COPY %1(f32)"]
            with self.subTest(name):
                for attribute in (None, "preservesign", "preservesign|ieee", "ieee|positivezero", "float: preservesign"):
                    self.assertFalse(set(unknowns(graph(body, attribute))) - {"nondeterministic-value"}, attribute)
                gaps = unknowns(graph(body, "dynamic"))
                self.assertEqual(any("dynamic" in g for g in gaps), name != "class")

    def test_a_key_with_a_wrong_mode_is_refused(self):
        doc = graph(float_cases.trip("f16"), "float: preservesign")
        ins = next(i for i in doc["instrs"] if i["opKey"].startswith("G_FPEXT"))
        self.assertEqual(region_float.conversion(ins), (("castIn", "ieee", "ieee", "ieee", "preservesign", "f16", "f32", 32), 16))
        for modes in ("ieee:ieee:ieee:ieee", "ieee:ieee:preservesign", "dynamic:ieee:ieee:ieee", "ieee:ieee:preservesign:ieee:ieee"):
            with self.subTest(modes), self.assertRaises(region_program.Unsupported):
                region_float.conversion(dict(ins, opKey="G_FPEXT:f16:f32:" + modes))
        # `FPInst.direct`: G_FCANONICALIZE of bf16 is an instruction of a program in the default modes only.
        doc = graph(mode_cases.canonicalized("bf16", [0x8001]))
        ins = next(i for i in doc["instrs"] if i["opKey"].startswith("G_FCANON"))
        self.assertEqual(region_float.conversion(ins), (("canon", "bf16", 16), 16))
        for reason, suffix in {"redundant": "ieee:ieee", "input": "preservesign:ieee", "output": "ieee:positivezero"}.items():
            with self.subTest(reason), self.assertRaises(region_program.Unsupported):
                region_float.conversion(dict(ins, opKey=f"G_FCANONICALIZE:bf16:{suffix}"))
        # An input or output mode belongs to the site.
        doc = graph([*Limits.NEGATED, ARITHMETIC["root"], "$vgpr0 = COPY %1(f32)"])
        root = next(i for i in doc["instrs"] if i["opKey"].startswith("G_FSQRT"))
        self.assertEqual(region_float.conversion(root), (("root", "f32", 32), 32))
        with self.assertRaises(region_program.Unsupported):
            region_float.conversion(dict(root, opKey="G_FSQRT:f32:ieee:dynamic"))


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
        parts = each(lambda k: run_legal(cls.root / str(k), texts(list(CASES)[k::SHARDS]), cls.__module__), range(SHARDS))
        cls.enterClassContext(slot())
        cls.rows = {n: r for rows, _ in parts for n, r in rows.items()}
        cls.replays = {x["name"]: x for _, found in parts for x in found}

    def evidence(self, name):
        path, = self.root.glob(f"[0-9]/out/evidence/*-{name}")
        return path

    def check(self, *names):
        """The verdict of `gmir diff`, its scope, its theorem, its axioms and the same verdict from strict replay."""
        self.assertTrue(names)
        for name in names:
            with self.subTest(name):
                want, row, again = CASES[name][4], self.rows[name], self.replays[name]
                if want not in (PROVED, REFUTED):
                    self.assertEqual((row["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2)
                    self.assertFalse(again.get("function"))
                    self.assertTrue(row["reason"], row)      # An open pair also names a reason.
                    reason = row["reason"]
                    if want and reason == "unmodeled-opcode":
                        # The constant can precede the mode diagnostic in the function gaps.
                        old = CASES[name][2]
                        self.assertIn("G_FCONSTANT bfloat", old[0])
                        self.assertIn("G_FCANONICALIZE", old[1])
                        first, mode = row["gaps"][:2]
                        self.assertEqual((first["old"], first["name"]), ("bb.0/0", reason))
                        self.assertEqual((mode["old"], mode["blocks"]), ("bb.0/1", "function"))
                        reason = mode["name"]
                    self.assertTrue(reason.startswith(want or "nondeterministic-value: unresolved FP choices"), reason)
                    if want is None:
                        self.assertEqual(again["reason"], reason)
                    continue
                self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]), ("ACCEPTED", want, want))
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                self.assertEqual(row["function"]["theorem"], "GMIR.FPProgram." + (
                    "RefutedOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)" if want == REFUTED else "RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)"))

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
        for name, (_, attribute, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED, None):
                docs = {s: graph(b, attribute) for s, b in (("old", old), ("new", new))}
                if region_program.model(docs) is region_float.FPProgram:
                    with self.subTest(name):
                        self.check(name)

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
    # Name: the attribute, the constant of the new side, the verdict or the reason. The old side returns canonicalize(0x8001).
    PAIRS = dict(review=("positivezero|preservesign", 0x0000, "fp-environment-open: G_FCANONICALIZE of bf16"),
                 single=("float: preservesign", 0x8001, "fp-environment-open: G_FCANONICALIZE of bf16"),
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
                    self.assertTrue(row["reason"].startswith(want), row["reason"])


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
        # Name: (old body, old attribute), (new body, new attribute), the reason.
        cls.pairs = {
            "two_modes": ((fold[0], None), (fold[1], "preservesign"), "target-mismatch"),
            "two_modes_single": ((fold[0], "preservesign"), (fold[1], "preservesign, float: ieee"), "target-mismatch"),
            # Equal instructions. The status "no change" would hide the other environment.
            "equal_sine": ((cls.SINE, None), (cls.SINE, "preservesign"), "target-mismatch"),
            "equal_addition": ((cls.ADDED, None), (cls.ADDED, "preservesign"), "target-mismatch"),
            "equal_conversion": ((fold[0], None), (fold[0], "preservesign"), "target-mismatch"),
        }
        for name, (_, reason, line) in LIMITS.items():
            cls.pairs["removed_" + name] = (limited(line), None), (limited(), None), reason
            cls.pairs["kept_" + name] = (limited(line), None), (limited(line, twice=True), None), reason
        cls.pairs["neutral_flush"] = ((cls.NEUTRAL, "preservesign"), ([*cls.NEGATED, "$vgpr0 = COPY %1(f32)"], "preservesign"),
                                      None)
        cls.pairs["same_mode"] = ((cls.ADDED, "preservesign"), (cls.ADDED, "preservesign"), None)
        with slot():
            cls.rows, manifests = run_legal(cls.root / "0", [moded({n: p[k] for n, p in cls.pairs.items()}) for k in (0, 1)])
        cls.replays = {x["name"]: x for x in manifests}

    def refused(self, *names):
        for name in names:
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                self.assertEqual((row["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2)
                self.assertFalse(again.get("function"))
                self.assertIn(self.pairs[name][2], [row["reason"], *(g["name"] for g in row["gaps"])])

    def test_29a11(self):
        self.refused("two_modes", "two_modes_single", "equal_sine", "equal_addition", "equal_conversion")
        self.assertNotIn(self.rows["neutral_flush"]["status"], (PROVED, REFUTED))
        self.assertNotIn(self.replays["neutral_flush"]["claim"]["status"], (PROVED, REFUTED))
        self.assertEqual(self.rows["equal_sine"]["reason"], "target-mismatch")
        self.assertEqual(self.rows["same_mode"]["status"], "NO_GMIR_CHANGE")

    def test_29a12(self):
        """Also if only one side has the instruction and nothing uses its result. The report names the instruction."""
        names = [n for n in self.pairs if n.startswith(("removed_", "kept_"))]
        self.assertEqual(len(names), 2 * len(LIMITS))
        self.refused(*names)
        for name in names:
            with self.subTest(name):
                self.assertEqual(self.rows[name]["reason"], self.pairs[name][2])


@fx.real_library_check
class Statements(unittest.TestCase):
    """`gmir verify` has one NaN result for each conversion. So it proves no pair whose new side can have another one."""
    X = "inputs %x:_(f32)\n"
    ONE, TWO = "%e:_(f64) = G_FPEXT %x\n", "%e:_(f64) = G_FPEXT %x\n%f:_(f64) = G_FPEXT %x\n"
    SNAN = "%e:_(f64) = G_FPEXT i32 0x7fa00000\n"
    BITS = "%b:_(i64) = G_BITCAST %e\n"
    QUIET = BITS + "%q:_(i64) = G_OR %b, i64 0x0008000000000000\n"
    # Name: the text, the answer and the answer of the opposite direction. All these pairs are equal if a conversion has only the
    # result of the model.
    CHOICES = dict(
        constant_added=("ret i64 0x7ffc000000000000\n=>\n" + SNAN + "ret %e\n", "UNKNOWN", PROVED),
        # Two reads of one choice, and two choices.
        split=(X + ONE + "ret %e, %e\n=>\n" + TWO + "ret %e, %f\n", "UNKNOWN", PROVED),
        both_twice=(X + TWO + "ret %e, %f\n=>\n" + TWO + "ret %e, %f\n", PROVED, PROVED),
        # One side sets the quiet bit, so it never returns the unchanged NaN. This proof does not use that in either direction.
        quiet_removed=(SNAN + QUIET + "ret %q\n=>\n" + SNAN + BITS + "ret %b\n", "UNKNOWN", "UNKNOWN"),
        # The old side returns one value two times, and the new side returns a constant beside another NaN.
        half_folded=(SNAN + "ret %e, %e\n=>\n" + SNAN + "ret %e, i64 0x7ffc000000000000\n", "UNKNOWN", "UNKNOWN"),
        # A number has one result.
        number_added=("ret i64 0x3ff0000000000000\n=>\n%e:_(f64) = G_FPEXT i32 0x3f800000\nret %e\n", PROVED, PROVED))

    # A premise that reads a conversion with a set of results. `decided` is the example of the review: the premise is false for the
    # result of the model and true for another permitted result, and then the two sides return 1 and 2.
    EQUAL = "%p:_(i1) = G_ICMP intpred(eq), %b, i64 0x7ff8000000000000\n"
    ENDS = "ret %p, i32 1\n=>\nret i1 true, i32 2\n"
    DIVISION = "%d:_(i32) = G_UDIV i32 1, %y\n"
    PREMISES = dict(
        decided="given 1\n" + SNAN + BITS + EQUAL + ENDS,
        operand="given 1\n" + X + ONE + BITS + EQUAL + ENDS,
        # The conversion is below other operations, it is the second conversion, and it is the second premise.
        below="given 1\n" + SNAN + QUIET + "%h:_(i32) = G_TRUNC %q\n%p:_(i1) = G_ICMP intpred(ne), %h, i32 0\n" + ENDS,
        narrowed="given 1\n%n:_(f32) = G_FPTRUNC i64 0x7ff4000000000000\n%e:_(f64) = G_FPEXT %n\n" + BITS + EQUAL + ENDS,
        second="given 2\ninputs %c:_(i1)\n" + SNAN + BITS + EQUAL + "ret %c, %p, i32 1\n=>\nret i1 true, i1 true, i32 2\n",
        # A value of the statement reads the same conversion.
        shared="given 1\n" + SNAN + BITS + EQUAL + "ret %p, %b\n=>\n" + SNAN + BITS + "ret i1 true, %b\n",
        # The other condition of a statement comes first.
        trapping="undefined division\ngiven 1\ninputs %y:_(i32)\n" + SNAN + BITS + EQUAL + DIVISION + "ret %p, %d\n=>\n" + DIVISION
                 + "ret i1 true, %d\n")
    # A premise with one value in each execution: a number, and no conversion at all. The conversion of the second one is a value.
    FIXED = dict(
        number="given 1\ninputs %y:_(i64)\n%e:_(f64) = G_FPEXT i32 0x3f800000\n" + BITS + "%p:_(i1) = G_ICMP intpred(eq), %b, %y\n"
               + "ret %p, %b\n=>\nret i1 true, i64 0x3ff0000000000000\n",
        beside="given 1\ninputs %c:_(i1), %x:_(f32)\n" + ONE + "ret %c, %e\n=>\n" + ONE + "ret i1 true, %e\n")

    def test_statements(self):
        """The defects `statement-half` and `statement-s16` of the ledger: `gmir verify` refutes no permitted NaN result, and it
        reads no format from a width."""
        fold = "inputs %x:_({0})\n\n%e:_({1}) = G_FPEXT %x\n%r:_({0}) = G_FPTRUNC %e\nret %r\n\n=>\n\nret %x\n"
        texts = dict(half=(fold.format("f16", "f32"), "UNKNOWN", ""), single=(fold.format("f32", "f64"), "UNKNOWN", ""),
                     s16=(fold.format("s16", "s32"), "UNSUPPORTED", "fp-format-unknown"),
                     lanes=(fold.format("<2 x s16>", "<2 x s32>"), "UNSUPPORTED", "fp-format-unknown"),
                     # A wrong number is a counterexample.
                     tie=("%r:_(f16) = G_FPTRUNC i32 0x3f803000\nret %r\n=>\nret i16 0x3c01\n", REFUTED, ""),
                     # The new side adds the conversion, so it can return a quiet NaN that the old side cannot return.
                     added=("inputs %x:_(f16)\nret %x\n=>\n%e:_(f32) = G_FPEXT %x\n%r:_(f16) = G_FPTRUNC %e\nret %r\n", REFUTED, ""),
                     **{"premise_" + n: (t, "UNSUPPORTED", traps.CHOICE) for n, t in self.PREMISES.items()},
                     **{"fixed_" + n: (t, PROVED, "") for n, t in self.FIXED.items()},
                     **{n: (t, want, proof.MORE_RESULTS if want == "UNKNOWN" else "") for n, (t, want, _) in self.CHOICES.items()})
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        paths, out = [], Path(tmp.name) / "statements"
        for name, (text, _, _) in texts.items():
            paths.append(Path(tmp.name) / (name + ".txt"))
            paths[-1].write_text(text)
        with slot():
            run = gmir("verify", *paths, "--output", out, env=environment({}))
        self.assertTrue((out / "report.json").is_file(), run.stderr)
        rows = {Path(r["file"]).stem: r for r in json.loads((out / "report.json").read_text())["results"]}
        for name, (_, want, reason) in texts.items():
            with self.subTest(name):
                self.assertEqual(rows[name]["status"], want, rows[name])
                self.assertTrue((rows[name].get("reason") or "").startswith(reason), rows[name])
        with slot():
            code, _, err = replay(out)
        self.assertEqual(code, 0, err)
        # Both directions of each pair. A pair with a premise that has a choice has no answer in either direction.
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
