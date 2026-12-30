"""Rounding, denormal modes and the floating-point environment in the function pipeline (Phase 2.9, 29A09 to 29A12).

`Semantics`, `Environment`, `Import` and `Search` use Python only. `Compiler` reads the output of the pinned llc. `Lean` runs
tests/RegionFloatMode.lean and compares the Python results with the Lean definitions. `Production` runs `gmir diff` and strict
replay on each pair of mode_cases.py. A method `test_29aNN` has the acceptance ID 29ANN. `Forgery` moves evidence to another mode.
"""
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest
import unittest.mock

import native_report
import region_fixtures as fx
import float_cases
import float_env
import float_model
import mir
import mode_cases
import proof
import region_capture
import region_float
import region_float_search as search
import region_graph
import region_program
import region_replay
from float_env import Mode, Modes
from float_verdicts import run_legal
from float_format import FORMATS, Gap, fixed, permitted, value_at
from mode_cases import LIMITS, limited, machine_mode, moded
from region_core.canon import RegionError
from slots import each, slot
import traps
from test_flags import AXIOMS, environment, gmir, replay
from test_float_inventory import compiler, need
from test_region_replay import edit, reseal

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


def attribute_of(base, single):
    """The text of an attribute with both parts. Each part is (output mode, input mode)."""
    return "|".join(base) + ", float: " + "|".join(single)


class Semantics(unittest.TestCase):
    """The Python tables against float_model.py, which has the text of LangRef.md and no code of the product."""

    def test_each_mode_of_each_conversion(self):
        for purpose, (a, b, x, modes, reading, n, want, stable) in mode_cases.SITES.items():
            f, g = FORMATS[a], FORMATS.get(b)
            with self.subTest(purpose):
                self.assertEqual(value_at(f, g, x, n, modes, reading), want)
                self.assertEqual(fixed(f, g, x, n, modes), stable)
                self.assertIn(want, permitted(f, g, x, (), modes, reading))

    def test_each_mode_of_canonicalize(self):
        # The output mode can preserve the operand or flush. A mandatory flush removes the first possibility.
        for ty, f in FORMATS.items():
            self.assertEqual(permitted(f, None, 1, (), ("ieee", "preservesign")), {0, 1}, ty)
            self.assertEqual(permitted(f, None, 1, (), ("ieee", "preservesign"), (False, True, False, False)), {0}, ty)

    def test_the_path_of_canonicalize(self):
        """The lowered path can produce +0 from a negative bf16 subnormal with a sign-preserving input flush."""
        t = float_model.target_for("positivezero|preservesign")
        self.assertEqual(float_model.canonical_path(0x8001, float_model.Target()), {0x8001})
        self.assertEqual(float_model.canonicalize("bf16", 0x8001, t), [0x8000])
        self.assertIn(0, float_model.canonical_path(0x8001, t))

    def test_29a09(self):
        """Halfway above 1 rounds down. Halfway above the next value rounds up."""
        for a, b in mode_cases.PAIRS:
            f, g = FORMATS[a], FORMATS[b]
            if f.width > g.width:
                half = 1 << (f.frac - g.frac - 1)
                one, result = f.bias << f.frac, g.bias << g.frac
                self.assertEqual(value_at(f, g, one + half, 0, (), mode_cases.DIRECT), result)
                self.assertEqual(value_at(f, g, one + 3 * half, 0, (), mode_cases.DIRECT), result + 2)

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
        rows = json.loads((fx.ROOT / "docs/phase29/ledger.json").read_text())["items"]
        want = {f"{i}.{k}" for i in ("29A09", "29A10") for k in rows[i]["cases"]} | {"29A11.changed", "29A12.dynamic"}
        self.assertEqual({x for ids, *_ in CASES.values() for x in ids}, want)
        # 29A10: the values that the ledger names, with both signs.
        self.assertEqual([x & 0x7fff for x in mode_cases.HALF_EDGE[::2]], [1, 0x3ff, 0x400])


class Environment(unittest.TestCase):
    def gap(self, text, reason, name="f"):
        with self.assertRaisesRegex(Gap, reason):
            float_env.read(text, name)

    def test_the_forms_of_the_attribute(self):
        """29A10: the forms of LangRef.md, "denormal_fpenv"."""
        ieee, flush = Mode(), Mode("preservesign", "preservesign")
        table = {None: Modes(), "ieee": Modes(), "ieee|ieee": Modes(), "preservesign": Modes(flush, flush),
                 "float: preservesign": Modes(ieee, flush),
                 "dynamic, float: preservesign|ieee": Modes(Mode("dynamic", "dynamic"), Mode("preservesign", "ieee")),
                 "ieee|dynamic, float: preservesign|ieee": Modes(Mode("ieee", "dynamic"), Mode("preservesign", "ieee")),
                 "positivezero|ieee, float: ieee|positivezero": Modes(Mode("positivezero", "ieee"), Mode("ieee", "positivezero"))}
        for attribute, want in table.items():
            with self.subTest(attribute=attribute):
                self.assertEqual(float_env.read(moded({"f": (float_cases.trip("f16"), attribute)}), "f"), want)
        self.assertEqual([Modes(ieee, flush).of(f) for f in FORMATS], [ieee, ieee, flush, ieee])

    def test_a_wrong_printed_form_is_unknown(self):
        for words in ("denormal_fpenv", "denormal_fpenv ( )", "denormal_fpenv ( new )", "denormal_fpenv ( ieee , )",
                      "denormal_fpenv ( , float : ieee )", "denormal_fpenv ( ieee float : ieee )",
                      "denormal_fpenv ( double : ieee )", "denormal_fpenv ( ieee | ieee | ieee )",
                      "denormal_fpenv ( ieee ) denormal_fpenv ( ieee )"):
            with self.subTest(words=words), self.assertRaisesRegex(Gap, "fp-environment-unknown"):
                float_env.attribute(words.split())

    def test_two_sources(self):
        """29A11.two_sources: SIMode has a false field for `preservesign` only. A field that LLVM does not print is true."""
        text = moded({"f": (float_cases.trip("f16"), "float: preservesign")})
        float_env.read(text, "f")
        mode = machine_mode("float: preservesign")
        for old, new, reason in ((mode, "", "fp-environment-mismatch: fp32-input"),
                                 ("fp32-output-denormals: false", "fp32-output-denormals: true", "fp-environment-mismatch: fp32-output"),
                                 ("fp32-input", "fp64-fp16-input", "fp-environment-mismatch"),
                                 ("fp32-input-denormals: false", "fp32-input-denormals: maybe", "fp-environment-unknown"),
                                 ("fp32-input-denormals: false", "fp32-round: 1", "fp-environment-unknown: machine"),
                                 ("denormal_fpenv(float: preservesign)", "denormal_fpenv(float: nearest)", "fp-environment-unknown")):
            with self.subTest(reason=reason, new=new):
                self.assertIn(old, text)
                self.gap(text.replace(old, new), reason)

    def test_missing(self):
        """29A11.missing: there is no default for a snapshot without its IR function."""
        text = moded({"f": (float_cases.trip("f16"), None)})
        self.gap(text[text.index("---\nname:"):], "fp-environment-unknown")
        self.gap(text.replace("define void @f(", "define void @g("), "fp-environment-unknown: no IR definition")
        # The profile of the target refuses the snapshot first. Without that check, each conversion names the reason.
        changed = text.replace("define void @f(", "define void @g(")
        with self.assertRaisesRegex(mir.Unsupported, "target-unknown"):
            region_replay.project(changed, "f", "old")
        found = unknowns(region_float.projected(region_graph.graph_of(changed, "f", "old").doc, modes=lambda: float_env.read(changed, "f")))
        self.assertEqual(set(found), {"fp-environment-unknown: no IR definition of the function"})

    def test_the_ieee_mode_of_a_shader(self):
        """SIModeRegisterDefaults.h: a shader has IEEE = false, unless "amdgpu-ieee" gives a value."""
        text = moded({"f": (float_cases.trip("f16"), None)})
        for convention, ok in (("amdgpu_kernel", True), ("amdgpu_gfx", True), ("amdgpu_ps", False), ("amdgpu_cs", False)):
            changed = text.replace("define void", f"define {convention} void")
            with self.subTest(convention=convention):
                if ok:
                    self.assertEqual(float_env.read(changed, "f"), Modes())
                else:
                    self.gap(changed, "fp-environment: ieee")

    def test_the_modes_of_an_operation(self):
        """29A10.format_pairs: the input mode of the source format and the output mode of the result format."""
        modes = Modes(Mode("preservesign", "positivezero"), Mode("ieee", "preservesign"))
        self.assertEqual(float_env.site_modes(modes, "f16", "f32"), ("positivezero", "positivezero", "ieee", "ieee"))
        self.assertEqual(float_env.site_modes(modes, "f32", "f16"), ("preservesign", "preservesign", "ieee", "preservesign"))
        self.assertEqual(float_env.site_modes(modes, "bf16", "f32"), ("positivezero", "ieee", "ieee", "ieee"))
        self.assertEqual(float_env.site_modes(modes, "f32", "bf16"), ("preservesign", "ieee", "ieee", "preservesign"))
        self.assertEqual(float_env.site_modes(modes, "bf16", "f64"), ("positivezero", "preservesign", "ieee", "preservesign"))
        # The lowering of f64 to bf16 has an f32 value, so both modes of f32 are a part of it.
        self.assertEqual(float_env.site_modes(modes, "f64", "bf16"), ("positivezero", "preservesign", "ieee", "preservesign"))
        self.assertEqual(float_env.site_modes(modes, "f64", "f16"), ("positivezero", "ieee", "ieee", "preservesign"))
        for single, want in ((Mode("ieee", "preservesign"), ("ieee", "preservesign", "ieee", "ieee")),
                             (Mode("preservesign", "ieee"), ("ieee", "ieee", "preservesign", "ieee")), (Mode(), ())):
            self.assertEqual(float_env.site_modes(Modes(Mode(), single), "f64", "bf16"), want)
        for single in (Mode("dynamic", "ieee"), Mode("ieee", "dynamic")):
            with self.assertRaisesRegex(Gap, "dynamic"):
                float_env.site_modes(Modes(Mode(), single), "f64", "bf16")
        self.assertEqual(float_env.site_modes(modes, "f32"), ("preservesign", "ieee"))
        self.assertEqual(float_env.site_modes(Modes(), "f32", "f16"), ())
        # G_FCANONICALIZE of bf16 has an f32 value, so each mode of bf16 and of f32 must be the default one.
        self.assertEqual(float_env.site_modes(Modes(), "bf16"), ())
        given, out = Mode("ieee", "preservesign"), Mode("positivezero", "ieee")
        for name, env in {"base_input": Modes(given, Mode()), "single_input": Modes(Mode(), given),
                          "base_output": Modes(out, Mode()), "single_output": Modes(Mode(), out)}.items():
            with self.subTest(name), self.assertRaisesRegex(Gap, "fp-environment-open: G_FCANONICALIZE of bf16"):
                float_env.site_modes(env, "bf16")
        for some in (Modes(Mode("dynamic", "ieee"), Mode()), Modes(Mode(), Mode("ieee", "dynamic"))):
            with self.assertRaisesRegex(Gap, "dynamic"):
                float_env.site_modes(some, "bf16")
        only_double = Modes(Mode("dynamic", "dynamic"), Mode())
        self.assertEqual(float_env.site_modes(only_double, "f32"), ())
        with self.assertRaisesRegex(Gap, "dynamic"):
            float_env.site_modes(only_double, "f64", "f32")


class Compiler(unittest.TestCase):
    """The printed form of the pinned llc, so the reader and `moded` agree with real input."""
    ATTRIBUTES = [None, "float: preservesign", "preservesign", "positivezero|ieee, float: ieee|preservesign", "dynamic"]

    def test_the_real_forms(self):
        """29A11: llc prints both sources. 29A12: a constrained call becomes an instruction that the reader refuses."""
        llc = need(compiler(), "the compiler of docs/phase29/captures.json")
        ir = 'target triple = "amdgcn-amd-amdhsa"\n'
        for k, attribute in enumerate(self.ATTRIBUTES):
            extra = f" denormal_fpenv({attribute})" if attribute else ""
            ir += f"define float @f{k}(half %x){extra} {{\n  %e = fpext half %x to float\n  ret float %e\n}}\n"
        ir += """define float @constrained(float %x) strictfp {
  %r = call float @llvm.experimental.constrained.fadd.f32(float %x, float %x, metadata !"round.dynamic", metadata !"fpexcept.strict") strictfp
  ret float %r
}
define i32 @rounding(i32 %x) {
  %r = call i32 @llvm.get.rounding()
  ret i32 %x
}
"""
        with slot():
            run = subprocess.run([llc, "-global-isel", "-mcpu=gfx1100", "-stop-after=ir-translator", "-o", "-", "-"], input=ir,
                                 capture_output=True, text=True, timeout=fx.COMMAND_LIMIT)
        self.assertEqual(run.returncode, 0, run.stderr[-2000:])
        for k, attribute in enumerate(self.ATTRIBUTES):
            with self.subTest(attribute=attribute):
                want = float_env.read(moded({"f": (float_cases.trip("f16"), attribute)}), "f")
                self.assertEqual(float_env.read(run.stdout, f"f{k}"), want)
        with self.assertRaisesRegex(Gap, "fp-environment: strictfp"):
            float_env.read(run.stdout, "constrained")
        for name, reason in (("constrained", "fp-strict: G_STRICT_FADD"), ("rounding", "fp-environment-access: G_GET_ROUNDING")):
            with self.subTest(name):
                self.assertIn(reason, unknowns(region_replay.project(run.stdout, name, "old")[2].doc))


    def test_the_lowering(self):
        """The reading `widened` (`float_env.site_modes`): the floating-point instructions of each conversion after the legalizer."""
        llc = need(compiler(), "the compiler of docs/phase29/captures.json")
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
    def test_the_mode_is_a_part_of_the_program(self):
        """29A11: one body has another program in each mode that changes one of its operations."""
        lines, seen = float_cases.trip("f16"), {}
        for attribute in (None, "preservesign", "positivezero", "ieee|preservesign", "preservesign|ieee", "float: preservesign"):
            doc = graph(lines, attribute)
            self.assertEqual(set(unknowns(doc)), {"nondeterministic-value"})
            seen[json.dumps(region_program.programs({"old": doc, "new": doc})["old"].echo())] = attribute
        self.assertEqual(len(seen), 6)
        keys = [i["opKey"] for i in graph(lines, "float: preservesign")["instrs"] if i["opKey"].startswith("G_FP")]
        self.assertEqual(keys, ["G_FPEXT:f16:f32:ieee:ieee:ieee:preservesign", "G_FPTRUNC:f32:f16:preservesign:preservesign:ieee:ieee"])
        self.assertEqual(graph(lines)["instrs"], graph(lines, "ieee|ieee, float: ieee|ieee")["instrs"])
        # The bit operations have one program in all modes.
        bits = float_cases.build()["double_neg_f16"][1]
        self.assertEqual(graph(bits)["instrs"], graph(bits, "preservesign")["instrs"])

    def test_29a12(self):
        """The instruction stays in the graph with its reason, also if nothing uses its result."""
        self.assertEqual(unknowns(graph(limited())), [])
        for name, (_, reason, line) in LIMITS.items():
            with self.subTest(name=name):
                doc = graph(limited(line))
                self.assertIn(reason, unknowns(doc))
                self.assertEqual(len(doc["instrs"]), len(graph(limited())["instrs"]) + 1)
        for change in ("strictfp ",):
            doc = graph(float_cases.trip("f16"), change=lambda t: t.replace("attributes #1 = { ", "attributes #1 = { " + change))
            self.assertEqual(set(unknowns(doc)), {"fp-environment: strictfp"})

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


class Search(unittest.TestCase):
    def test_a_site_has_each_result(self):
        for purpose, (a, b, x, modes, _, n, want, _) in mode_cases.SITES.items():
            inst = (("castIn", *modes, a, b, FORMATS[b].width, 1, 0) if b else
                    ("canonIn", *modes, a, FORMATS[a].width, 1, 0))
            self.assertIn(want, search.results(inst, [x], 1, None), purpose)
            self.assertIn(want, search.results(inst, [x], 1, n), purpose)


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
        rows = json.loads((fx.ROOT / "docs/phase29/ledger.json").read_text())["items"][item]["cases"]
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

    @native_report.retired(native_report.DOCUMENTS)
    def test_29a11(self):
        """One pair has another answer in another mode, and each environment has its own claim."""
        self.check(*self.of("29A11"))
        names = [n for n in CASES if n.startswith("trip_")]
        self.assertEqual({CASES[n][4] for n in names if "_f16" in n}, {PROVED, REFUTED})
        # Through f32 the answer for bf16 can depend on `flush-widened`. Through f64 a flush of the operand is wrong in each reading.
        self.assertEqual({CASES[n][4] for n in names if "bf16" in n and "f64" not in n}, {PROVED, None})
        self.assertEqual({n: CASES[n][4] for n in names if "f64" in n}, {
            f"trip_{f}_f64_{key}": want for f in ("f16", "bf16", "f32") for key, want in (("output", PROVED), ("flush", REFUTED))})
        self.assertEqual(len({self.rows[n]["semanticKey"] for n in names}), len(names))
        hashes = [json.loads((self.evidence(n) / "manifest.json").read_text())["contractHash"] for n in names]
        self.assertEqual(len(set(hashes)), len(names))

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_rules(self):
        """The rules of GMIR/FPModeTrip.lean are the proof of the fold in another mode."""
        for name in ("trip_f16_flush32", "trip_f16_output", "trip_bf16_output", *(f"trip_{f}_f64_output" for f in ("f16", "bf16", "f32"))):
            doc = json.loads((self.evidence(name) / "composition.json").read_text())
            self.assertLessEqual({"extend", "truncate"}, {s.get("rule") for b in doc["blocks"] for s in b["steps"]})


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
        llc = need(compiler(), "the compiler of docs/phase29/captures.json")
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

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_hidden_change_cannot_be_no_change(self):
        """Strict replay calculates the status of two equal programs in two environments again."""
        copy = self.root / "forged"
        shutil.copytree(self.root / "0/out", copy)
        doc = json.loads((copy / "run.json").read_text())
        row, = [x for x in doc["manifests"] if x["function"] == "equal_sine"]
        row.update(status="NO_GMIR_CHANGE", reason=None)
        (copy / "run.json").write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
        with slot():
            code, _, err = replay(copy)
        self.assertNotEqual(code, 0)
        self.assertIn(".status", err)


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

    def test_a_premise_with_a_choice(self):
        """29A05 and 29A06: no direction decodes, so no search and no replay has a statement."""
        for name, text in self.PREMISES.items():
            for reverse in (False, True):
                with self.subTest(name, reverse=reverse), self.assertRaisesRegex(proof.Unsupported, traps.CHOICE):
                    proof.read_rewrite(text, reverse=reverse)
        for name, text in self.FIXED.items():
            for reverse in (False, True):
                with self.subTest(name, reverse=reverse):
                    self.assertFalse(proof.more_results(proof.read_rewrite(text, reverse=reverse)[2]))

    def test_replay_refuses_a_premise_with_a_choice(self):
        """The evidence of a checker without the rule. The kernel accepts both directions, and replay refuses them."""
        text = self.PREMISES["decided"]
        with unittest.mock.patch.object(traps, "nan_choices", return_value=set()):
            item = (text, *proof.read_rewrite(text))
            # In the single-result model the extended payload differs from the
            # preferred NaN. Both require nodes therefore give source poison.
            claim = dict(steps=["sourcePoison", "sourcePoison"])
            made = []
            for _, names, dag, layout in proof.obligations(item):
                self.assertEqual(names, [])
                from test_worker import explicit
                with explicit({}):
                    result = mir.evaluate_inputs(names, dag, layout, {})
                self.assertEqual([src for src, _ in result["outputs"]], ["poison", "poison"])
                made.append(proof.certify(text, names, dag, claim, layout))
            with slot():
                axioms = proof.elaborate([source for source, _ in made], replaying=False)
        self.assertEqual(len(made), 2)
        for (_, body), found in zip(made, axioms, strict=True):
            body["axioms"] = found
            raw = proof.canonical(dict(body=body, sha256=proof.digest(body))) + b"\n"
            with self.assertRaises(proof.Rejected):
                proof.replay_many([(raw, text.encode())])

    def test_ambiguous_or_scalable_conversion(self):
        text = json.dumps(dict(inputs=[["%x", 16]], guard=["true"], source=[["%z", "G_FPEXT", [32], ["%x"]]],
                               target=[], outputs=[["%z", ["lit", 32, "0"]]]))
        with self.assertRaisesRegex(mir.Unsupported, "fp-format-unknown"):
            mir.read_rewrite(text)
        extend = "%e:_(<vscale x 4 x f64>) = G_FPEXT %x\nret %e\n"
        with self.assertRaisesRegex(mir.Unsupported, "scalable FP conversion"):
            mir.read_rewrite("inputs %x:_(<vscale x 4 x f32>)\n" + extend + "=>\n" + extend)

    def test_sharing_before_interning(self):
        target = "=>\nret i64 0x7ff8000000000000, i64 0xfff8000000000000\n"
        old = [self.ONE + "ret %e, %e\n", self.TWO + "ret %e, %f\n"]
        keys = [proof.semantic_key(*mir.read_rewrite(self.X + side + target)[1:], "rewrite_refinement") for side in old]
        self.assertNotEqual(*keys)

    def test_choice_after_division(self):
        from test_worker import explicit
        body = self.DIVISION + "%x:_(f32) = G_BITCAST %d\n" + self.ONE + "ret %e\n"
        _, dag, _ = mir.read_rewrite("undefined division\ninputs %y:_(i32)\n" + body + "=>\n" + body)
        with explicit([["00000001", "00000000", "00000000"]]):
            self.assertEqual(proof.observe(dag, [["00000001", "00000000", "00000000"]])[1], set())

    def test_the_identity_of_a_choice(self):
        """29A05 and 29A06: the obligation, its reverse and its key. Two equal conversions are one node of the DAG."""
        read = {n: proof.read_rewrite(t) for n, (t, _, _) in self.CHOICES.items()}
        for name, (text, *want) in self.CHOICES.items():
            with self.subTest(name):
                both = list(proof.obligations((text, *read[name])))
                self.assertEqual([proof.more_results(x[3]) for x in both], [w == "UNKNOWN" for w in want])
                # The text of the opposite direction gives the same obligation.
                head = self.X if text.startswith(self.X) else ""
                old, new = text.removeprefix(head).split("=>\n")
                _, dag, layout = proof.read_rewrite(head + new + "=>\n" + old)
                self.assertEqual((both[1][2], both[1][3]), (dag, layout))
        # A side that has the conversion two times has the DAG of a side that has it one time.
        self.assertEqual(read["split"][1], read["both_twice"][1])
        self.assertNotEqual(*(proof.semantic_key(*read[n][1:], "rewrite_refinement") for n in ("split", "both_twice")))

    def test_replay_refuses_the_proof_of_one_result(self):
        """The evidence of a checker without the identity of a choice. The kernel accepts its statement, and replay refuses it."""
        for name, (text, want, _) in self.CHOICES.items():
            if want == PROVED or name == "quiet_removed":
                continue
            with self.subTest(name):
                names, dag, layout = proof.read_rewrite(text)
                claim = dict(steps=["sameValue"] * len(dag["outputs"]))
                with self.assertRaises(proof.Rejected):
                    proof.certify(text, names, dag, claim, layout)
                with unittest.mock.patch.object(proof, "more_results", return_value=False):
                    source, body = proof.certify(text, names, dag, claim, layout)
                with slot():
                    body["axioms"], = proof.elaborate([source], replaying=False)
                for doc in (body, {k: v for k, v in body.items() if k != "layout"}):
                    raw = proof.canonical(dict(body=doc, sha256=proof.digest(doc))) + b"\n"
                    with self.assertRaises(proof.Rejected):
                        proof.replay_many([(raw, text.encode())])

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


@fx.real_library_check
class Forgery(unittest.TestCase):
    """29A11.replay: strict replay rejects evidence of another mode, also with new digests."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.names = ["trip_f16_default", "trip_f16_flush32", "trip_f16_flush", "canonicalize_bfloat", "canonicalize_bfloat_wrong"]
        with slot():
            run_legal(cls.root / "0", texts(cls.names))
        cls.out = cls.root / "0/out"

    def copied(self, name):
        root = Path(tempfile.mkdtemp(dir=self.root)) / "out"
        shutil.copytree(self.out, root)
        path, = root.glob(f"evidence/*-{name}")
        return root, path

    def answer(self, path):
        try:
            return region_replay.strict(path)["status"]
        except (RegionError, region_replay.proof.Rejected) as exc:
            return f"REJECTED: {exc}"

    @native_report.retired(native_report.DOCUMENTS)
    def test_vector_layout(self):
        import float_pairs
        import float_vector_cases
        name = "add_zero_lane_two"
        here = self.root / "lanes"
        run_legal(here, float_pairs.snapshots({name: float_vector_cases.CHOICES[name]}))
        path, = (here / "out/evidence").iterdir()
        graph = path / "graph.old.json"
        raw = graph.read_bytes()
        self.assertIn(b"[2:4xi32]", raw)
        graph.write_bytes(raw.replace(b"[2:4xi32]", b"[1:4xi32]"))
        reseal(path)
        self.assertIn("graph.old.json", self.answer(path))

    @native_report.retired(native_report.DOCUMENTS)
    def test_dependency_identity(self):
        # The actual in-tree arithmetic, NaN and rounding definitions enter checkerDeps.
        for file in ("GMIR/FPArith.lean", "GMIR/FPSemantics.lean", "GMIR/FPRound.lean"):
            with self.subTest(file=file):
                deps = proof.dependencies()
                self.assertEqual(proof.digest(deps), proof.checker_digest())
                self.assertIn(file, deps["files"])
                deps["files"][file] = "0" * 64
                _, path = self.copied("trip_f16_default")
                reseal(path, checker=proof.digest(deps))
                self.assertTrue(self.answer(path).startswith("REJECTED"))

    @native_report.retired(native_report.DOCUMENTS)
    def test_profile_identity(self):
        for field, value in (("modelPin", "0" * 40), ("features", ["+wavefrontsize64"])):
            _, path = self.copied("trip_f16_default")
            edit(path, "profile.old.json", lambda doc: doc.update({field: value}))
            reseal(path)
            self.assertTrue(self.answer(path).startswith("REJECTED"))

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_snapshots_of_another_mode(self):
        """The snapshots of the evidence get another mode or no function. The proof files do not change."""
        jobs = [("trip_f16_default", None), ("canonicalize_bfloat", None), ("canonicalize_bfloat_wrong", None)]
        for name, attributes in (("trip_f16_default", ("preservesign", "float: preservesign", "missing")),
                                 ("trip_f16_flush32", ("preservesign", "ieee", "missing")), ("trip_f16_flush", ("float: preservesign", "ieee")),
                                 # The claims of the default modes in an environment that has no meaning for the operation.
                                 *((n, ("positivezero|preservesign", "float: preservesign"))
                                   for n in ("canonicalize_bfloat", "canonicalize_bfloat_wrong"))):
            jobs += [(name, (attribute, sides)) for attribute in attributes for sides in ((0, 1), (0,), (1,))]

        def attempt(job):
            name, change = job
            root, path = self.copied(name)
            if change:
                attribute, sides = change

                def move(doc):
                    for k in sides:
                        row = doc["snapshots"][("base.before", "base.after")[k]]
                        text = (root / "snapshots" / row["sha256"]).read_text()
                        if attribute == "missing":
                            text = text.replace(f"define void @{name}(", "define void @other(")
                        else:
                            text = moded({n: (CASES[n][2 + k], attribute if n == name else CASES[n][1]) for n in self.names})
                        row["sha256"] = region_capture.store(root, text.encode())
                edit(path, "capture.json", move)
                reseal(path)
            return self.answer(path)
        for job, result in zip(jobs, each(attempt, jobs), strict=True):
            with self.subTest(job):
                if job[1] is None:
                    self.assertEqual(result, "ACCEPTED")
                else:
                    # The mode is in the profile and in the graph, and strict replay reads both from the snapshot again.
                    self.assertRegex(result, r"^REJECTED: .*(profile|graph)\.(old|new)\.json")

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_proof_of_another_program(self):
        """The theorem names the modes, so a composition of one mode does not prove the pair in another mode."""
        def moved(name, source, file):
            root, path = self.copied(name)
            other, = root.glob(f"evidence/*-{source}")
            (path / file).write_bytes((other / file).read_bytes())
            reseal(path)
            return self.answer(path)
        self.assertRegex(moved("trip_f16_flush32", "trip_f16_default", "composition.json"), "^REJECTED: ")
        self.assertRegex(moved("trip_f16_default", "trip_f16_flush32", "composition.json"), "^REJECTED: ")

        def rule(change):
            root, path = self.copied("trip_f16_flush32")

            def apply(doc):
                change(next(s for b in doc["blocks"] for s in b["steps"] if s.get("rule") == "truncate"))
            edit(path, "composition.json", apply)
            reseal(path)
            return self.answer(path)
        self.assertRegex(rule(lambda s: s.update(operand=s["operand"] + 1)), "(?s)^REJECTED: .*error: ")


if __name__ == "__main__":
    unittest.main()
