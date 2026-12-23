"""Precision and integer conversions, saturation and exact round trips in the function pipeline (Phase 2.9, 29C01 to 29C07).

`Table`, `Rules`, `Import`, `Execution` and `Search` use Python only. `Lean` runs tests/RegionConvert.lean, compares its programs
with the import, compares the Lean functions with the Python results, and tests the strategy `roundTrip`. `Production` runs `gmir diff` and strict replay on each pair of
convert_cases.py. A method `test_29cNN` has the acceptance ID 29CNN. `Forgery` changes evidence and expects a rejection.

The expected results are in convert_cases.py. float_reference.py and float_model.py share no code with the product.
"""
import json
from pathlib import Path
import random
import re
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import convert_cases
from convert_cases import ROWS, conversion, size
import families
import float_env
import float_model
import float_reference as ref
import mir
import proof
import region_convert as rc
import region_float
import region_float_search as search
import region_program
from float_format import FORMATS, cast_value
from float_verdicts import PROVED, REFUTED, Forged, Verdicts, run_lean
from region_choice import behaviors, refines
from region_program import location
from slots import each, slot
from test_choice_production import run_texts
from test_flags import AXIOMS
import test_region_float as floats

CASES = convert_cases.build()
LEDGER = json.loads((fx.ROOT / "docs/phase29/ledger.json").read_text())["items"]
# The attribute of a function, the fields of `mode` in machineFunctionInfo that are false, and the start of the reason. None: the
# conversion has its usual meaning. LLVM prints the two sources together for a compute function that flushes subnormals.
ENVIRONMENTS = {
    "f32_flush": ("denormal_fpenv(float: preservesign)", ("fp32-input-denormals", "fp32-output-denormals"), None),
    "all_flush": ("denormal_fpenv(preservesign)", ("fp32-input-denormals", "fp32-output-denormals", "fp64-fp16-input-denormals",
                                                   "fp64-fp16-output-denormals"), None),
    "positive_zero": ("denormal_fpenv(positivezero)", (), None),
    "disagree": ("denormal_fpenv(preservesign)", (), "fp-environment-mismatch"),
    "strictfp": ("strictfp", (), "fp-environment: strictfp"),
    "no_nans": ('"no-nans-fp-math"="true"', (), "fp-environment: no-nans-fp-math")}


def reference(op, ty, w, x):
    """The result of one conversion by float_reference.py, or None for poison."""
    if op in rc.FROM_INTEGER:
        return ref.from_int(op == "G_SITOFP", w, ty, x)
    return ref.to_int("TOSI" in op, w, ty, x, op.endswith("_SAT"))


def in_environment(name, lines, function="f"):
    """A module with one function in the environment `name`."""
    attribute, off, _ = ENVIRONMENTS[name]
    text = fx.module({function: lines}, legalized=False).replace("attributes #0 = { ", f"attributes #0 = {{ {attribute} ")
    if off:
        mode = "machineFunctionInfo:\n  mode:\n" + "".join(f"    {k}: false\n" for k in off)
        text = text.replace("body:             |", mode + "body:             |")
        assert mode in text
    return text


def body(lines):
    return floats.graph("f", text=fx.module({"f": lines}))


def random_operand(rng, op, ty, w):
    if op in rc.FROM_INTEGER:
        return rng.getrandbits(w) >> rng.randrange(w)
    # Most random exponents are far out of range. Use the exponents near the integer range.
    f = FORMATS[ty]
    e = min(max(f.bias + rng.randrange(-3, w + 3), 0), f.top)
    return rng.getrandbits(1) << f.width - 1 | e << f.frac | rng.getrandbits(f.frac)


class Table(unittest.TestCase):
    """The Python functions and the expected results of convert_cases.py against the independent references."""

    def test_rows(self):
        """29C04 to 29C06: each boundary of the table."""
        self.assertEqual({r[0] for r in ROWS}, set(rc.KEYS))
        for op, ty, w, x, want in ROWS:
            source, out = (w, size(ty)) if op in rc.FROM_INTEGER else (size(ty), w)
            x %= 1 << source
            want = None if want is None else want % (1 << out)
            with self.subTest(op=op, ty=ty, w=w, x=hex(x)):
                self.assertEqual(rc.apply(op, FORMATS[ty], w, x), want)
                self.assertEqual(reference(op, ty, w, x), want)

    def every_operand(self, ty):
        for op in (*rc.TO_INTEGER, *rc.SATURATING):
            for w in (8, 32):
                bad = [x for x in range(1 << 16) if rc.apply(op, FORMATS[ty], w, x) != reference(op, ty, w, x)]
                self.assertEqual(bad, [], (ty, op, w))

    def test_all_f16_operands(self):
        self.every_operand("f16")

    def test_all_bf16_operands(self):
        self.every_operand("bf16")

    def test_random_operands(self):
        rng = random.Random(29)
        for ty in FORMATS:
            for op in rc.KEYS:
                for _ in range(300):
                    w = rng.choice((1, 8, 16, 24, 32, 64))
                    x = random_operand(rng, op, ty, w)
                    self.assertEqual(rc.apply(op, FORMATS[ty], w, x), reference(op, ty, w, x), (op, ty, w, hex(x)))

    def test_the_saturating_result_refines_the_ordinary_one(self):
        """29C05: the two are equal where the ordinary conversion is defined. The converse has a poison result."""
        for op, ty, w, x, want in ROWS:
            if op in rc.TO_INTEGER:
                other = rc.apply(op + "_SAT", FORMATS[ty], w, x)
                self.assertIsNotNone(other)
                if want is not None:
                    self.assertEqual(other, want % (1 << w))

    def test_the_expected_verdicts(self):
        """Each expected verdict, by an executor that has no code of the product, also for the pairs of stage 29-C."""
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED) or name in convert_cases.OPEN:
                with self.subTest(name):
                    self.assertEqual(float_model.verdict(old, new), want or PROVED)
        guarded = {name: float_model.verdict(old.split("\n"), new.split("\n")) for name, (old, new, _) in convert_cases.GUARDED.items()}
        self.assertEqual(guarded, {name: want for name, (*_, want) in convert_cases.GUARDED.items()})

    def test_each_case_of_the_ledger_has_a_pair(self):
        """The IDs of the pairs are those of the ledger. Only the pair with the fact of an edge is in another stage."""
        rows = {f"{i}.{c}": set(row["kind"].split()) for i, item in LEDGER.items() if re.fullmatch("29C0[1-7]", i)
                for c, row in item["cases"].items()}
        found = {}
        for ids, _, _, want in CASES.values():
            for x in ids:
                found.setdefault(x, set()).add(dict(PROVED="P", REFUTED="R").get(want))
        self.assertEqual(set(rows) - {"29C07.guarded"}, set(found))
        for x, kinds in found.items():
            self.assertLessEqual(rows[x], kinds, x)


class Rules(unittest.TestCase):
    """`region_convert.rule` gives a term only if its side condition is true. Lean checks the term again."""

    def trip(self, back, there, v, f, mask=None):
        x = ["in", 0, v]
        nodes = []
        if mask is not None:
            nodes.append(["G_AND", [v], [x, ["lit", v, format(mask, f"0{(v + 3) // 4}x")]]])
            x = ["n", 0, 0]
        k = len(nodes)
        nodes += [[there, [f], [x]], [back, [v], [["n", k, 0]]]]
        return rc.rule(nodes, ["n", k + 1, 0], x)

    def test_the_width_is_the_fact(self):
        for f, limit in (16, 11), (32, 24), (64, 53):
            for sat in ("", "_SAT"):
                self.assertIn("trip_width", self.trip("G_FPTOUI" + sat, "G_UITOFP", limit, f))
                self.assertIsNone(self.trip("G_FPTOUI" + sat, "G_UITOFP", limit + 1, f))
                self.assertIn("trip_width", self.trip("G_FPTOSI" + sat, "G_SITOFP", limit + 1, f))
                self.assertIsNone(self.trip("G_FPTOSI" + sat, "G_SITOFP", limit + 2, f))

    def test_the_mask_is_the_fact(self):
        self.assertIn("trip_masked", self.trip("G_FPTOUI", "G_UITOFP", 32, 32, 1 << 24))
        self.assertIsNone(self.trip("G_FPTOUI", "G_UITOFP", 32, 32, (1 << 24) + 1))
        # The mask is small but it keeps the sign bit.
        self.assertIsNone(self.trip("G_FPTOSI", "G_SITOFP", 32, 32, 1 << 31))
        self.assertIsNone(self.trip("G_FPTOUI", "G_UITOFP", 32, 32))

    def test_a_user_of_the_result(self):
        """The rule goes through a resize and a strict binary operation, and through no other operation."""
        def under(op, out, *more):
            x = ["in", 0, 16]
            nodes = [["G_SITOFP", [32], [x]], ["G_FPTOSI", [16], [["n", 0, 0]]],
                     [op, [out], [["n", 1, 0], *more]], [op, [out], [x, *more]]]
            return rc.rule(nodes, ["n", 2, 0], ["n", 3, 0])
        self.assertIn("mono1 (f := resizeVal false) rfl (refineEq", under("G_ZEXT", 32))
        self.assertIn("mono1 (f := resizeVal true) rfl (refineEq", under("G_SEXT", 32))
        self.assertIn("refineBin .xor (refineEq", under("G_XOR", 16, ["in", 1, 16]))
        self.assertIsNone(under("G_UDIV", 16, ["in", 1, 16]))

    def through_bfloat(self, back, there, v, mask=None, **changed):
        """The nodes of a bf16 round trip. `changed` replaces nodes of the sequence, by number."""
        def lit(value, w=32):
            return ["lit", w, format(value, f"0{(w + 3) // 4}x")]
        x, first = ["in", 0, v], []
        if mask is not None:
            first, x = [["G_AND", [v], [x, lit(mask, v)]]], ["n", 0, 0]

        def n(k):
            return ["n", len(first) + k, 0]
        nodes = [[there, [32], [x]], ["G_ADD", [32], [n(0), lit(0x7FFF)]], ["G_LSHR", [32], [n(0), lit(16)]],
                 ["G_AND", [32], [n(2), lit(1)]], ["G_ADD", [32], [n(1), n(3)]], ["G_LSHR", [32], [n(4), lit(16)]],
                 ["G_TRUNC", [16], [n(5)]], ["G_ZEXT", [32], [n(6)]], ["G_SHL", [32], [n(7), lit(16)]], [back, [v], [n(8)]]]
        for k, node in changed.items():
            nodes[int(k[1:])] = node
        return rc.rule(first + nodes, n(9), x)

    def test_bf16(self):
        """29C07: the limit of bf16 is 2^8, not the limit of the binary32 value in the sequence."""
        for there, back, limit in ("G_UITOFP", "G_FPTOUI", 8), ("G_SITOFP", "G_FPTOSI_SAT", 9):
            self.assertIn("trip_bfloat_width", self.through_bfloat(back, there, limit))
            self.assertIsNone(self.through_bfloat(back, there, limit + 1))
        self.assertIn("trip_bfloat_masked", self.through_bfloat("G_FPTOSI", "G_SITOFP", 16, 256))
        self.assertIsNone(self.through_bfloat("G_FPTOSI", "G_SITOFP", 16, 257))
        # Another constant or another operand is not this sequence.
        x = ["n", 0, 0]
        for changed in (dict(_1=["G_ADD", [32], [x, ["lit", 32, "00008000"]]]), dict(_8=["G_SHL", [32], [["n", 7, 0], ["lit", 32, "0000000f"]]]),
                        dict(_2=["G_LSHR", [32], [["in", 1, 32], ["lit", 32, "00000010"]]]), dict(_4=["G_ADD", [32], [["n", 1, 0], x]]),
                        dict(_7=["G_SEXT", [32], [["n", 6, 0]]])):
            self.assertIsNone(self.through_bfloat("G_FPTOUI", "G_UITOFP", 8, **changed), changed)

    def test_the_signs_must_agree(self):
        self.assertIsNone(self.trip("G_FPTOSI", "G_UITOFP", 8, 32))
        self.assertIsNone(self.trip("G_FPTOUI", "G_SITOFP", 8, 32))

    def test_no_rule_from_the_saturating_to_the_ordinary_conversion(self):
        nodes = [[op, [8], [["in", 0, 32]]] for op in ("G_FPTOSI", "G_FPTOSI_SAT", "G_FPTOUI_SAT")]
        self.assertIn("saturate", rc.rule(nodes, ["n", 0, 0], ["n", 1, 0]))
        self.assertIsNone(rc.rule(nodes, ["n", 1, 0], ["n", 0, 0]))
        self.assertIsNone(rc.rule(nodes, ["n", 0, 0], ["n", 2, 0]))


class Import(unittest.TestCase):
    def keys(self, lines):
        return [i["opKey"] for i in body(lines)["instrs"]]

    def reasons(self, lines):
        return set(floats.unknowns(body(lines)))

    def test_only_the_reader_of_the_formats_writes_a_conversion(self):
        """A graph has no FP types, so a conversion that families/floats.py did not read has no meaning."""
        for key in rc.KEYS:
            self.assertFalse(families.modeled(key))
            self.assertTrue(families.exact(key))
            self.assertNotIn(key, families.listed())

    def test_the_operation_of_each_format(self):
        """29C06: an integer that binary32 does not hold has one site for bf16. No other conversion has a site."""
        for op in rc.KEYS:
            for ty in ("f16", "f32", "f64"):
                source, out = ("i32", ty) if op in rc.FROM_INTEGER else (ty, "i32")
                with self.subTest(op=op, ty=ty):
                    lines = conversion(op, source, out)
                    self.assertEqual([k for k in self.keys(lines) if k.startswith(op)], [op])
                    self.assertEqual(self.reasons(lines), set())
        for w, site in (8, False), (16, False), (24, False), (25, True), (32, True), (64, True):
            found = body(conversion("G_UITOFP", f"i{w}", "bf16") if w != 25 and w != 24 else convert_cases.function(
                "i32", f"%5:_(i{w}) = G_TRUNC %0(i32)", f"%1:_(bf16) = G_UITOFP %5(i{w})", result="%1", ty="bf16"))
            keys = [i["opKey"] for i in found["instrs"] if i["opKey"].startswith("G_UITOFP")]
            with self.subTest(w=w):
                self.assertEqual(keys, [f"G_UITOFP:i{w}:bf16" if site else "G_UITOFP"])
                self.assertEqual(region_float.floating(found), site)

    def test_a_type_without_a_format_names_the_gap(self):
        """Also for a vector. An integer operand needs no format, and `s32` is an integer there.

        A vector with a format is one conversion for each lane (integration/region_float_lanes.py). A lane has no site."""
        for op in rc.KEYS:
            for ty, want in ("s16", "fp-format-unknown"), ("i16", "fp-format-unknown"):
                source, out = ("i32", ty) if op in rc.FROM_INTEGER else (ty, "i32")
                with self.subTest(op=op, ty=ty):
                    reasons = self.reasons(["%9:_(i32) = COPY $vgpr0", f"%0:_({source}) = " + (
                        "COPY %9(i32)" if source == "i32" else "G_TRUNC %9(i32)"), f"%1:_({out}) = {op} %0({source})"])
                    self.assertTrue(any(r.startswith(want) for r in reasons), reasons)
        lines = ["%0:_(<2 x s16>) = COPY $vgpr0", "%1:_(<2 x i32>) = G_FPTOSI %0(<2 x s16>)", "$vgpr2_vgpr3 = COPY %1(<2 x i32>)"]
        self.assertTrue(self.reasons(lines))
        lines = ["%0:_(<2 x i32>) = COPY $vgpr0_vgpr1", "%1:_(<2 x bf16>) = G_SITOFP %0(<2 x i32>)", "$vgpr2 = COPY %1(<2 x bf16>)"]
        self.assertTrue(self.reasons(lines) - {"nondeterministic-value"})
        lines = ["%0:_(<2 x f32>) = COPY $vgpr0_vgpr1", "%1:_(<2 x i32>) = G_FPTOSI %0(<2 x f32>)", "$vgpr2_vgpr3 = COPY %1(<2 x i32>)"]
        self.assertEqual((self.keys(lines).count("G_FPTOSI"), self.reasons(lines)), (2, set()))

    def test_a_flag_or_an_undef_operand_is_refused(self):
        # `nneg` has a meaning (integration/float_flags.py). The flag `contract` has none for a conversion.
        lines = ["%0:_(i32) = COPY $vgpr0", "%1:_(f32) = contract G_UITOFP %0(i32)", "$vgpr0 = COPY %1(f32)"]
        self.assertTrue(any(r.startswith("fp-flags") for r in self.reasons(lines)))
        lines[1] = "%1:_(f32) = G_UITOFP undef %0(i32)"
        self.assertTrue(any(r.startswith("fp-undef-operand") for r in self.reasons(lines)))
        # An undef operand is the first reason. A form that is not the usual one is the reason before the flags.
        lines[1] = "%1:_(f32) = contract G_UITOFP undef %0(i32)"
        self.assertEqual(self.reasons(lines), {"fp-undef-operand: G_UITOFP"})
        lines[1] = "%1:_(f32) = contract G_UITOFP %0(i32), implicit $mode"
        self.assertEqual(self.reasons(lines), {"unmodeled-opcode", "physical-register-read"})

    def test_the_type_of_the_integer(self):
        """A type that is no integer is `unmodeled-type`. A width that the evaluator does not have is `operand-type`."""
        for op in rc.KEYS:
            for ty, want in ("f32", "unmodeled-type"), ("bf16", "unmodeled-type"), ("i65", "operand-type"), ("i128", "operand-type"), (
                    "i512", "operand-type"), ("i64", None):
                source, out = (ty, "f64") if op in rc.FROM_INTEGER else ("f64", ty)
                with self.subTest(op=op, ty=ty):
                    self.assertEqual(self.reasons([f"%0:_({source}) = G_IMPLICIT_DEF", f"%1:_({out}) = {op} %0({source})"]) - {
                        "nondeterministic-value"}, {want} - {None})

    def test_open_pairs(self):
        """The import of the pairs without a verdict."""
        _, old, new, _ = CASES["unused_s16"]
        region_float.program_of(fx.module({"f": old}), "f")
        with self.assertRaisesRegex(region_program.Unsupported, "fp-format-unknown"):
            region_float.program_of(fx.module({"f": new}), "f")
        # The FP program has a meaning for a choice before a conversion. The program without sites has not.
        _, old, new, _ = CASES["si_through_f64"]
        for lines in (old, new):
            region_float.program_of(fx.module({"f": lines}), "f")
        region_program.Program(body(old))
        with self.assertRaises(region_program.Unsupported):
            region_program.Program(body(new))
        # Both programs of the guarded round trip have a meaning. Only the fact of the edge is missing.
        for name, (old, new, _) in convert_cases.GUARDED.items():
            for text in (old, new):
                with self.subTest(name=name):
                    region_program.Program(floats.graph("f", text=fx.module({"f": text}, legalized=False)))

    def test_the_environment(self):
        """The rounding mode counts. A denormal mode has no effect (`toInt_small`, `fromInteger_normal`), if the text states it."""
        for name, (*_, want) in ENVIRONMENTS.items():
            for op, source, ty in ("G_SITOFP", "i32", "f32"), ("G_FPTOUI", "bf16", "i32"), ("G_UITOFP", "i32", "bf16"), ("G_FPTOSI_SAT", "f64", "i8"):
                with self.subTest(name=name, op=op, source=source):
                    found = floats.unknowns(floats.graph("f", text=in_environment(name, conversion(op, source, ty))))
                    if want:
                        self.assertTrue(any(r.startswith(want) for r in found), found)
                    else:
                        self.assertLessEqual(set(found), {"nondeterministic-value"})
        # A dump without the IR function does not show the attributes.
        text = fx.module({"f": conversion("G_SITOFP", "i32", "f32")})
        dump = text[text.index("---\nname:"):]
        self.assertRegex(float_env.gap(dump, "f", integer=True), "^fp-environment-unknown")
        with self.assertRaisesRegex(mir.Unsupported, "target-unknown"):
            floats.graph("f", text=dump)

    def test_a_precision_conversion_still_needs_the_default_environment(self):
        """The rule for integers does not go to G_FPEXT and G_FPTRUNC in the same function."""
        lines = ["%0:_(f32) = COPY $vgpr0", "%1:_(i32) = G_FPTOSI %0(f32)", "%2:_(f16) = G_FPTRUNC %0(f32)",
                 "%3:_(i32) = G_FPTOSI %2(f16)", "$vgpr4 = COPY %1(i32)", "$vgpr5 = COPY %3(i32)"]
        found = {i["opKey"].split(":")[0]: (i["effects"] or {}).get("unknowns", []) for i in floats.graph("f", text=in_environment(
            "f32_flush", lines))["instrs"] if i["opKey"].startswith("G_FPT")}
        self.assertEqual(found["G_FPTOSI"], [])
        self.assertTrue(found["G_FPTRUNC"][0].startswith("fp-environment"), found)
        # Without the operation that needs the environment, the function has a meaning.
        alone = floats.graph("f", text=in_environment("f32_flush", [lines[0], lines[1], lines[4]]))
        self.assertEqual(floats.unknowns(alone), [])

    def test_a_refused_function_keeps_a_gap(self):
        """A conversion with a bf16 side has its sequence or its site next to the gap of G_FPTRUNC, and each block has each instruction."""
        lines = ["%0:_(f32) = COPY $vgpr0", "%1:_(bf16) = G_FPTRUNC %0(f32)", "%2:_(i32) = G_FPTOSI %1(bf16)", "%3:_(bf16) = G_SITOFP %2(i32)",
                 "%4:_(i32) = G_ZEXT %3(bf16)", "$vgpr4 = COPY %4(i32)"]
        doc = floats.graph("f", text=in_environment("f32_flush", lines))
        keys = [i["opKey"] for i in doc["instrs"]]
        self.assertTrue({"G_FPTOSI", "G_SHL", "G_SITOFP:i32:bf16"} <= set(keys), keys)
        self.assertEqual([x for b in doc["blocks"] for x in b["instrs"]], [i["id"] for i in doc["instrs"]])
        self.assertEqual([r for r in floats.unknowns(doc) if r != "nondeterministic-value"],
                         ["fp-environment: a denormal mode that is not the default one"])

    def test_one_reading(self):
        """The production graph and `region_float.program_of` have the same instructions."""
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED):
                for lines in (old, new):
                    text = fx.module({"f": lines})
                    graph = floats.graph("f", text=text)
                    kind = region_float.FPProgram if region_float.floating(graph) else region_program.Program
                    with self.subTest(name):
                        self.assertEqual(kind(graph).echo()["blocks"], region_float.program_of(text, "f").echo()["blocks"])


class Execution(unittest.TestCase):
    """The programs of the pairs on sample values."""
    # 0x801 is 2049, the first integer that f16 does not have.
    SAMPLES = (0, 1, 0x7F, 0x801, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x3C00, 0x7C00, 0x7E00, (1 << 24) - 1, 1 << 24, (1 << 24) + 1,
               0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x3FE00000, 0xBFE00000, 0x43960000, 0xC3480000, 0x7F800000, 0x7FC00000,
               (1 << 53) + 1, 0x3FF8000000000000, 0x41F0000000000000, 0xC1F0000000000000, 0x7FF0000000000000,
               0x7FF8000000000000, (1 << 64) - 1)

    def test_pairs(self):
        """A proved pair has no counterexample in the samples, and a refuted pair has one."""
        more = (0x3F800001, 0x3FFFFFFF, 0x7C01, 0xFC01, 0x7E01, 0x1010001, 0x3C00000100000001, convert_cases.TWICE, convert_cases.TWICE_BF16)
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED):
                sides = [region_float.program_of(fx.module({"f": x}), "f").at(region_float.Env()) for x in (old, new)]
                found = all(refines(*(behaviors(p, {(32, location("$vgpr0")): x % (1 << 32), (32, location("$vgpr1")): x >> 32,
                                                    (64, location("$vgpr0_vgpr1")): x}) for p in sides)) for x in (*self.SAMPLES, *more))
                with self.subTest(name):
                    self.assertEqual(found, want == PROVED)

    def test_witnesses(self):
        """Each named operand is a counterexample itself. `test_pairs` can stop at another one."""
        for name, x in convert_cases.WITNESSES.items():
            _, old, new, want = CASES[name]
            sides = [region_float.program_of(fx.module({"f": y}), "f").at(region_float.Env()) for y in (old, new)]
            state = {(64, location("$vgpr0_vgpr1")): x} if any("$vgpr0_vgpr1" in y for y in old) else {(32, location("$vgpr0")): x}
            with self.subTest(name=name, x=hex(x)):
                self.assertEqual(want, REFUTED)
                self.assertFalse(refines(*(behaviors(p, state) for p in sides)))

    def test_two_roundings(self):
        """29C03, with the bit patterns."""
        for ty, x, middle, twice, once in (("f16", convert_cases.TWICE, 0x3F801000, 0x3C00, 0x3C01),
                                           ("bf16", convert_cases.TWICE_BF16, 0x3F808000, 0x3F80, 0x3F81)):
            f, single, double = FORMATS[ty], FORMATS["f32"], FORMATS["f64"]
            self.assertEqual(cast_value(double, single, x), middle)
            self.assertEqual((cast_value(single, f, middle), cast_value(double, f, x)), (twice, once))


class Search(unittest.TestCase):
    def test_each_pair_has_a_complete_graph(self):
        """No pair fails for a reason that is not its subject, for example two registers that overlap."""
        for name, (*_, want) in CASES.items():
            if want in (PROVED, REFUTED):
                self.assertEqual([g["unknowns"] for g in floats.graphs(name, CASES).values()], [[], []], name)

    def test_no_counterexample_for_a_correct_pair(self):
        count = 0
        for name, (_, _, _, want) in CASES.items():
            docs = floats.graphs(name, CASES)
            if (want == PROVED or name in convert_cases.OPEN) and region_program.model(docs) is region_float.FPProgram:
                with self.subTest(name):
                    sides = region_program.programs(docs)
                    self.assertIsNone(search.find_refutation(sides["old"], sides["new"], [("$vgpr0", 32), ("$vgpr0_vgpr1", 64)]))
                    count += 1
        self.assertGreater(count, 10)

    def test_the_bf16_sequences(self):
        """`bfloat_steps` and the site give the one correct rounding, and each bf16 operand."""
        rng = random.Random(7)
        for op, w in (("G_SITOFP", 24), ("G_UITOFP", 24), ("G_SITOFP", 16), ("G_UITOFP", 8), ("G_SITOFP", 8), ("G_SITOFP", 32),
                      ("G_UITOFP", 64), ("G_FPTOSI", 32), ("G_FPTOUI_SAT", 8)):
            source, out = (f"i{w}", "bf16") if op in rc.FROM_INTEGER else ("bf16", f"i{w}")
            doc = body(conversion(op, source, out))
            if w == rc.BFLOAT_INTEGER:  # the widest integer without a site
                self.assertFalse(region_float.floating(doc))
            program = region_program.programs(dict(old=doc, new=doc))["old"]
            v = size(source)
            place = (64, region_program.location("$vgpr0_vgpr1")) if v == 64 else (32, region_program.location("$vgpr0"))
            # `random_operand` gives many small integers. Each uniform operand of 24 bits has nearly all of them.
            for x in [random_operand(rng, op, "bf16", w) for _ in range(200)] + [rng.getrandbits(v) for _ in range(200)]:
                want = reference(op, "bf16", w, x)
                (end,), = [behaviors(program, {place: x})]
                with self.subTest(op=op, w=w, x=hex(x)):
                    (_, _, got), = end[2] if isinstance(end[2][0], tuple) else [(0, 0, end[2][0])]
                    self.assertEqual(got if type(got) is int else None, want)


class Lean(unittest.TestCase):
    lean = run_lean

    def test_theorems(self):
        """29C01 to 29C07: the theorems, and their axioms. The theorems about functions are about the imported programs."""
        output = self.lean("tests/RegionConvert.lean")
        self.assertEqual(output.strip().splitlines()[-1], "5 theorems here, 23 in the library")
        self.assertNotIn("sorry", output)
        audits = dict(re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, {"propext", "Classical.choice", "Quot.sound"}, name)
        table, = [json.loads(x) for x in output.splitlines() if x.startswith("{")]
        self.assertEqual(len(table), 17)
        self.assertLessEqual({"RegionConvertTest.Functions." + name for name in table}, audits.keys())
        self.assertEqual(table, {name: [region_float.program_of(fx.module({"f": x}), "f").echo() for x in CASES[name][1:3]] for name in table})

    def test_the_python_results_are_the_lean_results(self):
        """`Expr.eval` and `intValue` agree with the executor on the table and on random operands."""
        rng = random.Random(11)
        rows = [(op, FORMATS[ty], w, x) for op, ty, w, x, _ in ROWS]
        rows += [(op, FORMATS[ty], w, random_operand(rng, op, ty, w)) for op in rc.KEYS for ty in FORMATS for w in (8, 16, 32, 64) for _ in range(12)]
        text, want = [], []
        for op, f, w, x in rows:
            into = op in rc.FROM_INTEGER
            source, out = (w, f.width) if into else (f.width, w)
            x %= 1 << source
            if into:
                text.append(f"some (intValue {rc.lean(rc.signed(op))} {w} {f.lean} {x})")
                want.append(rc.apply(op, f, w, x))
            if f.name != "bf16":
                text.append(f"shown (({rc.SHAPES[op][1].format(f'(.lit {x}#{source})')} : Expr {out}).eval start)")
                want.append(rc.apply(op, f, w, x))
        out = self.lean(text="import GMIR\nopen GMIR Lean\nset_option maxRecDepth 100000\n"
                        "def start : Env := ⟨fun _ _ => .poison, fun _ _ => ⟨0, 0⟩⟩\n"
                        "def shown {w : Nat} : Value w → Option Nat\n  | .poison => none\n  | .val x => some x.toNat\n" + "".join(
                            f"#eval IO.println (toJson ([{', '.join(text[k:k + 200])}] : List (Option Nat))).compress\n" for k in range(0, len(text), 200)))
        got = [x for line in out.splitlines() for x in json.loads(line)]
        self.assertGreater(len(got), 700)
        self.assertEqual([t for t, g, w in zip(text, got, want, strict=True) if g != w], [])

    def test_the_strategy_needs_a_bound(self):
        """29C07: `roundTrip` proves a trip with a bound from a premise, a shift or an extension. One bit more stays open."""
        def lit(w, v):
            return ["lit", w, format(v, f"0{(w + 3) // 4}x")]

        def n(k):
            return ["n", k, 0]
        x, statements = ["in", 0, 32], {}
        for sign in "US":
            for sat in ("", "_SAT"):
                there, back = f"G_{sign}ITOFP", f"G_FPTO{sign}I{sat}"
                for limit, want in (1 << 24, True), ((1 << 24) + 2, False):
                    nodes = [["G_ICMP:ult", [1], [x, lit(32, limit)]], [there, [32], [x]], [back, [32], [n(1)]], ["require", [32], [n(0), n(2)]]]
                    statements[f"premise_{sign}{sat}_{limit}"] = [32], nodes, [[n(3), x]], want
                for k, want in (8, True), (7, False) if sign == "U" else (6, False):
                    nodes = [["G_LSHR", [32], [x, lit(32, k)]], [there, [32], [n(0)]], [back, [32], [n(1)]]]
                    statements[f"shift_{sign}{sat}_{k}"] = [32], nodes, [[n(2), n(0)]], want
        text = "import GMIR\nopen GMIR\n"
        for name, (inputs, nodes, outputs, want) in statements.items():
            dag = dict(inputs=inputs, guard=["true"], nodes=nodes, outputs=outputs)
            self.assertTrue(rc.trip_candidate(dag, None))
            part = proof.statement(dag).replace("import GMIR\n", "").replace("open GMIR\n", "") + rc.trip_theorem(dag)
            if not want:
                part = part.replace("  roundTrips\n", "  fail_if_success (roundTrips; done)\n  all_goals sorry\n")
            text += f"namespace C_{name}\n{part}\nend C_{name}\n"
        self.assertEqual(self.lean(text=text).count("declaration uses"), sum(not c[3] for c in statements.values()))


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 8

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in CASES.items() if c[3] == want))
        self.refused(*(n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED)))
        self.assertEqual({n for n, c in CASES.items() if c[3] is None}, convert_cases.OPEN)

    def item(self, name):
        """Each case of the item, with each kind of the ledger. A proof and a refutation both have a strict replay."""
        for case, row in LEDGER[name]["cases"].items():
            if (name, case) != ("29C07", "guarded"):
                for kind in row["kind"].split():
                    want = dict(P=PROVED, R=REFUTED)[kind]
                    self.decided(want, *self.of(f"{name}.{case}", want))

    def test_29c01(self):
        self.item("29C01")

    def test_29c02(self):
        self.item("29C02")

    def test_29c03(self):
        self.item("29C03")

    def test_29c04(self):
        self.item("29C04")

    def test_29c05(self):
        self.item("29C05")

    def test_29c06(self):
        self.item("29C06")

    def test_29c07(self):
        self.item("29C07")

    def test_each_refutation_has_a_state(self):
        """The refutation of two roundings excludes each execution of the source."""
        for name in ("round_twice_f16", "round_once_bf16", "twice_bf16"):
            with self.subTest(name):
                doc = json.loads((self.evidence(name) / "refutation.json").read_text())
                self.assertEqual(doc["ends"]["old"], dict(kind="returns", fuel=1, every=True))

    def test_the_rules(self):
        """An integer site has a production case for a partner and for a constant, and a trip through `f64` for the pair rule."""
        for name, rules in dict(site_and_masks={"site"}, tie_6={"constant"}, trip_f32_f64={"extend", "truncate"},
                                trip_bf16_f64={"extend", "truncate"}).items():
            with self.subTest(name):
                self.assertLessEqual(rules, set(self.steps(name)))


@fx.real_library_check
class Contexts(unittest.TestCase):
    """Pairs with their own environment, and the pairs of stage 29-C."""

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name)
        jobs = {}
        for name in ENVIRONMENTS:
            jobs[name] = [in_environment(name, x, name) for x in CASES["fact_mask_ui"][1:3]]
        jobs["flush_refuted"] = [in_environment("f32_flush", x, "flush_refuted") for x in CASES["si_or_ui_i32_f32"][1:3]]
        jobs["guarded"] = [fx.module({n: c[k] for n, c in convert_cases.GUARDED.items()}, legalized=False) for k in (0, 1)]
        found = each(lambda name: run_texts(root / name, jobs[name]), jobs)
        cls.enterClassContext(slot())
        cls.rows = {n: r for rows, _ in found for n, r in rows.items()}
        cls.replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for _, more in found for x in more}

    def test_environments(self):
        """29C04 to 29C07 with a denormal mode: the same verdict. Another rounding environment has none."""
        wanted = {**{n: PROVED if want is None else want for n, (*_, want) in ENVIRONMENTS.items()}, "flush_refuted": REFUTED}
        for name, want in wanted.items():
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                if want in (PROVED, REFUTED):
                    self.assertEqual((row["status"], row["function"]["status"]), (want, want), row)
                    self.assertEqual((again["status"], again["function"]["status"]), ("ACCEPTED", want))
                    self.assertEqual(row["function"]["axioms"], AXIOMS)
                else:
                    self.assertEqual((row["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2, row)
                    self.assertNotIn((row["function"] or {}).get("status"), (PROVED, REFUTED), row)
                    self.assertTrue(row["reason"].startswith(want), row)

    def test_a_guarded_trip_has_no_wrong_verdict(self):
        """29C07.guarded WAITS FOR 29-C. Until then the pair can have no verdict, and it never has the opposite one."""
        for name, (*_, want) in convert_cases.GUARDED.items():
            with self.subTest(name):
                self.assertNotEqual(self.rows[name]["status"], REFUTED if want == PROVED else PROVED)
                self.assertEqual(self.rows[name]["status"], self.replays[name]["claim"]["status"])
        # The alignment does not pair the blocks of this pair, so no step asks for the edge fact yet.
        self.assertEqual(self.rows["guarded_phi"]["reason"], "route-mismatch")
        for name in ("guarded_phi", "guarded_phi_wide"):
            row = self.rows[name]
            self.assertNotIn(row["status"], (PROVED, REFUTED, "NO_GMIR_CHANGE"), row)
            self.assertNotIn((row["function"] or {}).get("status"), (PROVED, REFUTED), row)


@fx.real_library_check
class Forgery(Forged, unittest.TestCase):
    cases = CASES

    def test_forged_integer_constant(self):
        """The result of two roundings in the place of one."""
        def twice(doc):
            self.step(doc, "constant")["result"] = 0x4B80

        def other_value(doc):
            self.step(doc, "constant")["value"] -= 1
        self.forged("tie_6", "composition.json", twice, other_value, lean=(twice, other_value))

    def test_forged_trip_through_f64(self):
        def other_operand(doc):
            self.step(doc, "truncate")["operand"] += 1

        def other_mate(doc):
            self.step(doc, "truncate")["mate"] += 1
        self.forged("trip_bf16_f64", "composition.json", other_operand, other_mate, lean=(other_operand, other_mate))

    def test_forged_refutation(self):
        def exact(doc):
            """Each path gives the same result for a small integer."""
            doc["inputs"] = {k: 8 for k in doc["inputs"]}
        self.forged("twice_bf16", "refutation.json", exact, lean=(exact,))


if __name__ == "__main__":
    unittest.main()
