"""Precision and integer conversions, saturation and exact round trips in the function pipeline (Phase 2.9, 29C01 to 29C07).

`Table`, `Rules`, `Import`, `Execution` and `Search` use Python only. `Compiler` gives each pair to the MachineVerifier of LLVM.
`Lean` runs tests/RegionConvert.lean, compares its programs with the import, compares the Lean functions with the Python results,
and tests the strategy `roundTrip`. `Production` runs `gmir diff` and strict replay on each pair of
convert_cases.py. A method `test_29cNN` has the acceptance ID 29CNN. `Forgery` changes evidence and expects a rejection.

The expected results are in convert_cases.py. float_reference.py and float_model.py share no code with the product.
"""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import convert_cases
import float_arith_cases
from convert_cases import ROWS, conversion, size
import families
import float_env
import float_model
import float_reference as ref
import mir
import proof
import region_convert as rc
import region_float
import region_program
from float_format import FORMATS, cast_value
from region_choice import refines
from explicit_semantics import behaviors
from region_program import location
from slots import each, slot
from test_flags import AXIOMS
from float_cases import declared
from float_verdicts import PROVED, REFUTED, Forged, Verdicts, rejected, run_lean, run_legal
from test_float_inventory import compiler, need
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
    text = declared(fx.module({function: lines}, legalized=False)).replace("attributes #0 = { ", f"attributes #0 = {{ {attribute} ")
    if off:
        mode = "machineFunctionInfo:\n  mode:\n" + "".join(f"    {k}: false\n" for k in off)
        text = text.replace("body:             |", mode + "body:             |")
        assert mode in text
    return text


def body(lines):
    return floats.graph("f", text=fx.module({"f": lines}))


def entry(name):
    """The input registers of a pair and their widths, from the comparison contract, as `gmir diff` gives them to the search."""
    from test_symbolic import pair as project_pair

    _, found = project_pair([fx.module({name: body}) for body in CASES[name][1:3]], name)
    return [(x["location"], region_program.width(x["type"])) for x in found["entry"]["inputs"]]


def constants_read(name):
    """(opcode, type and bits of the operand, result type) for each operation of a pair that reads a constant."""
    found = set()
    for lines in CASES[name][1:3]:
        text = "\n".join(lines)
        for register, ty, value in re.findall(r"(%\w+):_\((\w+)\) = G_F?CONSTANT \w+ (\S+)", text):
            bits = int(value[3:], 16) if value.startswith("f0x") else int(value) % (1 << size(ty))
            found |= {(op, ty, bits, out) for out, op in re.findall(rf"%\w+:_\((\w+)\) = (G_\w+) {register}\({ty}\)", text)}
    return found


# BF16 has eight significant bits. 257 ties to 256, while 259 ties to 260.
BF16_CASES = {
    "signed_tie_even": ("G_SITOFP", 24, 257, 0x4380),
    "unsigned_tie_odd": ("G_UITOFP", 24, 259, 0x4382),
    "negative_minimum": ("G_SITOFP", 16, 0x8000, 0xc700),
    "unsigned_byte": ("G_UITOFP", 8, 255, 0x437f),
    "signed_byte": ("G_SITOFP", 8, 255, 0xbf80),
    "signed_maximum_rounds_up": ("G_SITOFP", 32, 0x7fffffff, 0x4f00),
    "unsigned_maximum_rounds_up": ("G_UITOFP", 64, 0xffffffffffffffff, 0x5f80),
    "negative_fraction": ("G_FPTOSI", 32, 0xbfe0, 0xffffffff),
    "nan_saturates_to_zero": ("G_FPTOUI_SAT", 8, 0x7fc1, 0),
}


def conversion_input(name):
    """One operand of a named conversion. The first missing integer has one bit beyond the significand."""
    x = convert_cases.WITNESSES.get(name, 1)
    if name.startswith("narrow_f64_"):
        x = 0x3ff0000000000001  # the low fraction bit disappears
    elif "_from_sat_" in name:
        ty = name.split("_")[3]
        x = {"f16": 0x7c00, "bf16": 0x7f80, "f32": 0x7f800000, "f64": 0x7ff0000000000000}[ty]
    elif name.startswith(("si_or_ui_", "ui_or_si_", "mixed_sub_")):
        width = int(name.split("_")[3][1:]) if "_or_" in name else 32
        x = 1 << (width - 1)
    elif name.endswith("_wide") or name in ("trip_ui_i32_f32", "trip_si_i32_f32", "trip_si_i16_f16",
                                             "trip_si_i16_bf16", "trip_ui_i64_f64"):
        precision = 8 if "bf16" in name else 11 if "f16" in name else 53 if "f64" in name else 24
        x = (1 << precision) + 1
        if name == "fact_shift_wide":
            x <<= 7
    else:
        x = {"si_to_ui": 0xbf800000, "sat_s_modular": 0x43000000, "sat_u_modular": 0x43800000,
             "half_i64_zext": 0xbc00, "bf16_or_f16": 0x3c00, "twice_bf16": 0x1010001,
             "sext_ui": 0x8000, "bf16_sext_ui": 0x80}.get(name, x)
    return {"$vgpr0": x, "$vgpr0_vgpr1": x, "$vgpr1": 0}


class Table(unittest.TestCase):
    """The Python functions and the expected results of convert_cases.py against the independent references."""

    def test_rows(self):
        """29C04 to 29C06: each boundary of the table."""
        self.assertEqual({r[1] for r in ROWS}, set(rc.KEYS))
        for purpose, op, ty, w, x, want in ROWS:
            source, out = (w, size(ty)) if op in rc.FROM_INTEGER else (size(ty), w)
            x %= 1 << source
            want = None if want is None else want % (1 << out)
            with self.subTest(purpose=purpose, op=op, ty=ty, w=w, x=hex(x)):
                self.assertEqual(rc.apply(op, FORMATS[ty], w, x), want)
                self.assertEqual(reference(op, ty, w, x), want)

    def test_the_limits_are_neighbors(self):
        """29C04.limits: no pattern is between the last value in range and the first one out of range."""
        self.assertEqual([row for row in convert_cases.LIMITS if row[5] != row[3] + 1], [])
        self.assertLessEqual({(s, w) for s in "SU" for w in (8, 16, 32, 64)}, {row[:2] for row in convert_cases.LIMITS})

    def test_each_frozen_vector_is_a_production_pair(self):
        """The operand of each frozen vector of 29C01 to 29C06 is a constant in a pair with a verdict."""
        found = set().union(*(constants_read(name) for name, (*_, want) in CASES.items() if want in (PROVED, REFUTED)))
        rows = [r for r in json.loads((fx.ROOT / "docs/phase29/ledger.json").read_text())["vectors"] if re.match("29C0[1-6]", r[0])]
        self.assertGreater(len(rows), 35)
        missing = []
        for row in rows:
            _, name, args, _ = row
            if name == "convert":
                a, b, x = args
                key = convert_cases.resize(a, b), a, int(x, 16), b
            elif name == "to_int":
                s, w, a, x, *sat = args
                key = f"G_FPTO{'S' if s else 'U'}I{'_SAT' if sat else ''}", a, int(x, 16), f"i{w}"
            else:
                s, w, b, x = args
                key = f"G_{'S' if s else 'U'}ITOFP", f"i{w}", x, b
            if key not in found:
                missing.append(row)
        self.assertEqual(missing, [])

    def test_f16_negative_limit(self):
        """Signed i8 truncation accepts -128.875, but -129 is poison or saturates to -128."""
        self.assertEqual(rc.apply("G_FPTOSI", FORMATS["f16"], 8, 0xd807), 0x80)
        self.assertIsNone(rc.apply("G_FPTOSI", FORMATS["f16"], 8, 0xd808))
        self.assertEqual(rc.apply("G_FPTOSI_SAT", FORMATS["f16"], 8, 0xd808), 0x80)

    def test_bf16_negative_limit(self):
        """Unsigned truncation accepts -0.99609375, but -1 is poison or saturates to zero."""
        self.assertEqual(rc.apply("G_FPTOUI", FORMATS["bf16"], 8, 0xbf7f), 0)
        self.assertIsNone(rc.apply("G_FPTOUI", FORMATS["bf16"], 8, 0xbf80))
        self.assertEqual(rc.apply("G_FPTOUI_SAT", FORMATS["bf16"], 8, 0xbf80), 0)

    def test_integer_sign_bit(self):
        """The same i1 bit denotes -1 when signed and +1 when unsigned."""
        self.assertEqual(rc.apply("G_SITOFP", FORMATS["f64"], 1, 1), 0xbff0000000000000)
        self.assertEqual(rc.apply("G_UITOFP", FORMATS["f64"], 1, 1), 0x3ff0000000000000)

    def test_f16_overflow(self):
        self.assertEqual(rc.apply("G_FPTOSI", FORMATS["f16"], 8, 0x57ff), 127)
        self.assertIsNone(rc.apply("G_FPTOSI", FORMATS["f16"], 8, 0x5800))
        self.assertEqual(rc.apply("G_FPTOSI_SAT", FORMATS["f16"], 8, 0x5800), 127)

    def test_bf16_overflow(self):
        self.assertEqual(rc.apply("G_FPTOUI", FORMATS["bf16"], 8, 0x437f), 255)
        self.assertIsNone(rc.apply("G_FPTOUI", FORMATS["bf16"], 8, 0x4380))
        self.assertEqual(rc.apply("G_FPTOUI_SAT", FORMATS["bf16"], 8, 0x4380), 255)

    def test_exact_and_rounded_integers(self):
        for purpose, (op, w, x, want) in BF16_CASES.items():
            self.assertEqual(rc.apply(op, FORMATS["bf16"], w, x), want, purpose)
            self.assertEqual(reference(op, "bf16", w, x), want, purpose)

    def test_the_saturating_result_refines_the_ordinary_one(self):
        """29C05: the two are equal where the ordinary conversion is defined. The converse has a poison result."""
        for purpose, op, ty, w, x, want in ROWS:
            if op in rc.TO_INTEGER:
                other = rc.apply(op + "_SAT", FORMATS[ty], w, x)
                self.assertIsNotNone(other, purpose)
                if want is not None:
                    self.assertEqual(other, want % (1 << w), purpose)

    def test_the_expected_verdicts(self):
        """The first missing integer in binary32 reaches the conversion only under the wider guard."""
        for name, (old, new, want) in convert_cases.GUARDED.items():
            self.assertEqual(float_model.allows(old.splitlines(), new.splitlines(), {"$vgpr0": 0x1000001}), want == PROVED, name)
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED) or name in convert_cases.OPEN:
                with self.subTest(name):
                    self.assertEqual(float_model.allows(old, new, conversion_input(name)), want != REFUTED)

    def test_each_case_of_the_ledger_has_a_pair(self):
        """The IDs of the pairs are those of the ledger. `Contexts` has the pair with the fact of an edge."""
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
        """Original MIR conversions require floats.project. The checked UBYTE expansion runs after projection."""
        for key in rc.KEYS:
            self.assertEqual(families.split(key)[0].derived, "floats")
            self.assertFalse(families.modeled(key))
            self.assertTrue(families.exact(key))
            self.assertNotIn(key, families.listed())

    def test_documented_conversion_paths(self):
        """Keep the original MIR format checks distinct from the checked binary32 expansion."""
        doc = fx.ROOT / families.conversions.FAMILY.document
        reading = doc.read_text().split("## Reading\n", 1)[1].partition("\n## ")[0]
        original, expansion = reading.split("\n\n")[:2]
        expansion = " ".join(expansion.split())
        for term in ("floats", "`project`", "environment", "`f16`", "`bf16`", "`f32`", "`f64`"):
            self.assertIn(term, original)
        for term in ("G_AMDGPU_CVT_F32_UBYTE0", "G_AMDGPU_CVT_F32_UBYTE3", "only `G_UITOFP`",
                     "single `i32` result", "`f32`", "binary32", "ubyte_steps", "strict replay", "fp-format-unknown"):
            self.assertIn(term, expansion)
        for link in re.findall(r"\]\(([^)]+)\)", reading):
            self.assertTrue((doc.parent / link.partition("#")[0]).is_file(), link)

        for selector in range(4):
            op = families.target_operation(f"G_AMDGPU_CVT_F32_UBYTE{selector}")
            self.assertEqual(op.signatures, ((("i32",), ("i32",)), (("f32",), ("i32",))))
            self.assertEqual(op.steps[-1][0], "G_UITOFP")
            self.assertEqual(op.theorem, f"GMIR.AMDGPUGMIR.ubyte_steps {selector}")

        before_keys = Path(rc.__file__).read_text().split("\nKEYS =", 1)[0]
        comment = "\n".join(line for line in before_keys.splitlines() if line.startswith("#"))
        for path, text in ((families.conversions.__file__, families.conversions.__doc__), (rc.__file__, comment)):
            for term in ("floats.project", "_expansion.py", "G_UITOFP", "i32", "binary32"):
                self.assertIn(term, text, path)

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

        A vector with a format is one conversion for each lane (integration/region_float_lanes.py). A wide integer conversion to bf16 has a site for each lane."""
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
        self.assertEqual(self.reasons(lines), {"nondeterministic-value"})
        self.assertEqual(self.keys(lines).count("G_SITOFP:i32:bf16"), 2)
        lines = ["%0:_(<2 x f32>) = COPY $vgpr0_vgpr1", "%1:_(<2 x i32>) = G_FPTOSI %0(<2 x f32>)", "$vgpr2_vgpr3 = COPY %1(<2 x i32>)"]
        self.assertEqual((self.keys(lines).count("G_FPTOSI"), self.reasons(lines)), (2, set()))

    def test_a_flag_or_an_undef_operand_is_refused(self):
        # `nneg` and `contract` have a meaning (integration/float_flags.py). The flag `nofpexcept` has none.
        lines = ["%0:_(i32) = COPY $vgpr0", "%1:_(f32) = nofpexcept G_UITOFP %0(i32)", "$vgpr0 = COPY %1(f32)"]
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

    def test_a_precision_conversion_has_the_modes(self):
        """The rule for integers does not go to G_FPEXT and G_FPTRUNC in the same function: they have the modes in the key."""
        lines = ["%0:_(f32) = COPY $vgpr0", "%1:_(i32) = G_FPTOSI %0(f32)", "%2:_(f16) = G_FPTRUNC %0(f32)",
                 "%3:_(i32) = G_FPTOSI %2(f16)", "$vgpr4 = COPY %1(i32)", "$vgpr5 = COPY %3(i32)"]
        found = {i["opKey"]: (i["effects"] or {}).get("unknowns", []) for i in floats.graph("f", text=in_environment(
            "f32_flush", lines))["instrs"] if i["opKey"].startswith("G_FPT")}
        self.assertEqual(found, {"G_FPTOSI": [], "G_FPTRUNC:f32:f16:preservesign:preservesign:ieee:ieee": ["nondeterministic-value"]})
        # Without the precision conversion, the function has a meaning too.
        alone = floats.graph("f", text=in_environment("f32_flush", [lines[0], lines[1], lines[4]]))
        self.assertEqual(floats.unknowns(alone), [])

    def test_a_moded_function_keeps_its_operations(self):
        """A conversion with a bf16 side has its sequence or its site next to G_FADD, and each block has each instruction."""
        lines = ["%0:_(f32) = COPY $vgpr0", "%5:_(f32) = G_FADD %0, %0", "%1:_(bf16) = G_FPTRUNC %5(f32)", "%2:_(i32) = G_FPTOSI %1(bf16)",
                 "%3:_(bf16) = G_SITOFP %2(i32)", "%4:_(i32) = G_ZEXT %3(bf16)", "$vgpr4 = COPY %4(i32)"]
        doc = floats.graph("f", text=in_environment("f32_flush", lines))
        keys = [i["opKey"] for i in doc["instrs"]]
        self.assertTrue({"G_FPTOSI", "G_SHL", "G_SITOFP:i32:bf16"} <= set(keys), keys)
        self.assertEqual([x for b in doc["blocks"] for x in b["instrs"]], [i["id"] for i in doc["instrs"]])
        self.assertIn("G_FADD:f32:preservesign:preservesign", keys)
        self.assertFalse(set(floats.unknowns(doc)) - {"nondeterministic-value"})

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
    def test_pairs(self):
        """Each constant expression has a closed result, including poison and saturating conversions."""
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED) and "COPY $" not in "".join(old + new):
                sides = [region_float.program_of(fx.module({"f": x}), "f").at(region_float.Env()) for x in (old, new)]
                self.assertEqual(refines(*(behaviors(p, {}) for p in sides)), want == PROVED, name)

    def test_witnesses(self):
        """Each stated operand separates the pair."""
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


def environment_pairs():
    jobs = {name: [in_environment(name, x, name) for x in CASES["fact_mask_ui"][1:3]] for name in ENVIRONMENTS}
    jobs["flush_refuted"] = [in_environment("f32_flush", x, "flush_refuted") for x in CASES["si_or_ui_i32_f32"][1:3]]
    return jobs


class Compiler(unittest.TestCase):
    """LLVM accepts each function of the pairs before the legalizer. A pair that LLVM rejects is no evidence."""

    @classmethod
    def setUpClass(cls):
        need(compiler(), "the compiler of docs/phase29/captures.json (GMIR_TEST_FLOAT_LLC)")

    def refused(self, texts):
        return {k: v for k, v in each(lambda k: (k, rejected(texts[k])), texts) if v}

    def test_each_pair(self):
        """Also the pairs of 29A and 29B, which use the same fixtures, and the pairs of stage 29-C."""
        tables = dict(convert=CASES, float=floats.CASES, arith=float_arith_cases.build(), guarded={n: ((), *c) for n, c in convert_cases.GUARDED.items()})
        found = self.refused({(title, n, side): declared(fx.module({n: c[side]}, legalized=False)) for title, cases in tables.items()
                              for n, c in cases.items() for side in (1, 2)})
        # A generic operation cannot read an undefined register. The product refuses these pairs too.
        self.assertEqual(set(found), {("float", "undef_operand", 1), ("arith", "undef_add", 1)}, found)

    def test_each_environment(self):
        self.assertEqual(self.refused({(n, i): text for n, pair in environment_pairs().items() for i, text in enumerate(pair)}), {})

    def test_a_read_without_a_live_in_is_rejected(self):
        """The check sees the defect that it is for."""
        lines = [s for s in CASES["trip_f16_f32"][1] if not s.startswith("liveins")]
        self.assertIn("Using an undefined physical register", rejected(fx.module({"f": lines}, legalized=False, inputs=False)))


class Search(unittest.TestCase):
    def test_each_pair_has_a_complete_graph(self):
        """No pair fails for a reason that is not its subject, for example two registers that overlap."""
        for name, (*_, want) in CASES.items():
            if want in (PROVED, REFUTED):
                self.assertEqual([g["unknowns"] for g in floats.graphs(name, CASES).values()], [[], []], name)

    def test_the_bf16_sequences(self):
        """`bfloat_steps` and the site give the one correct rounding, and each bf16 operand."""
        for purpose, (op, w, x, want) in BF16_CASES.items():
            source, out = (f"i{w}", "bf16") if op in rc.FROM_INTEGER else ("bf16", f"i{w}")
            doc = body(conversion(op, source, out))
            if w == rc.BFLOAT_INTEGER:  # the widest integer without a site
                self.assertFalse(region_float.floating(doc))
            program = region_program.programs(dict(old=doc, new=doc))["old"]
            v = size(source)
            place = (64, region_program.location("$vgpr0_vgpr1")) if v == 64 else (32, region_program.location("$vgpr0"))
            (end,), = [behaviors(program, {place: x})]
            (_, _, got), = end[2] if isinstance(end[2][0], tuple) else [(0, 0, end[2][0])]
            self.assertEqual(got, want, purpose)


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

    def test_all_half_and_bfloat_integer_conversions(self):
        """For each 16-bit input and signedness, check truncation, poison and saturation at every destination width."""
        run_lean(self, text="""\
import GMIR
open GMIR FPConvert FloatingFold FPBits

-- Truncation gives poison exactly for NaNs and integers outside the destination range.
def classified (w : Nat) (s : Bool) {v : Nat} (x : BitVec v) : Prop :=
  let i := toInt w 0 x
  let y := sat w s i
  (truncateFP (w := w) s (.val x) = if nan x = true ∨ number s y ≠ i then .poison else .val y) ∧
  saturatingInteger w s x = (if nan x then 0 else y)

theorem classified_all (w : Nat) (s : Bool) {v : Nat} (x : BitVec v) : classified w s x := by
  unfold classified
  constructor
  · rw [truncate_eq, integer_eq]
    cases nan x <;> by_cases h : number s (sat w s (toInt w 0 x)) = toInt w 0 x <;> simp [h]
  · rfl

example (x : BitVec 16) (w : Nat) (s : Bool) :
    classified w s x ∧ classified w s (x.setWidth 32 <<< 16) := by
  rw [bfloatTo_eq]
  exact ⟨classified_all _ _ _, classified_all _ _ _⟩
""")

    def test_the_python_results_are_the_lean_results(self):
        """Lean and Python independently check the stated results of the conversion fixtures."""
        rows = ROWS + [(name, op, "bf16", w, x, expected) for name, (op, w, x, expected) in BF16_CASES.items()]
        text, want = [], []
        for purpose, op, ty, w, x, expected in rows:
            f, into = FORMATS[ty], op in rc.FROM_INTEGER
            source, out = (w, f.width) if into else (f.width, w)
            x %= 1 << source
            value = None if expected is None else expected % (1 << out)
            self.assertEqual(rc.apply(op, f, w, x), value, purpose)
            if into:
                text.append(f"some (intValue {rc.lean(rc.signed(op))} {w} {f.lean} {x})")
                want.append(value)
            if f.name != "bf16":
                text.append(f"shown (({rc.SHAPES[op][1].format(f'(.lit {x}#{source})')} : Expr {out}).eval start)")
                want.append(value)
        out = run_lean(self, text="import GMIR\nopen GMIR Lean\nset_option maxRecDepth 100000\n"
                        "def start : Env := ⟨fun _ _ => .poison, fun _ _ => ⟨0, 0⟩⟩\n"
                        "def shown {w : Nat} : Value w → Option Nat\n  | .poison => none\n  | .val x => some x.toNat\n" + "".join(
                            f"#eval IO.println (toJson ([{', '.join(text[k:k + 200])}] : List (Option Nat))).compress\n" for k in range(0, len(text), 200)))
        got = [x for line in out.splitlines() for x in json.loads(line)]
        self.assertEqual(len(got), len(text))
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
        proved, open_ = ["import GMIR\nopen GMIR\n"], ["import GMIR\nopen GMIR\n"]
        for name, (inputs, nodes, outputs, want) in statements.items():
            dag = dict(inputs=inputs, guard=["true"], nodes=nodes, outputs=outputs)
            self.assertTrue(rc.trip_candidate(dag, None))
            part = proof.statement(dag).replace("import GMIR\n", "").replace("open GMIR\n", "") + rc.trip_theorem(dag)
            (proved if want else open_).append(f"namespace C_{name}\n{part}\nend C_{name}\n")
        self.assertEqual((len(proved), len(open_)), (9, 9))
        self.assertEqual(run_lean(self, text="".join(proved)), "")
        # Each other statement fails for one reason: the limit of the integer. No other tactic is the reason.
        with tempfile.TemporaryDirectory() as tmp, slot():
            path = Path(tmp) / "Open.lean"
            path.write_text("".join(open_))
            run = subprocess.run(["lake", "env", "lean", "--json", str(path)], cwd=fx.ROOT, capture_output=True, text=True)
        self.assertEqual((run.returncode, run.stderr), (1, ""), run.stdout[:3000])
        starts = [sum(part.count("\n") for part in open_[:k]) for k in range(1, len(open_) + 1)]
        rows = [json.loads(line) for line in run.stdout.splitlines()]
        found = {}
        for row in rows:
            found.setdefault(sum(row["pos"]["line"] > n for n in starts), set()).add((row["severity"], row["data"].split("\n")[0]))
        self.assertEqual(found, {k: {("error", "tactic failed: a conversion has no bound")} for k in range(1, len(open_))})


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 8

    def test_no_counterexample_for_a_correct_pair(self):
        count = 0
        for name, (_, _, _, want) in CASES.items():
            docs = floats.graphs(name, CASES)
            if (want == PROVED or name in convert_cases.OPEN) and region_program.model(docs) is region_float.FPProgram:
                with self.subTest(name):
                    self.assertNotEqual(self.rows[name]["status"], REFUTED)
                    self.assertNotEqual(self.replays[name]["claim"]["status"], REFUTED)
                    count += 1
        self.assertGreater(count, 10)
        self.assertEqual(entry("site_and_masks"), [("$vgpr0", 32), ("$vgpr1", 32)])

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in CASES.items() if c[3] == want))
        self.check_refusals()
        self.assertEqual({n for n, c in CASES.items() if c[3] is None}, convert_cases.OPEN)

    def check_refusals(self):
        for name, (_, _, new, reason) in CASES.items():
            if reason in (PROVED, REFUTED):
                continue
            row, again = self.rows[name], self.replays[name]
            if reason != "fp-format-unknown" or row["reason"] != "unowned-node":
                self.refused(name)
                continue
            with self.subTest(name):
                # Coverage reports the unused conversion before its format diagnostic.
                self.assertEqual((row["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2)
                self.assertNotIn((row["function"] or {}).get("status"), (PROVED, REFUTED))
                self.assertFalse(again.get("function"))
                self.assertIn("_(s16) = G_SITOFP", new[3])
                coverage, mode = row["gaps"][:2]
                self.assertEqual((coverage["name"], coverage["new"], coverage["blocks"]), ("unowned-node", "bb.0/1", "coverage"))
                self.assertEqual((mode["new"], mode["blocks"]), ("bb.0/1", "function"))
                self.assertTrue(mode["name"].startswith(reason), mode)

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

    def test_resealed_fp_inputs(self):
        from test_entry_contract import reject_inputs
        reject_inputs(self, self.evidence("twice_bf16"))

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
    """Pairs with their own environment, and the pairs with a bound from a branch."""

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name)
        jobs = environment_pairs()
        jobs["guarded"] = [declared(fx.module({n: c[k] for n, c in convert_cases.GUARDED.items()}, legalized=False)) for k in (0, 1)]
        found = each(lambda name: run_legal(root / name, jobs[name], "contexts"), jobs)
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

    def test_a_trip_with_a_bound_from_a_branch(self):
        """The edge bound proves the narrow trip. Both wider trips lose precision."""
        row, again = self.rows["guarded_trip"], self.replays["guarded_trip"]
        self.assertEqual((row["status"], row["scope"], again["status"], again["function"]["status"]), (PROVED, "Function", "ACCEPTED", PROVED), row)
        self.assertEqual(row["function"]["axioms"], AXIOMS)
        for name in ("guarded_trip_wide", "guarded_phi_wide"):
            with self.subTest(name):
                wide, again = self.rows[name], self.replays[name]
                self.assertEqual((wide["status"], wide["scope"], wide["basis"]), (REFUTED, "Function", "function-refutation"))
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                 ("ACCEPTED", REFUTED, REFUTED))

    def test_a_guarded_trip_has_no_wrong_verdict(self):
        """The narrow PHI pair still needs an alignment for the edge fact."""
        for name, (*_, want) in convert_cases.GUARDED.items():
            with self.subTest(name):
                self.assertNotEqual(self.rows[name]["status"], REFUTED if want == PROVED else PROVED)
                self.assertEqual(self.rows[name]["status"], self.replays[name]["claim"]["status"])
        # The alignment does not pair the blocks of this pair, so no step asks for the edge fact yet.
        self.assertEqual(self.rows["guarded_phi"]["reason"], "route-mismatch")
        row = self.rows["guarded_phi"]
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
