"""Fast-math flags, `nneg` and the boundary to approximate arithmetic (Phase 2.9, 29C08 to 29C15 and section E).

`Semantics` compares the expected results with an executor that has no code of the product. `Import` uses Python only. `Snapshots`
gives each function to the MachineVerifier of LLVM. `Lean` runs tests/RegionFastMath.lean. `Production` runs `gmir diff` and strict
replay on each pair of fastmath_cases.py. A method `test_29cNN` has the acceptance ID 29CNN. `Ranges` has some pairs together with an
operation that has a range. `Combiner` has the output of a pass of the pinned llc. `Forgery` and `OtherEvidence` change evidence
and expect a rejection. `Statements` runs `gmir verify`. `Regressions` checks fixed rewrite and evidence regressions.
"""
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
import fastmath_cases as fm
import fastmath_model
import float_env
import float_flags
import float_model
import float_reference as ref
import legal_mir
import region_capture
import region_float
import region_program
import region_replay
from float_cases import live
from float_verdicts import (AXIOMS, PROVED, REFUTED, TOP, Forged, Verdicts, evident, graph_of, modules, rejected, run_lean, run_legal, run_texts,
                            unanswered)
from region_core import evidence
from region_core.canon import RegionError, digest
from region_core.contract import REFINES
from slots import each, slot
from test_flags import environment, gmir, replay
from test_float_inventory import compiler, need
from test_region_convert import in_environment
from test_region_replay import edit, reseal

IDS = [f"29C{k:02d}" for k in range(8, 16)]
DOCS = fx.ROOT / "docs/phase29"
LEDGER = json.loads((DOCS / "ledger.json").read_text())
PLAIN = re.compile(rf"(?<== )(?:(?:{'|'.join(fastmath_model.FLAGS)}) )+(?=G_)")


def without(lines):
    """The function without its flags."""
    return [PLAIN.sub("", s) for s in lines]


# A form without a meaning on the old side, and the operation without the flag on the new side.
GAPS = {"gap_" + n: (("29C15.unknown",), *live(lines, without(lines)), reason) for n, (lines, reason) in fm.GAPS.items()}
# Section E. The operation is the reason. G_FREM, G_FMODF, G_FLDEXP and the steps of a division are deferred, and not approximate.
APPROXIMATE = {"approx_" + n: (("E",), old, new, float_env.limit(key) or "unmodeled-") for n, (key, old, new) in (
    (n, (re.search(r"G_INTRINSIC intrinsic\([^)]*\)", "\n".join(c[1]))[0] if c[0] == "G_INTRINSIC" else c[0], *c[1:]))
    for n, c in fm.APPROXIMATE.items())}
CASES = {**fm.CASES, **fm.OPEN, **GAPS, **APPROXIMATE}
# A second evaluation of a choice fails at import. The remaining open
# comparisons reach the nondeterministic-value check in the proof search.
RECALCULATED = (set(fm.ONE_CHOICE) - {"undefined_free", "undefined_mixed"}) | {"fast_chain"}
for name in RECALCULATED:
    CASES[name] = (*CASES[name][:3], "fp-flags: a second calculation of G_")


def keys(lines):
    return [i["opKey"] for i in graph_of("f", lines)["instrs"]]


def unknowns(lines):
    return {u for i in graph_of("f", lines)["instrs"] for u in (i["effects"] or {}).get("unknowns", ())} - {"nondeterministic-value"}


def permitted_pair(name, values):
    entry = values if isinstance(values, dict) else {f"$vgpr{k}": v for k, v in enumerate(values)}
    target = float_model.Target(zeros=True)
    # The undefined select arm reads one shared negative zero.
    undef = {"%x": 0x80000000}
    return float_model.permits(*(fastmath_model.Function(lines, undef=undef).outcomes(entry, target) for lines in CASES[name][1:3]))


class Semantics(unittest.TestCase):
    def test_extreme_zero_choices(self):
        """Check the complete result sets of closed MIR functions, including two uses of one choice."""
        minus = fm.MZERO
        for name, expected in (
                ("fminimum_nn", {(minus,)}), ("fmaximum_pp", {(0,)}),
                ("fminimumnum_pn_other", {(0,), (minus,)}), ("fmaximumnum_np_other", {(0,), (minus,)}),
                ("single", {(minus,)}), ("number", {(minus,)}), ("signaling", {(0,)}),
                ("shared_plus", {(0, minus), (minus, 0)})):
            old = ExtremeNSZ.cases[name][1]
            self.assertEqual(fastmath_model.Function(old).outcomes({}, float_model.Target()), expected, name)

    def test_each_named_pair(self):
        """One explicit state per fixture. The expected inclusion is local to that state."""
        one = fm.ONE["f32"]
        cancellation = (fm.B24, one, fm.MB24)
        division = (fm.FIVE["f32"], fm.THREE["f32"])
        # NaN invalidates nnan, overflow invalidates ninf and a sign bit invalidates nneg.
        inputs = {
            "nnan_self_without": (fm.QNAN,), "nnan_add": (fm.QNAN, one), "nnan_infinity": (fm.PINF,),
            "nnan_sum_add": (fm.PINF, fm.MINF), "nnan_select_without": (one, one, 0),
            "ninf_sum_without": (fm.HUGE, fm.HUGE), "ninf_sum_nnan": (fm.PINF, one), "ninf_test_add": (fm.PINF,),
            "nneg_add": (1 << 31,), "nsz_times_zero": (fm.PINF,), "nsz_other_zero": (one,),
            "reciprocal_without": division, "afn_removed": division, "afn_other_value": division,
            "arcp_approximate": (one,), "reciprocal_without_f16": (fm.FIVE["f16"], fm.THREE["f16"]),
            "reciprocal_without_f64": {"$vgpr0_vgpr1": fm.FIVE["f64"], "$vgpr2_vgpr3": fm.THREE["f64"]},
        }
        # -0 + +0 loses the sign. Two uses of a single choice must agree.
        inputs.update(dict.fromkeys(("nsz_plus_zero_without", "nsz_add", "nsz_two_uses", "nsz_division_without"), (fm.MZERO,)))
        # The exact product leaves a nonzero residual. A rounded product cancels the addend.
        inputs.update(dict.fromkeys(("fuse_without", "fuse_only_mul", "fuse_only_add", "fuse_added", "no_union"), fm.WITNESS))
        inputs.update(dict.fromkeys(("fuse_reassociate", "reassociate_without", "reassociate_inner", "reassociate_outer",
                                     "reassociate_two_uses", "no_union_reassociate"), cancellation))
        for name, (_, old, _, want) in {**fm.CASES, **fm.OPEN}.items():
            if name in fm.WRONG or name in fm.ALIAS or name in fm.ONE_CHOICE:
                continue  # Separate checks of the three review findings below.
            with self.subTest(name):
                # For unchanged live operands use exact units in the declared format.
                text = "\n".join(old)
                unit = fm.ONE["bf16"] if "(bf16)" in text else fm.ONE["f16"] if "(f16)" in text else one
                state = {r: fm.ONE["f64"] if "_" in r else unit for r in re.findall(r"COPY (\$\w+)", text)}
                if want == REFUTED and state:
                    self.assertIn(name, inputs)
                expected = want != REFUTED and name not in ("afn_other_value", "arcp_approximate")
                self.assertEqual(permitted_pair(name, inputs.get(name, state)), expected)

    def test_the_expected_verdicts(self):
        """A value flag reads the original result. Only the rewritten expression produces NaN or infinity."""
        for name in fm.WRONG:
            # 0 * reciprocal(2^-128) is invalid, while (M - M) - (-M) can regroup to M + M.
            values = (0, fm.TINY) if "nan" in name else (fm.HUGE, fm.HUGE, fm.HUGE | 1 << 31)
            self.assertFalse(permitted_pair(name, values if "_free" in name else ()), name)
        for name in fm.ONE_CHOICE:
            # Only the mixed result combines a value with a consequence of the opposite sign.
            if name.endswith("_free"):
                ty, _, value, _ = fm.ROWS[name.removesuffix("_free")][0]
                given = {"$vgpr0_vgpr1" if ty == "f64" else "$vgpr0": value}
            else:
                given = {"$vgpr0": 0} if name.startswith("review_") else {}
            self.assertEqual(permitted_pair(name, given), not name.endswith("_mixed"), name)
        for name in Production.FIXED:
            self.assertFalse(permitted_pair(name, ()), name)
        self.assertEqual((len(fm.WRONG), len(fm.ONE_CHOICE), len(fm.ALIAS)), (10, 40, 12))

    def test_a_wrong_expectation_is_found(self):
        """The flag is the only difference between these pairs, and the executor gives the opposite answers."""
        for a, b in ("nnan_self", "nnan_self_without"), ("ninf_sum", "ninf_sum_without"), ("nsz_plus_zero", "nsz_plus_zero_without"), (
                "fuse", "fuse_without"), ("reassociate", "reassociate_without"), ("reciprocal", "reciprocal_without"):
            with self.subTest(a):
                self.assertEqual((without(CASES[a][1]), CASES[a][2]), CASES[b][1:3])
                self.assertEqual((CASES[a][3], CASES[b][3]), (PROVED, REFUTED))

    def test_the_vectors_of_the_ledger(self):
        """Each frozen number of 29C08 to 29C15, and the constants of the cases that name it."""
        rows = [r for r in LEDGER["vectors"] if r[0].split(".")[0] in IDS]
        self.assertEqual(len(rows), 10)
        for item, op, (ty, *xs), want in rows:
            with self.subTest(item, op=op):
                got = getattr(ref, dict(add="add", mul="mul", div="div")[op])(ty, *(int(x, 16) for x in xs))
                self.assertEqual(got, want if want == "nan" else int(want, 16))

        def constants(name, side=1):
            return [int(x, 16) for x in re.findall(r"G_FCONSTANT float f0x(\w+)", "\n".join(CASES[name][side]))]
        one, two, huge = 0x3F800000, 0x40000000, 0x7F7FFFFF
        for name, want in dict(nnan_result=(0x7F800000, 0xFF800000), ninf_overflow=(0x7F7FFFFF,) * 2, ninf_overflow_without=(0x7F7FFFFF,) * 2,
                               reassociate_2_24=(0x4B800000, 0x3F800000, 0xCB800000), nsz_plus_zero=(0,), nsz_division=(0, 0x3F800000),
                               ninf_overflow_class_without=(huge, huge), ninf_overflow_class=(huge, huge), ninf_finite_sum=(one, two),
                               nsz_infinity_times_zero=(0x7F800000, 0), nsz_nan_times_zero=(0x7FC00000, 0),
                               nsz_users_equal=(0x80000000, 0), nsz_users_equal_minus=(0x80000000, 0), nsz_inverse_of_zero=(0x80000000, 0, one),
                               five_thirds_f32=(0x40A00000, 0x40400000), five_thirds_f32_without=(0x40A00000, 0x40400000),
                               five_thirds_f32_changed=(0x40A00000, 0x40400000), divisor_zero_without=(one, 0),
                               divisor_infinity_without=(one, 0x7F800000), divisor_subnormal_without=(0x200000, 0x200000),
                               fuse_witness_without=(0x3F800001, 0x3F7FFFFE, 0xBF800000)).items():
            self.assertEqual(constants(name), list(want), name)
        self.assertEqual([constants(f"five_thirds_f32_{n}", 2) for n in ("kept", "other", "same", "changed")],
                         [[0x3FD55555], [0x3FD55556], [0x3FD55555], [0x3FD55556]])
        # Each number of 5 / 3 and of 5 * (1 / 3) is a normal number, in each format.
        for ty, (width, frac) in dict(f16=(16, 10), f32=(32, 23), f64=(64, 52)).items():
            x, y, one = fm.FIVE[ty], fm.THREE[ty], fm.ONE[ty]
            self.assertEqual([x, y, one], [ref.encode(ty, k) for k in (5, 3, 1)])
            back = ref.div(ty, one, y)
            quotient, product = ref.div(ty, x, y), ref.mul(ty, x, back)
            self.assertEqual((quotient, product), fm.FIVE_THIRDS[ty])
            self.assertNotEqual(quotient, product)
            top = (1 << width - 1 - frac) - 1
            self.assertTrue(all(0 < v >> frac < top for v in (x, y, back, quotient, product)), ty)
        # The reciprocal of the subnormal divisor overflows, and the divisor is subnormal.
        self.assertEqual((ref.div("f32", 0x3F800000, fm.TINY), fm.TINY >> 23), (0x7F800000, 0))


class Import(unittest.TestCase):
    def test_extreme_case_names(self):
        """Phase 2.9 indexes evidence by module and function name across both classes."""
        self.assertEqual(CASES.keys() & ExtremeNSZ.cases.keys(), set())
        for name, want in (("nnan_drop", PROVED), ("nnan_add", REFUTED)):
            comparison = CASES[name]
            minimum = ExtremeNSZ.cases["fminimumnum_" + name]
            self.assertEqual((comparison[3], minimum[3]), (want, want))
            for side in (1, 2):
                self.assertIn("G_FCMP", "\n".join(comparison[side]))
                self.assertIn("G_FMINIMUMNUM", "\n".join(minimum[side]))

    def test_every_case_of_the_ledger(self):
        """Each case has a pair for each direction that its kind names, and no pair names another case."""
        found = {}
        for ids, _, _, want in CASES.values():
            for x in set(ids) - {"E"}:
                found.setdefault(x, set()).add(want if want in (PROVED, REFUTED) else None)
        cases = {f"{i}.{c}": set(row["kind"].split()) for i in IDS for c, row in LEDGER["items"][i]["cases"].items()}
        del cases["29C15.replay"]           # `Forgery` and `OtherEvidence`.
        self.assertEqual(set(found), set(cases))
        for name, kinds in cases.items():
            self.assertLessEqual({dict(P=PROVED, R=REFUTED, G=None)[k] for k in kinds}, found[name], name)

    def test_a_form_without_a_meaning_names_the_gap(self):
        """29C15.unknown: a flag that has no stated meaning on this operation."""
        self.assertEqual(len(GAPS), 5)
        for name, (_, old, new, want) in GAPS.items():
            with self.subTest(name):
                self.assertTrue(any(u.startswith(want) for u in unknowns(old)), unknowns(old))
                self.assertEqual(unknowns(new), set())

    def test_an_unknown_word_is_no_flag(self):
        """The reader has no meaning for a flag that it does not know, and it does not drop it."""
        for word in ("exact", "nuw", "nomerge", "reassociate", "fast"):
            lines = [s.replace("= G_FADD", f"= {word} G_FADD") for s in without(CASES["nsz_drop"][1])]
            with self.subTest(word):
                try:
                    found = unknowns(lines)
                except (RegionError, ValueError) as exc:
                    found = {str(exc)}
                self.assertTrue(found)

    def test_the_flags_of_the_text(self):
        """`fast` is seven flags in MIR. Each one is a part of the program."""
        self.assertEqual(set(fm.FAST.split()), set(float_flags.FAST))
        self.assertEqual(len(float_flags.FAST), 7)
        found = keys(CASES["fuse_fast"][1])
        # The four operands. The test of the sum needs no sign of a zero.
        self.assertEqual(sum(k.startswith("FP_FLIP") for k in found), 4)
        self.assertIn("G_IS_FPCLASS:519", found)
        self.assertIn("FP_PICK", found)
        holes = [k.split(":") for k in found if k.startswith("FP_HOLE:f32:G_FADD:")]
        self.assertEqual([h[3] for h in holes], ["contract,reassoc,arcp,afn"])
        for flag in float_flags.FAST:
            lost = keys([s.replace(f" {flag} ", " ") for s in CASES["fuse_fast"][1]])
            self.assertNotEqual(lost, found, flag)

    def test_the_licence_is_the_intersection(self):
        """29C15.no_union: the flag of one instruction permits no rewrite, and a rewritten form has the common flags only."""
        for name in ("fuse_only_mul", "fuse_only_add", "no_union", "no_union_reassociate", "reassociate_inner", "reassociate_outer"):
            with self.subTest(name):
                self.assertNotIn("FP_PICK", keys(CASES[name][1]))
        forms = [k for k in keys(CASES["intersection"][1]) if k.startswith("FP_HOLE:f32:G_FMA:")]
        self.assertEqual(forms, ["FP_HOLE:f32:G_FMA:contract"])

    def rewrites(self, lines):
        """(text, ordinary value, first operand, last operand) of each rewrite without a rule."""
        return [(i["opKey"], *(r["def"] for r in i["reads"])) for i in graph_of("f", lines)["instrs"] if i["opKey"].startswith("FP_REWRITE")]

    def test_the_identity_of_a_rewrite(self):
        """The text has the operation, all its flags, the constants, and the operands that are one register. An expression with another part has
        another text, and an expression of several instructions has none. The operands are operands of the FP_REWRITE."""
        def line(key="G_FDIV", flags=fm.N, x="a", y="b", k=fm.ONE["f32"], code=()):
            return [*fm.take("f32", "a", "b"), fm.number("k", k), *code, fm.op("r", key, x, y, flags=flags), *fm.give("f32", "r")]
        (text, value, *operands), = self.rewrites(line())
        self.assertEqual(text, "FP_REWRITE:f32:afn:G_FDIV/f32/afn/0.f32.v/1.f32.v")
        maker = {i["id"] + "#0": i for i in graph_of("f", line())["instrs"]}
        self.assertEqual((maker[value]["opKey"], [r["def"] for r in maker[value]["reads"]]), ("G_FDIV:f32", operands))
        others = [line(key="G_FMUL"), line(flags=fm.A + fm.N), line(flags="nnan " + fm.N), line(y="a"), line(y="k"), line(x="k"), line(y="k", k=fm.TINY),
                  line(y="c", code=[fm.op("c", "COPY", "k")], k=fm.B24)]
        texts = [self.rewrites(x)[0][0] for x in others]
        self.assertEqual(len({text, *texts}), len(others) + 1, texts)
        # A COPY of a constant is that constant.
        self.assertEqual(self.rewrites(line(y="c", code=[fm.op("c", "COPY", "k")]))[0][0], self.rewrites(line(y="k"))[0][0])
        # The text does not have the order of two registers. The operands separate the two.
        self.assertNotEqual(self.rewrites(line(x="b", y="a"))[0][2:], self.rewrites(line())[0][2:])
        several = [line(y="s", code=[fm.op("s", "G_FADD", "a", "b", flags=fm.N)]), fm.left(fm.R, fm.R), fm.separate(fm.C, fm.C)]
        for lines in several:
            self.assertIn(":?old/", self.rewrites(lines)[-1][0], lines)

    def test_the_checker_has_no_partner_for_an_undescribed_expression(self):
        """Also if the two texts are equal: such a text only names an instruction."""
        def step(text):
            inst = "rewrite", "afn", text, "f32", 32, 5, 4, 0, 1
            return region_float.fp_step(dict(kind="float", rule="rewrite", old=1, new=1, to=0), [inst], [inst], "[]")
        self.assertTrue(step("G_FDIV/f32/afn/0.f32.v/1.f32.v")[0].startswith(".rewrite "))
        for text in "?old/bb.0/4", "G_FDIV/f32/afn/0.f32.?bb.0/1/1.f32.v":
            with self.assertRaises(RegionError):
                step(text)

    def guards(self, lines):
        """The number of value flags of a graph. No condition of one of them depends on a rewrite."""
        doc = graph_of("f", lines)
        above = {}
        for i in doc["instrs"]:
            for k in range(len(i["defs"])):
                above[f"{i['id']}#{k}"] = i, [r["def"] for r in i["reads"] if "def" in r]
        found = [f"{i['id']}#0" for i in doc["instrs"] if i["flags"] == ["nuw"] and re.search(r"\.f\d+$", i["id"])]
        for guard in found:
            seen, todo = set(), [guard]
            while todo:
                value = todo.pop()
                if value not in seen:
                    seen.add(value)
                    ins, reads = above[value]
                    self.assertFalse(ins["opKey"].startswith(("FP_HOLE", "FP_PICK", "FP_REWRITE")), (guard, ins["opKey"]))
                    todo += reads
        return len(found)

    def test_a_value_flag_reads_the_original_value(self):
        """Each rewrite flag on each operation with an original value, in the types of old and new MIR, with and without a known form."""
        keys = (*float_flags.SHADOWED, "G_FMINNUM")
        count = 0
        for flag in float_flags.REWRITE:
            for key in keys:
                source = dict(G_SITOFP="i32", G_UITOFP="i32", G_FPEXT="f16", G_FPTRUNC="f64").get(key, "f32")
                size = 3 if key == "G_FMA" else 2 if key in ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV", "G_FCOPYSIGN", "G_FMINNUM") else 1
                names = "abc"[:size]
                more = "nnan " if key == "G_FMINNUM" else ""        # Without it the result for a signaling NaN is a choice.
                line = f"%q:_(f32) = {more}{flag} {key} " + (
                    f"%a({source})" if source != "f32" else "%a, %b(f32)" if key == "G_FCOPYSIGN" else ", ".join("%" + n for n in names))
                for value in "nnan ", "ninf ":
                    code = [*fm.take(source, *names), line, *fm.negate([], value)]
                    for lines in (code, fm.older(code)):
                        if lines != code and source == "f16":
                            continue        # `s16` names no format.
                        with self.subTest(key, flag=flag, value=value):
                            if flag not in float_flags.LEGAL[key]:
                                self.assertIn(f"fp-flags: {flag} on {key}", unknowns(lines))
                                continue
                            self.assertEqual(unknowns(lines), set())
                            self.assertEqual(self.guards(lines), 2 if more else 1)
                            count += 1
        self.assertEqual(count, sum(2 * (1 if key == "G_FPEXT" else 2) for key in keys
                                    for flag in float_flags.REWRITE if flag in float_flags.LEGAL[key]))
        # A refused instruction keeps its operands and blocks each verdict.
        self.assertGreater(sum(self.guards(c[side]) for c in CASES.values() for side in (1, 2) if not unknowns(c[side])), 40)

    # A rewrite reaches the operand of a value flag in a way that has no second calculation.
    POINTER = "%p:_(p1) = COPY $vgpr2_vgpr3"
    MEMORY = ["bb.0:", "liveins: $vgpr0, $vgpr1, $vgpr2_vgpr3", *fm.take("f32", "a", "b"), POINTER, fm.op("q", "G_FDIV", "a", "b", flags=fm.A),
              "G_STORE %q(f32), %p(p1) :: (store (s32), addrspace 1)", "%l:_(f32) = G_LOAD %p(p1) :: (load (s32), addrspace 1)",
              fm.op("r", "G_FNEG", "l", flags="nnan "), "$vgpr0 = COPY %r(f32)", "S_ENDPGM 0, implicit $vgpr0"]
    PATH = ["bb.0:", "successors: %bb.1, %bb.2", "liveins: $vgpr0, $vgpr1", *fm.take("f32", "a", "b"), fm.op("q", "G_FDIV", "a", "b", flags=fm.A),
            "%c:_(i1) = G_IS_FPCLASS %q(f32), 3", "G_BRCOND %c(i1), %bb.2", "G_BR %bb.1", "bb.1:", "successors: %bb.2", "G_BR %bb.2",
            "bb.2:", "%l:_(f32) = G_PHI %a(f32), %bb.0, %b(f32), %bb.1", fm.op("r", "G_FNEG", "l", flags="nnan "), "$vgpr0 = COPY %r(f32)",
            "S_ENDPGM 0, implicit $vgpr0"]
    # Two calculations of 0 / 0 can have NaNs with different signs, so the sum of a second one is no second calculation of the first sum.
    SIGN = fm.run("ab", fm.op("y", "G_FADD", "a", "b", flags="nsz " + fm.N), fm.number("o", fm.ONE["f32"]), fm.op("q", "G_FDIV", "o", "y"),
                  fm.number("i", fm.PINF), fm.op("r", "G_FADD", "q", "i", flags="nnan "))
    CLASS = fm.run("ab", fm.op("q", "G_FDIV", "a", "b", flags=fm.A), "%t:_(i1) = G_IS_FPCLASS %q(f32), 3", "%l:_(f32) = G_SELECT %t(i1), %a, %b",
                   fm.op("r", "G_FNEG", "l", flags="nnan "))

    def test_a_value_without_an_original_is_refused(self):
        reached = {"memory": "\n".join(self.MEMORY), "path": "\n".join(self.PATH), "sign": live(self.SIGN)[0], "class": live(self.CLASS)[0]}
        for name, code in reached.items():
            text = modules({name: ((), code, code)})[0]
            plain = text.replace(" arcp ", " ").replace(" afn ", " ")
            with self.subTest(name):
                self.assertNotEqual(plain, text)
                if compiler():
                    self.assertIsNone(rejected(text))
                found, clean = ({u for i in region_replay.project(t, name, "old")[2].doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())}
                                for t in (text, plain))
                want = "fp-flags: a second calculation of G_FADD" if name == "sign" else "fp-flags: a rewrite can change an operand"
                self.assertTrue(any(u.startswith(want) for u in found), found)
                self.assertFalse(any(u.startswith("fp-flags") for u in clean), clean)

    def test_a_second_calculation_with_a_choice_is_refused(self):
        """Each pair of ONE_CHOICE names the gap, on each side with a flag that permits a rewrite, and on no other side.

        All users of a G_IMPLICIT_DEF read one register, and the check of its uses refuses the pair later. Each use of an IMPLICIT_DEF has a
        value of its own, so a second calculation is a gap."""
        for name, (_, *sides, _) in fm.ONE_CHOICE.items():
            for side in sides:
                side = [s.replace("G_IMPLICIT_DEF", "IMPLICIT_DEF") for s in side]
                gaps = {u for u in unknowns(side) if u.startswith("fp-flags")}
                with self.subTest(name, side=side):
                    if fm.C in "\n".join(side):
                        want = "undefined operand of G_SELECT" if name.startswith("undefined") else "a second calculation of G_"
                        self.assertTrue(any(u.startswith("fp-flags: " + want) for u in gaps), gaps)
                    else:
                        self.assertEqual(gaps, set())

    def test_the_operations_with_a_choice(self):
        """CHOOSING has each operation with a second calculation whose result is a choice in the program."""
        found = set()
        for key in float_flags.SHADOWED:
            source = dict(G_SITOFP="i32", G_UITOFP="i32", G_FPEXT="f16", G_FPTRUNC="f64").get(key, "f32")
            names = "abc"[:3 if key == "G_FMA" else 2 if key in (*float_flags.SIMPLE, "G_FDIV", "G_FCOPYSIGN") else 1]
            text = f"%a({source})" if source != "f32" else "%a, %b(f32)" if key == "G_FCOPYSIGN" else ", ".join("%" + n for n in names)
            made = graph_of("f", [*fm.take(source, *names), f"%r:_(f32) = {key} {text}", *fm.give("f32", "r")])["instrs"]
            if any((i["effects"] or {}).get("unknowns") for i in made):
                found.add(key)
        self.assertEqual(found, set(float_flags.CHOOSING))

    NARROWED = fm.run("a", "%d:_(f64) = afn G_FPEXT %a(f32)", "%y:_(f32) = nnan G_FPTRUNC %d(f64)", fm.op("z", "G_FNEG", "y"),
                      fm.op("r", "G_FNEG", "z", flags="ninf "))

    def test_a_flush_is_a_choice(self):
        """A subnormal result can also be a zero in another mode. So a second calculation has a choice there, also with `nnan`."""
        lines = self.NARROWED
        for mode, want in (None, 0), ("f32_flush", 1):
            text = modules({"f": ((), *live(lines, lines))})[0] if mode is None else in_environment(mode, live(lines)[0])
            doc = region_replay.project(text, "f", "old")[2].doc
            found = {u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ()) if u.startswith("fp-")}
            self.assertEqual(found, {"fp-flags: a second calculation of G_FNEG reads another choice"} if want else set(), mode)

    def test_the_flags_read_the_environment(self):
        """29C15.replay: a denormal mode that is not the default one has no meaning for the arithmetic of a flag."""
        for name in ("fuse", "nsz_plus_zero", "reciprocal", "nsz_negate_twice"):
            doc = region_replay.project(in_environment("f32_flush", CASES[name][1]), "f", "old")[2].doc
            found = {u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())}
            self.assertTrue(any(u.startswith(("fp-environment", "fp-flags: nsz with a denormal mode")) for u in found), (name, found))

    def test_section_e_is_classified(self):
        """Each approximate operation has a reason with its name. The deferred ones have no meaning either."""
        for name, (_, old, _, want) in APPROXIMATE.items():
            with self.subTest(name):
                self.assertTrue(any(u.startswith(want) for u in unknowns(old)), unknowns(old))
        named = {w.partition(": ")[2] for *_, w in APPROXIMATE.values() if w.startswith("fp-approximate: ")}
        self.assertEqual({x for x in named if x.startswith("G_")}, float_env.APPROXIMATE)
        self.assertEqual({x.rpartition(".")[2] for x in named if not x.startswith("G_")}, {"rcp", "rsq", "sqrt", "sin", "cos", "log", "exp2"})
        deferred = json.loads((DOCS / "forms.json").read_text())["deferredOpcodes"]
        self.assertFalse(float_env.APPROXIMATE & set(deferred))


class Snapshots(unittest.TestCase):
    def test_the_snapshots_are_valid_mir(self):
        """The MachineVerifier of capture compiler 57ec09d1 accepts each function before the legalizer."""
        need(compiler(), "the compiler of docs/phase29/captures.json (GMIR_TEST_FLOAT_LLC)")
        names = list(CASES)
        parts = [{n: CASES[n] for n in names[k:k + 16]} for k in range(0, len(names), 16)]
        texts = {(k, side): text for k, part in enumerate(parts) for side, text in enumerate(modules(part))}
        # llc stops at the first function that it rejects. The error names the function.
        self.assertEqual({k: v for k, v in each(lambda k: (k, rejected(texts[k])), texts) if v}, {})


class Lean(unittest.TestCase):
    def test_theorems(self):
        """29C08 to 29C15: the theorems, the limits of a licence, and their axioms."""
        self.assertEqual(run_lean(self, "tests/RegionFastMath.lean").strip(), "10 theorems here, 28 in the library")


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 12

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES) - set(REJECTED))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in CASES.items() if c[3] == want))
        self.refused(*(n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED)))
        self.assertEqual({n for n, c in CASES.items() if c[3] is None}, set(fm.OPEN) - RECALCULATED)

    def test_the_original_value(self):
        """The pairs that a rewritten value in the test of a value flag makes correct. Strict replay repeats that there is no proof."""
        self.refused(*fm.WRONG)

    def test_two_expressions_with_one_ordinary_result(self):
        """Both sides have the flags, and the new side has another constant, operand, order or grouping. Strict replay repeats that there is no
        verdict. An unchanged expression of one operation keeps its verdict."""
        self.refused(*fm.ALIAS, "original_drop", "kept_chain", "kept_reassociate", "kept_fusion")
        self.decided(PROVED, *("kept_" + n for n in fm.KEPT))

    def test_one_execution_has_one_choice(self):
        """No proof and no refutation has two choices of one execution. Strict replay repeats that there is no verdict. The function has a
        verdict if the second calculation has no choice, or if only the test of a value flag reads it."""
        self.refused(*fm.ONE_CHOICE, "fast_chain")
        self.decided(PROVED, "original_chain", "original_minimum", "original_division", "original_f16", "original_bf16", "fuse_fast")

    def test_the_fixed_numbers(self):
        """The numbers of the ledger as constants of the functions: 29C09.removed, 29C10.beyond, 29C10.bitcast, 29C13.removed and
        29C13.special. A refutation needs no input, so it is about these numbers."""
        self.decided(REFUTED, *self.FIXED)
        for name in self.FIXED:
            self.assertEqual(self.rows[name]["function"]["inputs"], {}, name)
        self.decided(PROVED, "ninf_overflow_class", "ninf_finite_sum", "nsz_users_plus", "nsz_users_minus", "divisor_zero", "divisor_zero_without",
                     "divisor_infinity", "divisor_infinity_without", "divisor_subnormal", *(
                         f"five_thirds_{ty}{n}" for ty in fm.FIVE for n in ("", "_kept", "_other", "_same")))
    FIXED = ("ninf_overflow_class_without", "nsz_infinity_times_zero", "nsz_nan_times_zero", "nsz_users_equal", "nsz_users_equal_minus",
             "nsz_users_without", "nsz_inverse_of_zero_without", "divisor_subnormal_without", "fuse_witness_without", "contract_2_24", *(
                 f"five_thirds_{ty}_{n}" for ty in fm.FIVE for n in ("without", "changed")))

    def item(self, item, proved, refuted, undecided=0):
        """All pairs of a ledger item. The numbers are written here, so a lost pair is an error."""
        for want, count in ((PROVED, proved), (REFUTED, refuted), (None, undecided)):
            names = [n for n, c in CASES.items() if (c[3] == want or want is None and c[3] not in (PROVED, REFUTED)) and any(
                x.startswith(item + ".") for x in c[0])]
            self.assertEqual(len(names), count, (item, want))
            self.refused(*names) if want is None else self.decided(want, *names)

    def test_29c08(self):
        self.item("29C08", 5, 6, 4)

    def test_29c09(self):
        self.item("29C09", 6, 6, 4)

    def test_29c10(self):
        """The refutation without the flag has -0 as its input."""
        self.item("29C10", 7, 13)
        self.assertEqual(self.rows["nsz_plus_zero_without"]["function"]["inputs"], {"$vgpr0": 0x80000000})

    def test_29c11(self):
        """The refutation without the flag has operands for which one rounding and two differ."""
        self.item("29C11", 6, 9, 4)
        for name in ("fuse_without", "fuse_only_mul", "fuse_only_add"):
            inputs = self.rows[name]["function"]["inputs"]
            bits = [inputs[f"$vgpr{k}"] for k in range(3)]
            self.assertNotEqual(ref.fma("f32", *bits), ref.fmad("f32", *bits), [hex(x) for x in bits])

    def test_29c12(self):
        self.item("29C12", 6, 7, 4)

    def test_29c13(self):
        self.item("29C13", 26, 11, 4)

    def test_29c14(self):
        self.item("29C14", 1, 1, 2)

    def test_29c15(self):
        self.item("29C15", 22, 3, 58)

    def test_section_e(self):
        """No approximate operation has a verdict, also with `afn` and with the same operation on both sides."""
        self.assertEqual(len(APPROXIMATE), 38)
        self.refused(*APPROXIMATE)

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_rules(self):
        """Each rule of a flag has a production case."""
        for name, rules in dict(nsz_plus_zero={"constantMark", "keep"}, fuse={"old", "arm"}, intersection={"mark"}).items():
            with self.subTest(name):
                self.assertLessEqual(rules, set(self.steps(name)))


@fx.real_library_check
class ExtremeNSZ(Verdicts, Forged, unittest.TestCase):
    cases, shards = fm.extreme_pairs(), 3

    def test_signed_zeros(self):
        self.assertEqual(set(self.rows), set(self.cases))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in self.cases.items() if c[3] == want))
        self.refused(*(n for n in self.cases if n.endswith("_gap")))

    def test_pinned_mir(self):
        """Check the model pin as well as the Phase 2.9 capture compiler used by run_legal."""
        for text in modules(self.cases):
            self.assertIsNone(legal_mir.errors(need(fx.LLC, "LLVM model compiler (LLC)"), text))

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_zero_choice(self):
        """The ordered arm cannot witness a difference from the unflagged operation."""
        name = "fminimum_add"
        ops = keys(self.cases[name][2])
        self.assertEqual(ops.count("FP_PICK"), 1)
        self.assertFalse(any(k.startswith("FP_FLIP") for k in ops))

        def ordered(doc):
            row, = doc["ends"]["new"]["coins"]
            self.assertEqual(row[ops.index("FP_PICK")], 1)
            row[ops.index("FP_PICK")] = 0
        self.forged(name, "refutation.json", ordered, lean=(ordered,))

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_zero_class(self):
        """A resealed proof for a changed class mask must fail graph reconstruction."""
        def changed(doc):
            test = next(i for i in doc["instrs"] if i["opKey"] == "G_IS_FPCLASS:96")
            test["opKey"] = "G_IS_FPCLASS:64"
        self.forged("fminimum_np_other", "graph.old.json", changed)

    def test_denormal_mode(self):
        name = "fmaximum_drop"
        texts = [in_environment("f32_flush", side, name) for side in self.cases[name][1:3]]
        rows, (again,) = run_legal(self.root / "flush", texts)
        self.assertEqual((rows[name]["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2)
        self.assertTrue(rows[name]["reason"].startswith("fp-flags: nsz with a denormal mode"))


def field(lines):
    """The same function with a G_UBFX of $vgpr6 and $vgpr7. It has a range, and its operands stay in it (GMIR/InRange.lean)."""
    head = ["%950:_(i32) = COPY $vgpr6", "%951:_(i32) = COPY $vgpr7", "%952:_(i32) = G_CONSTANT i32 15", "%954:_(i32) = G_CONSTANT i32 1",
            "%955:_(i32) = G_AND %951, %952", "%957:_(i32) = G_UBFX %950, %955(i32), %954"]
    return [*head, *(x for x in lines if x != "bb.0:" and not x.startswith("liveins:")), "$vgpr8 = COPY %957(i32)"]


@fx.real_library_check
class Ranges(unittest.TestCase):
    """A flag and an operation with a range in one function. The claim is then about each reading of a poison operand."""
    # A selected result of a flag has no theorem for each reading, so these correct pairs have no verdict (docs/phase29/ledger.json).
    OPEN = "nsz_plus_zero", "nsz_drop", "fuse", "fuse_fast"
    CASES = {n: ((), *live(field(CASES[n][1]), field(CASES[n][2])), None if n in ("nsz_plus_zero", "nsz_drop", "fuse", "fuse_fast") else CASES[n][3])
             for n in (*OPEN, "nnan_drop", "nnan_self", "nnan_sum_drop", "nnan_sum_add", "nsz_plus_zero_without", "nsz_add", "fuse_without",
                       "contract_2_24")}

    def test_the_verdicts_and_the_strict_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            def job(k):
                with slot():
                    return run_legal(Path(tmp) / str(k), modules({n: self.CASES[n] for n in list(self.CASES)[k::4]}))
            found = each(job, range(4))
        rows = {n: row for part, _ in found for n, row in part.items()}
        replays = {x["name"]: x for _, part in found for x in part}
        self.assertEqual({n for n, c in self.CASES.items() if c[3] is None}, set(self.OPEN))
        self.assertEqual({CASES[n][3] for n in self.OPEN}, {PROVED})
        for name, (*_, want) in self.CASES.items():
            row, again = rows[name], replays[name]
            with self.subTest(name):
                self.assertEqual(again["status"], "ACCEPTED")
                if want is None:
                    self.assertEqual((row["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2, row)
                    self.assertFalse(again.get("function"))
                    continue
                self.assertEqual((row["status"], row["scope"], again["function"]["status"]), (want, "Function", want), row)
                kind = "Program" if name in ("nnan_drop", "nnan_self") else "FPProgram"
                self.assertEqual(row["function"]["theorem"], f"GMIR.{kind}." + (
                    "RefinesInRangeOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)" if want == PROVED else "RefutedInRangeOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)"))

    def test_no_claim_without_a_theorem(self):
        """The renderer itself refuses a selection and the facts of a branch. Strict replay calls it with the document of the evidence."""
        for name, part in ("fuse", dict(selection=[[]])), ("nnan_sum_drop", dict(facts=[[]], contexts=[])):
            sides = {s: graph_of(name, self.CASES[name][1 + k]) for k, s in enumerate(("old", "new"))}
            self.assertTrue(region_program.model(sides).FLOATS)
            doc = dict(conclusion=REFINES, graphs={s: digest(g) for s, g in sides.items()}, blocks=[], names=dict(new={}), **part)
            with self.subTest(name), self.assertRaisesRegex(region_program.Unsupported, "^unspecified-result: .* no theorem for each reading"):
                region_program.render(doc, sides, {})


@fx.real_library_check
class Combiner(unittest.TestCase):
    """The AMDGPU prelegalizer combiner of the pinned llc: its input, its output, `gmir diff` and strict replay."""
    CODE = {
        "fuse_f32": ("float", "abc", "%m = fmul contract float %a, %b\n  %r = fadd contract float %m, %c"),
        "fuse_f16": ("half", "abc", "%m = fmul contract half %a, %b\n  %r = fadd contract half %m, %c"),
        "separate_f32": ("float", "abc", "%m = fmul float %a, %b\n  %r = fadd float %m, %c"),
        "only_add_f32": ("float", "abc", "%m = fmul float %a, %b\n  %r = fadd contract float %m, %c")}
    PASS = "amdgpu-prelegalizer-combiner"

    def test_the_fusion_of_the_combiner(self):
        """With `contract` on both operations the combiner makes a G_FMA, and the change is a refinement. Without it nothing changes.
        The fused output is not permitted for the function without the flags."""
        llc = need(compiler(), "the compiler of docs/phase29/captures.json (GMIR_TEST_FLOAT_LLC)")
        ir = "".join(f"define {t} @{n}({', '.join(f'{t} %{x}' for x in args)}) {{\n  {code}\n  ret {t} %r\n}}\n"
                     for n, (t, args, code) in self.CODE.items())

        def stopped(side):
            run = subprocess.run([llc, "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx90a", "-global-isel", f"-stop-{side}={self.PASS}", "-o", "-", "-"],
                                 input=ir, capture_output=True, text=True, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 0, run.stderr[-2000:])
            return run.stdout
        old, new = each(stopped, ("before", "after"))
        self.assertEqual([old.count(" = contract G_FMA "), new.count(" = contract G_FMA ")], [0, 2])
        lost = old.replace(" contract G_F", " G_F")
        self.assertEqual([rejected(x) for x in (old, new, lost)], [None] * 3)
        with tempfile.TemporaryDirectory() as tmp:
            def job(k):
                with slot():
                    return run_texts(Path(tmp) / str(k), [(old, new), (lost, new)][k])
            found = each(job, range(2))
        for (rows, manifests), want in zip(found, (PROVED, REFUTED), strict=True):
            replays = {x["name"]: x for x in manifests}
            for name in ("fuse_f32", "fuse_f16"):
                with self.subTest(name, want=want):
                    row, again = rows[name], replays[name]
                    self.assertEqual((row["status"], row["scope"], row["function"]["status"]), (want, "Function", want), row)
                    self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]), ("ACCEPTED", want, want), again)
        rows = found[0][0]
        self.assertEqual([rows[n]["status"] for n in ("separate_f32", "only_add_f32")], ["NO_GMIR_CHANGE"] * 2)


@fx.real_library_check
class Environments(unittest.TestCase):
    def test_no_verdict_in_another_environment(self):
        """29C15.replay: a pair that is proved in the default environment has no verdict in another one."""
        jobs = [(name, mode) for name in ("fuse", "nsz_plus_zero") for mode in ("f32_flush", "strictfp")]
        self.assertEqual({CASES[n][3] for n, _ in jobs}, {PROVED})
        with tempfile.TemporaryDirectory() as tmp:
            def job(item):
                name, mode = item
                with slot():
                    return run_legal(Path(tmp) / "-".join(item), [in_environment(mode, CASES[name][k], name) for k in (1, 2)])
            for (name, mode), (rows, (again,)) in zip(jobs, each(job, jobs), strict=True):
                with self.subTest(name, mode=mode):
                    self.assertEqual((rows[name]["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2, rows[name])
                    self.assertRegex(rows[name]["reason"], "^fp-(environment|flags)")


@fx.real_library_check
class Forgery(Forged, unittest.TestCase):
    """Strict replay rejects the evidence after each change, also with new digests. Lean itself rejects the changes in `lean`."""
    cases = CASES

    @staticmethod
    def picks(doc):
        return [(b, k) for b, row in enumerate(doc["selection"]) for k, x in enumerate(row) if x == 1]

    def test_forged_selection(self):
        """29C11: the proof uses the fused form only because the old side selects it."""
        def other_form(doc):
            (b, k), = self.picks(doc)
            doc["selection"][b][k] = 0

        def another_choice(doc):
            (b, k), = self.picks(doc)
            doc["selection"][b][k] = 2

        def no_choice(doc):
            """The selection of a multiplication."""
            doc["selection"][0][doc["selection"][0].index(0) - 1] = 0

        def nothing(doc):
            del doc["selection"]
        self.forged("fuse", "composition.json", other_form, another_choice, no_choice, nothing, lean=(other_form,))

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_sign(self):
        """29C10: the sign of the zero, and the value that the sum keeps."""
        def same_sign(doc):
            self.step(doc, "constantMark")["choice"] = 0

        def other_number(doc):
            self.step(doc, "constantMark")["result"] = 1

        def other_mate(doc):
            self.step(doc, "keep")["mate"] += 1

        def as_constant(doc):
            self.step(doc, "constantMark")["rule"] = "constant"
        self.forged("nsz_plus_zero", "composition.json", same_sign, other_number, other_mate, as_constant, lean=(same_sign, other_number, other_mate))

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_condition(self):
        """29C15: the condition of a selection."""
        def other_condition(doc):
            self.step(doc, "arm")["value"] = 0

        def as_equal(doc):
            step = self.step(doc, "arm")
            step["rule"] = "arms"
            del step["value"]
        self.forged("intersection", "composition.json", other_condition, as_equal, lean=(other_condition,))

    def test_the_operand_of_a_rewrite(self):
        """The proof about 0 / a on both sides is no proof if the new side has 0 / b. The two programs differ in this operand only."""
        def lines(y, twice=()):
            return fm.run("ab", fm.number("z", 0), fm.op("r", "G_FDIV", "z", y, flags=fm.A), *twice, out=("p" if twice else "r",))
        twice = fm.op("n", "G_FNEG", "r"), fm.op("p", "G_FNEG", "n")
        pairs = {n: ((), *live(lines("a"), lines(y, twice)), None) for n, y in (("one", "a"), ("other", "b"))}
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, _ = run_legal(Path(tmp) / "run", modules(pairs))
            self.assertEqual([rows[n]["status"] for n in ("one", "other")], [PROVED, "UNSUPPORTED"], rows)
            found = {n: next((Path(tmp) / "run/out/evidence").glob("*-" + n)) for n in pairs}
            doc, contract = (json.loads((found["one"] / n).read_text()) for n in ("composition.json", "contract.json"))
            self.assertIn("rewrite", [s.get("rule") for b in doc["blocks"] for s in b["steps"]])
            jobs = {n: tuple((found["one"] / x).read_bytes() for x in (n, evidence.statement_name(n))) for n in evidence.planned(doc)}

            def check(name):
                graphs = {s: json.loads((found[name] / f"graph.{s}.json").read_text()) for s in ("old", "new")}
                # With the digests of the other pair, so that Lean decides.
                return region_program.check(dict(doc, graphs={s: digest(g) for s, g in graphs.items()}), graphs, jobs, contract=contract)
            self.assertEqual(check("one")["theorem"], "GMIR.FPProgram.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)")
            with self.assertRaises(region_program.Rejected):
                check("other")

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_refutation(self):
        def one_sum(doc):
            """2 * 3 + 4 has one result for one rounding and for two."""
            doc["inputs"] = dict(zip(sorted(doc["inputs"]), (0x40000000, 0x40400000, 0x40800000)))
        self.forged("fuse_only_mul", "refutation.json", one_sum, lean=(one_sum,))


@fx.real_library_check
class OtherEvidence(unittest.TestCase):
    """29C15.replay: the evidence of a pair is no evidence for other flags, another denormal mode or another observation."""
    NAMES = "fuse", "nsz_plus_zero", "nnan_sum_drop", "fuse_only_mul"

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)

        def job(name):
            with slot():
                run_legal(cls.root / name, modules({name: CASES[name]}))
        each(job, (*cls.NAMES, "fuse_keeps_flag"))

    def attempt(self, name, change=None):
        root = Path(tempfile.mkdtemp(dir=self.root)) / "out"
        shutil.copytree(self.root / name / "out", root)
        path, = (root / "evidence").iterdir()
        if change:
            change(root, path)
            reseal(path)
        try:
            with slot():
                return region_replay.strict(path)["status"]
        except (RegionError, region_replay.proof.Rejected) as exc:
            return f"REJECTED: {exc}"

    def variants(self, name):
        """(kind, side) -> the other text of one snapshot."""
        _, *sides, _ = CASES[name]
        for k, lines in enumerate(sides):
            other = without(lines)
            if other != lines:
                yield ("flags", k), modules({name: ((), other, other)})[0]
                for n, line in enumerate(lines):
                    if PLAIN.search(line):
                        part = [*lines[:n], *without([line]), *lines[n + 1:]]
                        yield (f"flag-{n}", k), modules({name: ((), part, part)})[0]
            yield ("mode", k), in_environment("f32_flush", lines, name)
            more = [*lines, "$vgpr7 = COPY %a(f32)"]
            yield ("observation", k), modules({name: ((), more, more)})[0]

    @native_report.retired(native_report.DOCUMENTS)
    def test_another_snapshot(self):
        jobs = [(name, None, None) for name in self.NAMES] + [(name, key, text) for name in self.NAMES for key, text in self.variants(name)]
        self.assertGreater(len(jobs), 24)
        self.assertEqual({k: v for k, v in each(lambda j: (j[:2], j[2] and rejected(j[2])), jobs) if v}, {})

        def run(job):
            name, key, text = job

            def change(root, path):
                def move(doc):
                    row = doc["snapshots"][("base.before", "base.after")[key[1]]]
                    sha = region_capture.store(root, text.encode())
                    self.assertNotEqual(sha, row["sha256"])
                    row["sha256"] = sha
                edit(path, "capture.json", move)
            return self.attempt(name, change if key else None)
        for (name, key, _), result in zip(jobs, each(run, jobs), strict=True):
            with self.subTest(name, change=key):
                if key is None:
                    self.assertEqual(result, "ACCEPTED")
                else:
                    self.assertRegex(result, r"^REJECTED: .*(profile|graph|contract)(\.(old|new))?\.json")

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_proof_of_another_pair(self):
        """The new side keeps the flag in one pair, and it has none in the other one."""
        def change(root, path):
            other, = (self.root / "fuse_keeps_flag/out/evidence").iterdir()
            (path / "composition.json").write_bytes((other / "composition.json").read_bytes())
        self.assertRegex(self.attempt("fuse", change), "^REJECTED: ")


@fx.real_library_check
class Statements(unittest.TestCase):
    """`gmir verify FILE` has its own reader. It has a meaning for `nnan` and `ninf` on some operations, and it refuses the other flags."""
    CAST = "inputs %x:_({0})\n%r:_({1}) = {2} %x\nret %r\n=>\n%w:_({3}) = {4} %x\n%r:_({1}) = {2} %w\nret %r\n"
    TO_INT = "inputs %x:_({0})\n%r:_({1}) = {2} %x\nret %r\n=>\n%r:_({1}) = {2}_SAT %x\nret %r\n"
    TEST = "inputs %x:_({0})\n%r:_(i1) = G_IS_FPCLASS %x, 3\nret %r\n=>\n%r:_(i1) = G_FCMP floatpred(uno), %x, %x\nret %r\n"
    PAIR = "inputs %x:_(f32), %y:_(f32)\n%r:_(f32) = {} %x, %y\nret %r\n=>\n%r:_(f32) = {} %x, %y\nret %r\n"
    ONE = "inputs %x:_(f32)\n%r:_(f32) = {} %x\nret %r\n=>\n%r:_(f32) = {} %x\nret %r\n"
    LITERAL = "{}%r:_(i8) = G_FPTOUI_SAT {}\nret %r\n=>\nret i8 0\n"
    FORMAT = "fp-format-unknown"
    TEXTS = dict(
        # The defect `statement-s16-proved` of the ledger, for each operation that needs a format.
        s16_signed=(CAST.format("s16", "s16", "G_SITOFP", "s32", "G_SEXT"), "UNSUPPORTED", FORMAT),
        s16_unsigned=(CAST.format("s16", "s16", "G_UITOFP", "s32", "G_ZEXT"), "UNSUPPORTED", FORMAT),
        f16_signed=(CAST.format("s16", "f16", "G_SITOFP", "s32", "G_SEXT"), PROVED, ""),
        s16_to_int=(TO_INT.format("s16", "s32", "G_FPTOSI"), "UNSUPPORTED", FORMAT),
        f16_to_int=(TO_INT.format("f16", "i32", "G_FPTOSI"), PROVED, ""),
        # 0x7e00 is a NaN in f16, and a number above 255 in bf16.
        i16_literal=(LITERAL.format("", "i16 0x7e00"), "UNSUPPORTED", FORMAT),
        f16_literal=(LITERAL.format("%n:_(f16) = G_BITCAST i16 0x7e00\n", "%n"), PROVED, ""),
        bf16_literal=(LITERAL.format("%n:_(bf16) = G_BITCAST i16 0x7e00\n", "%n"), None, ""),
        s16_test=(TEST.format("s16"), "UNSUPPORTED", FORMAT), i16_test=(TEST.format("i16"), None, ""), f16_test=(TEST.format("f16"), PROVED, ""),
        # Flags. A flag without a meaning in this reader gives no verdict. The search does not try an infinity (`ninf_add`).
        nsz_sum=(PAIR.format("nsz G_FADD", "G_FADD"), "UNSUPPORTED", "unmodeled floating-point flag nsz"),
        contract_sum=(PAIR.format("contract G_FADD", "G_FADD"), "UNSUPPORTED", "unmodeled floating-point flag contract"),
        nnan_drop=(ONE.format("nnan G_FNEG", "G_FNEG"), PROVED, ""), nnan_add=(ONE.format("G_FNEG", "nnan G_FNEG"), REFUTED, ""),
        ninf_drop=(ONE.format("ninf G_FNEG", "G_FNEG"), PROVED, ""), ninf_add=(ONE.format("G_FNEG", "ninf G_FNEG"), None, ""))

    def test_statements(self):
        with tempfile.TemporaryDirectory() as tmp, slot():
            paths, out = [], Path(tmp) / "out"
            for name, (text, *_) in self.TEXTS.items():
                paths.append(Path(tmp) / (name + ".txt"))
                paths[-1].write_text(text)
            run = gmir("verify", *paths, "--output", out, env=environment({}))
            self.assertTrue((out / "report.json").is_file(), run.stderr)
            rows = {Path(r["file"]).stem: r for r in json.loads((out / "report.json").read_text())["results"]}
            code, answer, err = replay(out)
        self.assertEqual(code, 0, err)
        # The evidence of a statement has its number.
        again = dict(zip(self.TEXTS, sorted(native_report.manifests(out, answer), key=lambda x: x["evidence"]), strict=True))
        for name, (_, want, reason) in self.TEXTS.items():
            with self.subTest(name):
                claim = again[name]["claim"]["status"]
                self.assertEqual((claim, again[name]["status"]), (rows[name]["status"], "ACCEPTED" if claim in (PROVED, REFUTED) else "NO_EVIDENCE"))
                if want is None:
                    self.assertNotEqual(rows[name]["status"], PROVED, rows[name])
                    continue
                self.assertEqual(rows[name]["status"], want, rows[name])
                self.assertTrue((rows[name].get("reason") or "").startswith(reason), rows[name])


@fx.real_library_check
class Regressions(unittest.TestCase):
    """Fixed flagged pairs and their evidence checks."""

    def check_pairs(self, cases):
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_legal(Path(tmp) / "pairs", modules(cases))
        replays = {x["name"]: x for x in manifests}
        self.assertEqual((set(rows), set(replays)), (set(cases), set(cases)))
        for name, case in cases.items():
            with self.subTest(name):
                row, again = rows[name], replays[name]
                if case[3] in (PROVED, REFUTED):
                    evident(self, name, case, row, again, case[3])
                else:
                    unanswered(self, row, again)
                    if name in fm.OPEN:
                        self.assertEqual(row["status"], "UNSUPPORTED")

    def test_both_sides_have_flags(self):
        """Reassociation of 2^24 + 1 rounds away the unit before subtraction."""
        old, new = fm.ALIAS["alias_difference"][1:3]
        target = float_model.Target()
        self.assertEqual(fastmath_model.Function(old).outcomes({}, target), {(0x3F800000,)})
        self.assertEqual(fastmath_model.Function(new).outcomes({}, target), {(0x3F800000,), (0,)})

        # Keep the two-sided permissions, identity, operand and grouping controls
        # from the named corpus, including the wrong-verdict regressions.
        cases = {n: c for n, c in (fm.CASES | fm.OPEN).items() if all(side != without(side) for side in c[1:3])}
        cases.update(fm.FLAGGED_SUMS)
        self.assertIn("alias_difference", cases)
        self.assertGreater(sum(c[3] == PROVED for c in cases.values()), 15)
        self.assertGreater(sum(c[3] is None for c in cases.values()), 40)
        self.check_pairs(cases)

    def test_a_chain_longer_than_the_limit(self):
        """Thirteen divisions by one are exact. The last reciprocal of 2^-128 overflows, so 0 * inf is NaN."""
        def chain(flags, start=0):
            code = [fm.number("v0", start), fm.number("one", fm.ONE["f32"]), fm.number("d", fm.TINY)]
            for k in range(1, 14):
                code.append(fm.op(f"v{k}", "G_FDIV", f"v{k-1}", "one", flags=flags))
            return fm.run("", *code, fm.op("r", "G_FDIV", "v13", "d", flags=flags))

        flagged, plain = chain(fm.A), chain("")
        self.assertGreater(14, float_flags.ALTERNATIVES)
        sites = [k.split(":")[0] for k in keys(flagged) if k.startswith(("G_FMUL", "FP_REWRITE"))]
        self.assertEqual(sites, ["G_FMUL", "FP_REWRITE"] * float_flags.ALTERNATIVES + ["FP_REWRITE"] * 2)
        self.assertEqual(fastmath_model.Function(plain).outcomes({}, float_model.Target()), {(0,)})
        self.assertEqual(fastmath_model.Function(flagged).outcomes({}, float_model.Target()), {(0,), (0x7FC00000,), (0xFFC00000,)})
        # A positive finite divisor preserves the zero sign, even on the last division.
        negative = chain("", 0x80000000)
        zero, minus_zero = fm.bits("", 0), fm.bits("", 0x80000000)
        cases = {"drop_chain": ((), flagged, plain, None),
                 "preserve_positive_zero": ((), plain, zero, PROVED),
                 "preserve_negative_zero": ((), negative, minus_zero, PROVED),
                 "wrong_chain_result": ((), plain, fm.bits("", fm.ONE["f32"]), REFUTED),
                 "wrong_chain_sign": ((), negative, zero, REFUTED),
                 "wrong_chain_nan": ((), plain, fm.bits("", 0x7fc00000), REFUTED)}
        for name, (want, code) in fm.LONG_CHAINS.items():
            with self.subTest(name):
                links = [(dst, args) for dst, _, flags, _, args, _ in fastmath_model.parse(code) if flags]
                self.assertGreater(len(links), float_flags.ALTERNATIVES)
                for (dst, _), (_, args) in zip(links, links[1:]):
                    self.assertIn(dst, args)
                expanded = keys(code)
                self.assertTrue(any(k.startswith("FP_REWRITE") for k in expanded))
                self.assertTrue(any(k.startswith("FP_PICK") for k in expanded))
                sides = (code, without(code)) if want == PROVED else (without(code), code)
                cases[name] = ((), *sides, want)
        self.assertGreater(sum(w == PROVED for w, _ in fm.LONG_CHAINS.values()), 1)
        self.assertGreater(sum(w == REFUTED for w, _ in fm.LONG_CHAINS.values()), 2)
        self.check_pairs(cases)

    def test_a_verdict_without_evidence_is_an_error(self):
        """For a function verdict, each part of the evidence is necessary, and a row without a verdict has no claim."""
        test, case = unittest.TestCase(), CASES["nsz_plus_zero"]
        row = dict(status=PROVED, scope="Function", function=dict(status=PROVED, theorem=TOP.format("FPProgram"), axioms=AXIOMS))
        again = dict(status="ACCEPTED", claim=dict(status=PROVED), function=dict(status=PROVED))
        evident(test, "f", case, row, again, PROVED)
        for one, other in ((dict(row, function=None), again), (dict(row, scope="ValueSlice"), again), (dict(row, function=dict(row["function"], theorem="True")), again),
                           (row, dict(again, function=None)), (row, dict(again, status="NO_EVIDENCE")), (row, dict(again, claim=dict(status="UNKNOWN")))):
            with self.subTest(one, again=other), self.assertRaises((AssertionError, TypeError)):
                evident(test, "f", case, one, other, PROVED)
        gap = dict(row, status="UNKNOWN", function=dict(status="UNKNOWN"))
        unanswered(test, gap, dict(claim=dict(status="UNKNOWN")))
        for one, other in (gap, dict(claim=dict(status=PROVED))), (gap, None), (dict(gap, function=row["function"]), dict(claim=dict(status="UNKNOWN"))):
            with self.subTest(one, again=other), self.assertRaises(AssertionError):
                unanswered(test, one, other)

    def test_the_model_finds_another_expression(self):
        """The executor calls a proof of each pair of ALIAS wrong, and no proof of an unchanged expression."""
        for name in (*fm.ALIAS, "kept_chain", *("kept_" + n for n in fm.KEPT)):
            # A changed denominator distinguishes 0/1 from 0 * reciprocal(2^-128).
            values = (fm.ONE["f32"], fm.TINY) if name == "alias_operand" else (
                (fm.B24, fm.ONE["f32"], fm.MB24) if name.startswith("kept_") else ())
            self.assertEqual(permitted_pair(name, values), name not in fm.ALIAS, name)


if __name__ == "__main__":
    unittest.main()
