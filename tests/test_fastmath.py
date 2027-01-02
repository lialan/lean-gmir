"""Fast-math flags, `nneg` and the boundary to approximate arithmetic (Phase 2.9, 29C08 to 29C15 and section E).

`Table` and `Import` use Python only. `Snapshots`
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
from native_report import Limit, at_limit
import region_fixtures as fx
import fastmath_cases as fm
import legal_mir
from float_cases import live
from float_verdicts import (AXIOMS, LICENSED, PROVED, REFUTED, REJECTED, Verdicts, evident, modules, rejected, run_lean, run_legal,
                            run_texts, unanswered)
from slots import each, slot
from gmir_cli import environment, gmir, replay
from test_float_inventory import compiler, need
from test_region_convert import in_environment

IDS = [f"29C{k:02d}" for k in range(8, 16)]
LEDGER = json.loads((fx.ROOT / "tests/data/float-ledger.json").read_text())
PLAIN = re.compile(r"(?<== )(?:(?:nnan|ninf|nsz|arcp|contract|afn|reassoc|nneg|nofpexcept) )+(?=G_)")


def without(lines):
    """The function without its flags."""
    return [PLAIN.sub("", s) for s in lines]


# A form without a meaning on the old side, and the operation without the flag on the new side.
GAPS = {"gap_" + n: (("29C15.unknown",), *live(lines, without(lines)), reason) for n, (lines, reason) in fm.GAPS.items()}
# Section E. The operation is the reason. G_FREM, G_FMODF, G_FLDEXP and the steps of a division are deferred, and not approximate.
APPROXIMATE = {"approx_" + n: (("E",), old, new, "approximate") for n, (_, old, new) in fm.APPROXIMATE.items()}
CASES = {**fm.CASES, **fm.OPEN, **GAPS, **APPROXIMATE}
# A second evaluation of a choice fails at import. The remaining open
# comparisons reach the nondeterministic-value check in the proof search.
RECALCULATED = (set(fm.ONE_CHOICE) - {"undefined_free", "undefined_mixed"}) | {"fast_chain"}
for name in RECALCULATED:
    CASES[name] = (*CASES[name][:3], "fp-flags: a second calculation of G_")

# The fourth field of CASES comes from the pin. The driver has another answer for the pairs below, by decision:
# - ffd02951: a proof that uses a rewrite of `contract` or `arcp` has the verdict LICENSED, and 3aee9182: the same for `reassoc`. If the
#   proof uses no rewrite, the verdict is PROVED, also if the new side does not have the flag.
# - d8aa3630 and 198c02bd: a flag gives no counterexample if a rewrite without a model is possible. This is so for each `reassoc`, for two sums
#   with `contract`, and for a sum with `contract` and a constant operand. a / (b / c) has no model, so it has no proof.
#   One product with `contract` alone has no rewrite if its operands are arguments, so the wrong pair has a counterexample.
# - A flag gives no counterexample if an operand of the operation is a constant or a calculated value, because LLVM can write such an operand
#   in another form. `arcp` gives none at all: x / y, x * (1 / y) and 1 / (y / x) have no end.
# - 21d418bb: an operation without a meaning is equal to the same operation with equal operands.
# - `fuse_bf16` is LICENSED too. G_FADD and G_FMUL on bf16 have their model (`arithRun`), G_FMA on bf16 permits one rounding and two
#   (`fmaValue` in GMIR/FPFused.lean), and the fused form that `contract` permits is the same operation as the new G_FMA.
# - bd044829: a change that drops `nnan` or `ninf` has a proof, so `fuse_fast` is LICENSED for `contract`. `nsz` on G_SELECT has a meaning.
# - A difference that is only the sign of a zero result with `nsz` gives no counterexample. LLVM can change this sign in one use of the result
#   and keep the other uses (InstructionSimplify.cpp, simplifyFNegInst).
# - 6f0b880b, 270ebaac and 214f8860 give G_FREM, G_FLDEXP and G_FMODF their exact meaning.
# - 47eaae7d: llvm.amdgcn.div.fixup has no full meaning if its quotient can be a NaN, so here a change of it has no counterexample.
ANSWERS = {
    **dict.fromkeys(("fuse", "fuse_bf16", "fuse_f64", "fuse_fast", "fuse_keeps_flag", "fuse_older_types", "intersection", "reciprocal", "reciprocal_f16",
                     "reciprocal_back", "five_thirds_f16", "five_thirds_f32", "five_thirds_f64", "divisor_subnormal", "reassociate", "reassociate_product",
                     "kept_reassociate"), LICENSED),
    **dict.fromkeys(("fuse_witness_kept", "gap_nsz_select", "gap_nsz_minnum", "approx_fsin_kept", "approx_flog2_kept", "approx_rcp_kept",
                     "approx_rsq_kept"), PROVED),
    **dict.fromkeys(("approx_frem", "approx_fldexp", "approx_fmodf"), REFUTED),
    **dict.fromkeys(("fuse_reassociate", "fuse_witness_only_add", "contract_2_24", "reassociate_inner", "reassociate_outer",
                     "reassociate_two_uses", "no_union", "no_union_reassociate", "reciprocal_nested", "fuse_witness_only_mul",
                     "nsz_two_uses", "nsz_users_equal", "nsz_users_equal_minus", "approx_div_fixup"), None)}
ANSWERED = {n: (*c[:3], ANSWERS.get(n, c[3])) for n, c in CASES.items()}


class Table(unittest.TestCase):

    def test_a_wrong_expectation_is_found(self):
        """The flag is the only difference between these pairs, and their expected results are opposite."""
        for a, b in ("nnan_self", "nnan_self_without"), ("ninf_sum", "ninf_sum_without"), ("nsz_plus_zero", "nsz_plus_zero_without"), (
                "fuse", "fuse_without"), ("reassociate", "reassociate_without"), ("reciprocal", "reciprocal_without"):
            with self.subTest(a):
                self.assertEqual((without(CASES[a][1]), CASES[a][2]), CASES[b][1:3])
                self.assertEqual((CASES[a][3], CASES[b][3]), (PROVED, REFUTED))

    def test_the_vectors_of_the_ledger(self):
        """The constants of the cases that name a frozen number of 29C08 to 29C15."""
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


class Snapshots(unittest.TestCase):
    def test_the_snapshots_are_valid_mir(self):
        """The MachineVerifier of capture compiler 57ec09d1 accepts each function before the legalizer."""
        need(compiler(), "the compiler of tests/data/float-captures.json (GMIR_TEST_FLOAT_LLC)")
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
    cases, shards = ANSWERED, 12

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES) - set(REJECTED))
        for want in native_report.DECIDED:
            self.decided(want, *(n for n, c in self.cases.items() if c[3] == want))
        self.refused(*(n for n, c in self.cases.items() if c[3] not in native_report.DECIDED))
        self.assertEqual({n for n, c in CASES.items() if c[3] is None}, set(fm.OPEN) - RECALCULATED)

    def test_the_answers_agree_with_the_pin(self):
        """No answer is the opposite of the expected result of the pin."""
        for name, want in ANSWERS.items():
            with self.subTest(name):
                first = CASES[name][3]
                self.assertNotEqual(first, want)
                self.assertNotEqual({first, want} - {LICENSED}, {PROVED, REFUTED})

    def test_the_original_value(self):
        """The pairs that a rewritten value in the test of a value flag makes correct. Strict replay repeats that there is no proof."""
        self.refused(*fm.WRONG)

    def test_two_expressions_with_one_ordinary_result(self):
        """Both sides have the flags, and the new side has another constant, operand, order or grouping. Strict replay repeats that there is no
        verdict. An unchanged expression of one operation keeps its verdict."""
        self.refused(*fm.ALIAS, "original_drop", "kept_chain", "kept_fusion")
        self.decided(LICENSED, "kept_reassociate")
        self.decided(PROVED, *("kept_" + n for n in fm.KEPT))

    def test_one_execution_has_one_choice(self):
        """No proof and no refutation has two choices of one execution. Strict replay repeats that there is no verdict. The function has a
        verdict if the second calculation has no choice, or if only the test of a value flag reads it. The pairs with `contract` on a product
        of two constants have no counterexample."""
        self.refused(*fm.ONE_CHOICE, "fast_chain")
        self.decided(PROVED, "original_chain", "original_minimum", "original_division", "original_f16", "original_bf16")
        self.decided(LICENSED, "fuse_fast")

    def test_the_fixed_numbers(self):
        """The numbers of the ledger as constants of the functions: 29C09.removed, 29C10.beyond, 29C10.bitcast, 29C13.removed and
        29C13.special. A refutation needs no input, so it is about these numbers."""
        self.decided(REFUTED, *self.FIXED)
        for name in self.FIXED:
            self.assertEqual(self.rows[name]["function"]["inputs"], {}, name)
        self.decided(PROVED, "ninf_overflow_class", "ninf_finite_sum", "nsz_users_plus", "nsz_users_minus", "divisor_zero", "divisor_zero_without",
                     "divisor_infinity", "divisor_infinity_without", *(
                         f"five_thirds_{ty}{n}" for ty in fm.FIVE for n in ("_kept", "_other", "_same")))
        self.decided(LICENSED, "divisor_subnormal", *(f"five_thirds_{ty}" for ty in fm.FIVE))
        self.refused("contract_2_24")       # A constant operand of a sum with `contract` can be a product that LLVM folded.
    FIXED = ("ninf_overflow_class_without", "nsz_infinity_times_zero", "nsz_nan_times_zero",
             "nsz_users_without", "nsz_inverse_of_zero_without", "divisor_subnormal_without", "fuse_witness_without", *(
                 f"five_thirds_{ty}_{n}" for ty in fm.FIVE for n in ("without", "changed")))

    def item(self, item, proved, refuted, undecided=0, licensed=0):
        """All pairs of a ledger item. The numbers are written here, so a lost pair is an error."""
        for want, count in ((PROVED, proved), (REFUTED, refuted), (LICENSED, licensed), (None, undecided)):
            names = [n for n, c in self.cases.items() if (c[3] == want or want is None and c[3] not in native_report.DECIDED) and any(
                x.startswith(item + ".") for x in c[0])]
            self.assertEqual(len(names), count, (item, want))
            self.refused(*names) if want is None else self.decided(want, *names)

    def test_29c08(self):
        self.item("29C08", 5, 6, 4)

    def test_29c09(self):
        self.item("29C09", 6, 6, 4)

    def test_29c10(self):
        """The refutation without the flag has -0 as its input."""
        self.item("29C10", 7, 10, 3)
        self.assertEqual(self.rows["nsz_plus_zero_without"]["function"]["inputs"], {"$vgpr0": 0x80000000})

    def test_29c11(self):
        self.item("29C11", 3, 5, 6, licensed=5)

    def test_29c12(self):
        self.item("29C12", 4, 4, 6, licensed=3)

    def test_29c13(self):
        self.item("29C13", 18, 11, 5, licensed=7)

    def test_29c14(self):
        self.item("29C14", 1, 1, 2)

    def test_29c15(self):
        self.item("29C15", 22, 1, 58, licensed=2)

    def test_section_e(self):
        """No approximate operation has a value, also with `afn`. The same operation on both sides gives one value, also
        for a pure intrinsic of the target. G_FREM, G_FLDEXP and G_FMODF are exact, and their result is not their operand."""
        self.assertEqual(len(APPROXIMATE), 38)
        self.decided(PROVED, "approx_fsin_kept", "approx_flog2_kept", "approx_rcp_kept", "approx_rsq_kept")
        self.decided(REFUTED, "approx_frem", "approx_fldexp", "approx_fmodf")
        self.refused(*(n for n in APPROXIMATE if n not in ANSWERS))


@fx.real_library_check
class ExtremeNSZ(Verdicts, unittest.TestCase):
    cases, shards = fm.extreme_pairs(), 3

    def test_signed_zeros(self):
        self.assertEqual(set(self.rows), set(self.cases))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in self.cases.items() if c[3] == want))
        self.refused(*(n for n, c in self.cases.items() if c[3] not in native_report.DECIDED))
        for name, case in self.cases.items():
            if case[3] is None:
                self.assertEqual(self.rows[name]["status"], "UNKNOWN", name)

    def test_pinned_mir(self):
        """Check the model pin as well as the Phase 2.9 capture compiler used by run_legal."""
        for text in modules(self.cases):
            self.assertIsNone(legal_mir.errors(need(fx.LLC, "LLVM model compiler (LLC)"), text))

    def test_denormal_mode(self):
        name = "fmaximum_drop"
        texts = [in_environment("f32_flush", side, name) for side in self.cases[name][1:3]]
        rows, (again,) = run_legal(self.root / "flush", texts)
        self.assertEqual((rows[name]["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2)
        self.assertTrue(rows[name]["reason"])


def field(lines):
    """The same function with a G_UBFX of $vgpr6 and $vgpr7. It has a range, and its operands stay in it (GMIR/InRange.lean)."""
    head = ["%950:_(i32) = COPY $vgpr6", "%951:_(i32) = COPY $vgpr7", "%952:_(i32) = G_CONSTANT i32 15", "%954:_(i32) = G_CONSTANT i32 1",
            "%955:_(i32) = G_AND %951, %952", "%957:_(i32) = G_UBFX %950, %955(i32), %954"]
    return [*head, *(x for x in lines if x != "bb.0:" and not x.startswith("liveins:")), "$vgpr8 = COPY %957(i32)"]


@fx.real_library_check
class Ranges(unittest.TestCase):
    """A flag and an operation with a range in one function. The claim is then about each reading of a poison operand."""
    # A selected result of a flag has no theorem for each reading, so these correct pairs have no verdict (tests/data/float-ledger.json).
    OPEN = "nsz_plus_zero", "nsz_drop", "fuse", "fuse_fast"
    CASES = {n: ((), *live(field(CASES[n][1]), field(CASES[n][2])), None if n in ("nsz_plus_zero", "nsz_drop", "fuse", "fuse_fast") else CASES[n][3])
             for n in (*OPEN, "nnan_drop", "nnan_self", "nnan_sum_drop", "nnan_sum_add", "nsz_plus_zero_without", "nsz_add", "fuse_without",
                       "contract_2_24")}
    # Known limits (docs/supported.md, "Operand ranges"): the reason of the pairs that must have the verdict of CASES and have none.
    LIMITS = {**dict.fromkeys(("nnan_drop", "nnan_self"), "unsupported G_FCMP"), "fuse_without": "unsupported G_FMUL",
              **dict.fromkeys(("nnan_sum_drop", "nnan_sum_add", "nsz_plus_zero_without", "nsz_add"), "unsupported G_FADD"),
              "contract_2_24": "unsupported G_FADD: instruction flags"}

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
                if name in self.LIMITS:
                    at_limit(self, row, Limit(want, "UNSUPPORTED", self.LIMITS[name]), again)
                    continue
                self.assertEqual((row["status"], row["scope"], again["function"]["status"]), (want, "Function", want), row)
                self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])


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
        llc = need(compiler(), "the compiler of tests/data/float-captures.json (GMIR_TEST_FLOAT_LLC)")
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
        for (rows, manifests), want in zip(found, (LICENSED, REFUTED), strict=True):
            replays = {x["name"]: x for x in manifests}
            for name in ("fuse_f32", "fuse_f16"):
                with self.subTest(name, want=want):
                    row, again = rows[name], replays[name]
                    if (name, want) == ("fuse_f16", REFUTED):
                        # A caller reads only the 16 bits of `half`. The counterexample of the search differs in the other bits too.
                        self.assertEqual((row["status"], again["status"], again["claim"]["status"]), ("UNKNOWN", "ACCEPTED", "UNKNOWN"), row)
                        self.assertIn("the results can be equal in the 16 bits of the IR result type", row["reason"])
                        continue
                    self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                    self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]), ("ACCEPTED", want, want), again)
        rows = found[0][0]
        self.assertEqual([rows[n]["status"] for n in ("separate_f32", "only_add_f32")], ["NO_GMIR_CHANGE"] * 2)


@fx.real_library_check
class Environments(unittest.TestCase):
    def test_no_verdict_in_another_environment(self):
        """29C15.replay: a pair that is proved in the default environment has no verdict in another one. The exception is the fusion of a sum in
        a mode that flushes the inputs and the results of f32 (f7312373): the pair has one permitted fusion there too."""
        jobs = [(name, mode) for name in ("fuse", "nsz_plus_zero") for mode in ("f32_flush", "strictfp")]
        self.assertEqual({CASES[n][3] for n, _ in jobs}, {PROVED})
        with tempfile.TemporaryDirectory() as tmp:
            def job(item):
                name, mode = item
                with slot():
                    return run_legal(Path(tmp) / "-".join(item), [in_environment(mode, CASES[name][k], name) for k in (1, 2)])
            for (name, mode), (rows, (again,)) in zip(jobs, each(job, jobs), strict=True):
                with self.subTest(name, mode=mode):
                    if (name, mode) == ("fuse", "f32_flush"):
                        evident(self, rows[name], again, LICENSED)
                        self.assertEqual(rows[name]["environment"], dict(fp32Input="preservesign", fp32Output="preservesign",
                                                                         fp64FP16Input="ieee", fp64FP16Output="ieee"))
                        continue
                    self.assertEqual((rows[name]["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2, rows[name])
                    self.assertTrue(rows[name]["reason"])


@fx.real_library_check
class Forgery(unittest.TestCase):
    """Strict replay rejects the evidence after each change, also with new digests. Lean itself rejects the changes in `lean`."""
    cases = CASES

    def test_the_operand_of_a_rewrite(self):
        """The proof about 0 / a on both sides is no proof if the new side has 0 / b. The two programs differ in this operand only. The new side
        does not have the flag of the old side."""
        def lines(y, flags=""):
            return fm.run("ab", fm.number("z", 0), fm.op("r", "G_FDIV", "z", y, flags=flags))
        pairs = {n: ((), *live(lines("a", fm.A), lines(y)), None) for n, y in (("one", "a"), ("other", "b"))}
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, _ = run_legal(Path(tmp) / "run", modules(pairs))
            self.assertNotIn(rows["other"]["status"], native_report.DECIDED, rows)
            self.assertEqual(rows["one"]["status"], PROVED, rows)

            def claim_it(report):
                functions = report["runs"][0]["functions"]
                functions["other"] = dict(functions["one"], index=functions["other"]["index"], claim="claim-other.lean")
            changed = native_report.forged(Path(tmp) / "run/out", Path(tmp) / "forged", "report.json", claim_it)
            shutil.copy(changed / rows["one"]["claim"], changed / "claim-other.lean")
            native_report.rejected(gmir("replay", "--strict", "--evidence", changed))


@fx.real_library_check
class Statements(unittest.TestCase):
    """`gmir verify FILE` reads one rewrite. It has a meaning for the flags, and it needs a format for each 16-bit operand."""
    CAST = "inputs %x:_({0})\n%r:_({1}) = {2} %x\nret %r\n=>\n%w:_({3}) = {4} %x\n%r:_({1}) = {2} %w\nret %r\n"
    TO_INT = "inputs %x:_({0})\n%r:_({1}) = {2} %x\nret %r\n=>\n%r:_({1}) = {2}_SAT %x\nret %r\n"
    TEST = "inputs %x:_({0})\n%r:_(i1) = G_IS_FPCLASS %x, 3\nret %r\n=>\n%r:_(i1) = G_FCMP floatpred(uno), %x, %x\nret %r\n"
    PAIR = "inputs %x:_(f32), %y:_(f32)\n%r:_(f32) = {} %x, %y\nret %r\n=>\n%r:_(f32) = {} %x, %y\nret %r\n"
    ONE = "inputs %x:_(f32)\n%r:_(f32) = {} %x\nret %r\n=>\n%r:_(f32) = {} %x\nret %r\n"
    LITERAL = "{}%r:_(i8) = G_FPTOUI_SAT {}\nret %r\n=>\nret i8 0\n"
    # LLVM accepts these types, so the input is valid. This tool needs a format.
    FORMAT = "a 16-bit floating-point value in a rewrite needs the type f16 and not "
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
        # Flags.
        nsz_sum=(PAIR.format("nsz G_FADD", "G_FADD"), PROVED, ""),
        contract_sum=(PAIR.format("contract G_FADD", "G_FADD"), PROVED, ""),     # ffd02951: a removed flag.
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
        # The replay makes each row again and compares it.
        self.assertEqual((code, answer["status"]), (0, "ACCEPTED"), err)
        for name, (_, want, reason) in self.TEXTS.items():
            with self.subTest(name):
                if want is None:
                    self.assertNotEqual(rows[name]["status"], PROVED, rows[name])
                    continue
                self.assertEqual(rows[name]["status"], want, rows[name])
                self.assertTrue((rows[name].get("reason") or "").startswith(reason), rows[name])


def permits(flag, op, what):
    return f"no proof, and no counterexample because the flag {flag} of {op} permits {what}"


# Known limits (docs/supported.md, "Fast-math flags"): the verdict that the pair must have, and the answer without it.
REGRESSION_LIMITS = {
    **dict.fromkeys(("original_chain", "negate_afn_sum_twice"),
                    Limit(PROVED, "UNKNOWN", permits("afn", "G_FADD", "an approximation that has no model"))),
    **dict.fromkeys(("original_f16", "original_bf16"),
                    Limit(PROVED, "UNKNOWN", permits("contract", "G_FMUL", "forms that have no model for this type"))),
    "kept_arcp": Limit(PROVED, "UNKNOWN", permits("arcp", "G_FDIV", "forms that have no model")),
    **dict.fromkeys(("kept_all", "kept_constant", "kept_same"),
                    Limit(PROVED, "UNKNOWN", permits("reassoc", "G_FADD", "rewrites that have no model"))),
    **dict.fromkeys(("preserve_positive_zero", "preserve_negative_zero"),
                    Limit(PROVED, "UNKNOWN", "kernel did not discharge the complete claim")),
    **dict.fromkeys(("forbid_signaling_dividend", "forbid_invalid_quotient"),
                    Limit(REFUTED, "UNSUPPORTED", "too many rewrites under fast-math flags"))}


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
                if name in REGRESSION_LIMITS:
                    self.assertEqual(REGRESSION_LIMITS[name].wanted, case[3])
                    at_limit(self, row, REGRESSION_LIMITS[name], again)
                elif case[3] in native_report.DECIDED:
                    evident(self, row, again, case[3])
                else:
                    unanswered(self, row, again)
                    if name in fm.OPEN:
                        # ffd02951: the flags have a model. The reason names the flag or the instruction without a proof.
                        self.assertIn(row["status"], native_report.OPEN)
                        self.assertTrue(row["reason"])

    def test_both_sides_have_flags(self):
        """Reassociation of 2^24 + 1 rounds away the unit before subtraction."""
        # Keep the two-sided permissions, identity, operand and grouping controls
        # from the named corpus, including the wrong-verdict regressions.
        cases = {n: (*c[:3], ANSWERS.get(n, c[3])) for n, c in (fm.CASES | fm.OPEN).items() if all(side != without(side) for side in c[1:3])}
        cases.update(fm.FLAGGED_SUMS)
        self.assertIn("alias_difference", cases)
        self.assertGreater(sum(c[3] in (PROVED, LICENSED) for c in cases.values()), 15)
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
        # A positive finite divisor preserves the zero sign, even on the last division.
        negative = chain("", 0x80000000)
        zero, minus_zero = fm.bits("", 0), fm.bits("", 0x80000000)
        cases = {"drop_chain": ((), flagged, plain, PROVED),      # The new side is the old one without the flag (ffd02951).
                 "preserve_positive_zero": ((), plain, zero, PROVED),
                 "preserve_negative_zero": ((), negative, minus_zero, PROVED),
                 "wrong_chain_result": ((), plain, fm.bits("", fm.ONE["f32"]), REFUTED),
                 "wrong_chain_sign": ((), negative, zero, REFUTED),
                 "wrong_chain_nan": ((), plain, fm.bits("", 0x7fc00000), REFUTED)}
        for name, (want, code) in fm.LONG_CHAINS.items():
            with self.subTest(name):
                # Each instruction with a flag reads the result of the one before it.
                links = [s.split(" = ") for s in code if PLAIN.search(s)]
                for (left, _), (_, right) in zip(links, links[1:]):
                    self.assertIn(left.partition(":")[0], re.findall(r"%\w+", right))
                sides = (code, without(code)) if want == PROVED else (without(code), code)
                cases[name] = ((), *sides, want)
        self.assertGreater(sum(w == PROVED for w, _ in fm.LONG_CHAINS.values()), 1)
        self.assertGreater(sum(w == REFUTED for w, _ in fm.LONG_CHAINS.values()), 2)
        self.check_pairs(cases)

    def test_a_verdict_without_evidence_is_an_error(self):
        """For a function verdict, each part of the evidence is necessary, and a row without a verdict has no claim."""
        test = unittest.TestCase()
        row = dict(status=PROVED, scope="Function", function=dict(status=PROVED, theorem="beforeP.Refines afterP", axioms=AXIOMS))
        again = dict(status="ACCEPTED", claim=dict(status=PROVED), function=dict(status=PROVED))
        evident(test, row, again, PROVED)
        for one, other in ((dict(row, function=None), again), (dict(row, scope="ValueSlice"), again), (dict(row, function=dict(row["function"], theorem="True")), again),
                           (row, dict(again, function=None)), (row, dict(again, status="NO_EVIDENCE")), (row, dict(again, claim=dict(status="UNKNOWN")))):
            with self.subTest(one, again=other), self.assertRaises((AssertionError, TypeError)):
                evident(test, one, other, PROVED)
        gap = dict(row, status="UNKNOWN", function=dict(status="UNKNOWN"))
        unanswered(test, gap, dict(claim=dict(status="UNKNOWN")))
        for one, other in (gap, dict(claim=dict(status=PROVED))), (gap, None), (dict(gap, function=row["function"]), dict(claim=dict(status="UNKNOWN"))):
            with self.subTest(one, again=other), self.assertRaises(AssertionError):
                unanswered(test, one, other)


if __name__ == "__main__":
    unittest.main()
