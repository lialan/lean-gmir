# Floating-point assets (29G01)

This document lists the floating-point definitions and theorems of lean-rj-arith and of lean-gmir, and it names one owner
for each concept. A file that exists is no proof of a property. The table codes separate a complete theorem, a partial
lemma, vectors only, a target mode and a missing asset.

| Repository | Commit | Citation |
|---|---|---|
| lean-rj-arith | `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` | the first part, and the prefix `arith:` |
| lean-gmir | `d900a6cc70e74c48dcc86fa75b5e76a9ad73e150` | Source citations and LLVM pin checks. The historical stage label in the forms and ledger remains `c7b6d980c8b2b49da5d8336c82a0f115148454dc`. |

[freeze.py](freeze.py) reads each citation from the Git object of the commit. `thm` means that the line declares a theorem.
`def` means that it declares a definition, which proves nothing about LLVM.

**Build.** [arith_build.py](arith_build.py) exported the commit and built `RjArith` with Lean 4.37.0.
[arith-build.json](arith-build.json) is the record: no error, no `sorry`, the axioms of each cited declaration, and two
comparisons with an independent reference. lean-gmir has no Lake dependency on this library at the base.

# Part 1: lean-rj-arith

## Main result

- No mandatory opcode has a complete theorem against its LLVM contract, in any format.
- The library has complete theorems for some primitives: bit classification, encoding of
  representable values, and round to odd at 53 bits before the final rounding.
- No theorem states that `round` returns the nearest representable value. The definition computes
  it, and tests compare it with a reference.
- Most operations are definitions that agree with test vectors. Many of them are models of one
  AMDGPU instruction mode or of the x86-64 host. They select one NaN result. LLVM permits a set.

## Limits of this inventory

- Theorems proved with `bv_decide` use a native-evaluation axiom for each call. Files marked `[bv]` contain such
  proofs. The key `other` in arith-build.json counts these axioms for each cited declaration. The policy of
  `gmir:tests/Trust.lean` accepts only `propext`, `Classical.choice` and `Quot.sound`. Thus a theorem with another axiom
  cannot support a verdict. The files in `RjArith/Float/` do not contain `bv_decide`.
- Theorems with a name that ends in `_examples` or `_boundaries` evaluate fixed inputs. This
  inventory counts them as tests.

## Primitives

### Complete theorems

Each theorem is complete only for the property in the table.

| Property | Domain | Theorem |
|---|---|---|
| NaN test equals one mask and one comparison | all bit patterns of f32, f16, bf16 | `thm arith RjArith/Float/Unpacked.lean:56 isNaN_f32`, `thm arith RjArith/Float/Unpacked.lean:63 isNaN_f16`, `thm arith RjArith/Float/Unpacked.lean:70 isNaN_bf16` |
| Infinity and zero tests, same form | f32, f16, bf16 | `thm arith RjArith/Float/Unpacked.lean:107 isInf_f16`, `thm arith RjArith/Float/Unpacked.lean:114 isInf_bf16`, `thm arith RjArith/Float/Unpacked.lean:161 isZero_bf16` |
| Decode of an encoded finite value | each IEEE format, thus all four mandatory formats | `thm arith RjArith/Float/RoundTheory.lean:479 IsIeee.decode_encode` |
| A representable nonzero value does not change when it is rounded | each IEEE format, each rounding mode, no output flush | `thm arith RjArith/Float/RoundTheory.lean:559 IsIeee.decode_round_fits` |
| A finite value has only one encoding | each IEEE format | `thm arith RjArith/Float/FmaInteger.lean:646 Format.IsIeee.eq_of_finiteValue_eq` |
| `round` depends only on the exact value | each format | `thm arith RjArith/Float/RoundTheory.lean:162 round_congr_equiv` |
| Round to odd with 3 more bits does not change the final rounding | each format | `thm arith RjArith/Float/RoundTheory.lean:334 round_roundOdd` |
| The same through an f64 intermediate, for FMA of finite inputs | f32 and f16 inputs, result with `manBits + 3 ≤ 53` | `thm arith RjArith/Float/RoundTheory.lean:779 round_f64_roundOdd_fma_f32`, `thm arith RjArith/Float/RoundTheory.lean:800 round_f64_roundOdd_fma_f16` |
| Rounding with a signed format with subnormals does not raise invalid | each such format | `thm arith RjArith/Float/Round.lean:451 round_invalid_signed` |

The four mandatory formats satisfy the IEEE premise:
`thm arith RjArith/Float/RoundTheory.lean:439 isIeee_f16`,
`thm arith RjArith/Float/RoundTheory.lean:440 isIeee_bf16`,
`thm arith RjArith/Float/RoundTheory.lean:441 isIeee_f32`,
`thm arith RjArith/Float/RoundTheory.lean:442 isIeee_f64`.

### Definitions

| Concept | Definition | Evidence |
|---|---|---|
| Format parameters | `def arith RjArith/Float/Format.lean:59 Format`, `def arith RjArith/Float/Format.lean:84 f16`, `def arith RjArith/Float/Format.lean:86 bf16`, `def arith RjArith/Float/Format.lean:88 f32`, `def arith RjArith/Float/Format.lean:90 f64` | width theorems |
| Exact dyadic value | `def arith RjArith/Float/Exact.lean:228 Exact` | lemmas for add and multiply in `RoundTheory.lean` |
| Exact division and square root with a sticky bit | `def arith RjArith/Float/Exact.lean:308 div`, `def arith RjArith/Float/Exact.lean:331 sqrt` | examples only. No theorem links them to the real quotient or root |
| Rounding, 5 modes, tininess, output flush | `def arith RjArith/Float/Round.lean:289 round`, `def arith RjArith/Float/Round.lean:92 RoundOpts` | theorems above, and `oracle/round_ref` |
| Input and output flush of a subnormal | `def arith RjArith/Float/Unpacked.lean:372 flushSubnormal` | `thm arith RjArith/Float/Unpacked.lean:458 Format.special_boundaries` is a test |

### NaN

| Concept | State |
|---|---|
| NaN test | Complete theorems above. For f64 in two 32-bit registers: `thm arith RjArith/Core/NaN.lean:239 isNaN_f64_two` `[bv]` file |
| Quiet operation and default NaN | Definitions: `def arith RjArith/Float/Unpacked.lean:358 quiet`, `def arith RjArith/Float/Unpacked.lean:349 nanBits` |
| Choice of the NaN operand | `def arith RjArith/Float/Unpacked.lean:384 NaNRule` selects one result. The host model uses the x86 rule: `def arith RjArith/Float/Host.lean:43 sse`, and a default NaN with the sign bit set: `def arith RjArith/Float/Host.lean:46 defaultNaN` |
| Permitted NaN set | `def arith RjArith/Core/NaN.lean:134 ElemAllowed` accepts **any** NaN for a free element. `thm arith RjArith/Core/NaN.lean:137 elemAllowed_iff` relates it to its Boolean test. This is a comparison rule for register outputs. It is wider than the LangRef set, thus it is not the LLVM contract. `[bv]` file |

## Mandatory operations

Codes. The table gives the strongest state for each format.

- **T**: complete theorem for the operation. No entry has this code.
- **L**: partial lemma.
- **V**: definition, supported by test vectors or fixed examples only.
- **D**: generic definition that accepts the format. No test of this format was found for it.
- **X**: definition of a target-specific mode, supported by vectors. Do not use it as the generic
  GMIR semantics.
- **M**: missing.

### Core

| Opcode | f16 | f32 | f64 | BF16 | Assets and limits |
|---|---|---|---|---|---|
| G_FCONSTANT | M | M | M | M | No operation. Use the bit pattern. Encoding exists: `def arith RjArith/Float/Format.lean:206 encode` |
| G_FNEG | D | D | D | D | `def arith RjArith/Float/Unpacked.lean:362 negBits`. No theorem |
| G_FABS | D | D | D | D | `def arith RjArith/Float/Unpacked.lean:366 absBits`. No theorem |
| G_FCOPYSIGN | M | M | D | M | f64 only, a bit operation for one image instruction: `def arith RjArith/Amdgpu/Graphics/ImageLod.lean:45 copysignF64`. No theorem |
| G_FCMP | X | V, X | X | D | Generic: `def arith RjArith/Float/Host.lean:386 compare?`. Target: `def arith RjArith/Amdgpu/Compare/Float.lean:145 laneCompare`. L for the complement of a predicate only: `thm arith RjArith/Amdgpu/Compare/Float.lean:72 floatCompareResult_complement` `[bv]` file |
| G_IS_FPCLASS | L, X | L, X | L, X | D | Target: `def arith RjArith/Amdgpu/Compare/Class.lean:56 classIndex`. The NaN mask agrees with the unordered comparison: `thm arith RjArith/Amdgpu/Compare/Class.lean:172 classifyLane_nan_b16`, `thm arith RjArith/Amdgpu/Compare/Class.lean:163 classifyLane_nan_b32`, `thm arith RjArith/Amdgpu/Compare/Class.lean:182 classifyLane_nan_b64`. All ten bits accept each input: `thm arith RjArith/Amdgpu/Compare/Class.lean:193 classifyLane_all`. All four use `bv_decide`. Generic and without the sign: `def arith RjArith/Float/Unpacked.lean:200 classify` |
| G_FCANONICALIZE | M | M | M | M | No operation. `quiet` and `flushSubnormal` are parts |
| G_FADD | X | L, V | V | X | Generic: `def arith RjArith/Float/Host.lean:93 add`. The f32 lemma `thm arith RjArith/Float/Host.lean:118 add_f32_eq` relates two implementations. It does not prove the LLVM contract. f16: `def arith RjArith/Amdgpu/Fp/Half.lean:242 halfBinaryScalarHalf`. BF16: `def arith RjArith/Amdgpu/Fp/Packed.lean:57 packedBf16` |
| G_FSUB | X | V | V | D | `def arith RjArith/Float/Host.lean:157 sub`. The packed BF16 kernel has no subtract operation |
| G_FMUL | X | L, V | V | X | `def arith RjArith/Float/Host.lean:163 mul`, `thm arith RjArith/Float/Host.lean:185 mul_f32_eq` with the same limit as for add |
| G_FDIV | D, X | V, X | V, X | D | `def arith RjArith/Float/Host.lean:216 div`. The target expansion steps are `def arith RjArith/Amdgpu/Fp/Div.lean:215 divisionScale`, `def arith RjArith/Amdgpu/Fp/Div.lean:446 divisionFmas`, `def arith RjArith/Amdgpu/Fp/Div.lean:709 fixupValue`. No theorem states that the complete expansion divides correctly |
| G_FMA | L, X | L, V, X | V, X | L, X | `def arith RjArith/Float/Host.lean:256 fma`, `thm arith RjArith/Float/Host.lean:293 fma_f32_eq`. Finite nonzero f32 sum: `thm arith RjArith/Float/FmaInteger.lean:840 fmaFiniteRoundOdd_eq`. Finite f16 inputs with a nonzero exact result (premise `hs`): `thm arith RjArith/Amdgpu/Fp/HalfFma.lean:77 halfFmaIntermediate_eq_fmaFiniteRoundOdd`. BF16 result: see the condition below |
| G_FMAD | X | X | M | M | `def arith RjArith/Amdgpu/Fp/HalfFma.lean:462 madLane`, `def arith RjArith/Amdgpu/Fp/FmaFamily.lean:247 madLane`. The generic form is a composition of `mul` and `add`. No theorem |
| G_FSQRT | X | V, X | V, X | X | `def arith RjArith/Float/Host.lean:230 sqrt`. Empirical target models: `def arith RjArith/Amdgpu/Math/Models.lean:354 sqrtF32Bits`, `def arith RjArith/Amdgpu/Math/Bf16.lean:35 bf16Evaluate` |

**Condition for the BF16 FMA lemma.** `thm arith RjArith/Amdgpu/Fp/MixedBf16Compat.lean:1001 compatValue_eq`
and `thm arith RjArith/Amdgpu/Fp/MixedBf16Compat.lean:1017 mixedBf16Value_compat` have the premise
`def arith RjArith/Amdgpu/Fp/MixedBf16Compat.lean:580 MixedBf16CompatRoundOdd`. The source text says
that this premise is not proved. Do not report these theorems as unconditional.

### Conversions

| Opcode | f16 | f32 | f64 | BF16 | Assets and limits |
|---|---|---|---|---|---|
| G_FPEXT (source format) | L, V | V | not applicable | V | Finite f16 to f32 keeps the value: `thm arith RjArith/Float/FmaInteger.lean:918 finiteValue_convert_f16_f32`. Generic: `def arith RjArith/Float/Convert.lean:59 widen`, `def arith RjArith/Float/Host.lean:375 convert`. BF16 to f32: `def arith RjArith/Float/Half.lean:35 bf16ToF32`. BF16 to f64: D |
| G_FPTRUNC (result format) | V, X | V | not applicable | L, V | Finite f64 to BF16, four rounding modes, proved equal to `round`: `thm arith RjArith/Amdgpu/Fp/MixedBf16Compat.lean:332 narrow_eq_round`. Generic: `def arith RjArith/Float/Convert.lean:46 narrow`. f32 to f16: `def arith RjArith/Float/Half.lean:62 floatToF16` can return an sNaN |
| G_FPTOSI, G_FPTOUI | M | M | M | M | No definition with a poison result. Only saturating conversions exist |
| G_FPTOSI_SAT, G_FPTOUI_SAT | X | V | X | M | f32 to at most 32 bits: `def arith RjArith/Float/Convert.lean:85 f32ToInteger`. f64 to 32 bits: `def arith RjArith/Amdgpu/Conversion/Basic.lean:258 doubleToI32`, `def arith RjArith/Amdgpu/Conversion/Basic.lean:245 doubleToU32`. f16: `def arith RjArith/Amdgpu/Conversion/Basic.lean:165 convert16Lane`. An i64 result is missing |
| G_SITOFP, G_UITOFP (result format) | V | V | V | D | `def arith RjArith/Float/Convert.lean:70 fromInteger` accepts each magnitude and format. No theorem. The vectors cover the target source widths only. An i64 source has no vector evidence in this inventory |

### Extrema

No theorem exists for an extremum. `thm arith RjArith/Amdgpu/Fp/Binary.lean:612 select_examples` is a test.

| Opcode | f16 | f32 | f64 | BF16 | Assets and limits |
|---|---|---|---|---|---|
| G_FMINNUM, G_FMAXNUM | X | X | X | X | Number rule: `def arith RjArith/Amdgpu/Fp/Binary.lean:104 minmax`, `def arith RjArith/Amdgpu/Fp/Fp64.lean:62 minmaxBits` |
| G_FMINNUM_IEEE, G_FMAXNUM_IEEE | X | X | X | D | IEEE mode with sNaN priority: `def arith RjArith/Amdgpu/Fp/Binary.lean:118 minmaxLegacy`, `def arith RjArith/Amdgpu/Fp/Fp64.lean:78 minmaxLegacyBits` |
| G_FMINIMUM, G_FMAXIMUM | X | X | X | D | Propagation rule of `minmax` and `minmaxBits`. The packed BF16 kernel has only the number rule |
| G_FMINIMUMNUM, G_FMAXIMUMNUM | X | X | X | X | Same definitions as the number rule. No separate operation. The equality of the two LLVM contracts is not proved |

For equal inputs the definitions select by bits, thus -0 is below +0. The LangRef choice for
G_FMINNUM is not the same question. `openPoints` in [forms.json](forms.json) has the texts.

## Test and reference assets (input for 29G04)

| Asset | Independent of the Lean evaluator | Limit |
|---|---|---|
| `oracle/round_ref/fpref.py` | Yes. Python fractions, all four mandatory formats | Checks `round` only. `scripts/ci.sh` does not run it. This stage ran 60000 cases |
| `oracle/host_ieee/gen.c` | Yes. Host C arithmetic for f32 and f64: add, subtract, multiply, divide, square root, FMA, f32 and f64 conversion, f32 comparison | NaN choice is that of the host. No f16 or BF16. This stage ran 60000 cases |
| `oracle/*.c` | Yes. Upstream rocjitsu library | It describes AMDGPU instructions, not GMIR |
| Vector files. Commit contains only `inventory/upstream_vectors.manifest.json` and `inventory/oracle_vectors.manifest.json` | Yes. Same library | Git ignores the vector files. Generate them again or check them against the manifests before use |

`reports/translation_progress.md` gives 0 failures for 2,837,168 vectors, with 10,148 vectors not
translated. This stage did not repeat that test.

# Part 2: lean-gmir

## Main result for lean-gmir

- `Expr` has FP semantics for sign operations, comparison, classification and conversions. It has
  no node for G_FADD, G_FSUB, G_FMUL, G_FDIV, G_FMA, G_FMAD, G_FSQRT, G_FCANONICALIZE or the extrema.
- `FloatingFold` computes these arithmetic operations and the extrema (not G_FSQRT) for constants.
  It is a model of the compiler fold. `GMIR/FoldRequest.lean` states that a response is never a
  proof or a refutation.
- All FP evaluation returns one result. There is no set of permitted NaN results.
- The theorems prove rewrites. No theorem links `pack`, `binary` or `resize` to an independent
  definition of correct rounding.

## Modules

| Module | Content | Proved | Not proved |
|---|---|---|---|
| `GMIR/FPBits.lean` | f16, f32, f64 by width: `def gmir GMIR/FPBits.lean:13 classBit`, `def gmir GMIR/FPBits.lean:27 signOp`, `def gmir GMIR/FPBits.lean:31 copySign`, `def gmir GMIR/FPBits.lean:46 compare` | `thm gmir GMIR/FPBits.lean:50 doubleNeg`, `thm gmir GMIR/FPBits.lean:53 absNeg`, for each width | The meaning of the class bits and predicates |
| `GMIR/FloatingFold.lean` | Constant folds: `def gmir GMIR/FloatingFold.lean:50 pack`, `def gmir GMIR/FloatingFold.lean:70 binary`, `def gmir GMIR/FloatingFold.lean:97 fused`, `def gmir GMIR/FloatingFold.lean:143 minmax`, `def gmir GMIR/FloatingFold.lean:148 resize`, `def gmir GMIR/FloatingFold.lean:166 integer` | Nothing in this file | Rounding, NaN and status correctness. Only tests support them |
| `GMIR/FPRefine.lean` | Two rewrites | `thm gmir GMIR/FPRefine.lean:8 normalBits`: class test after the exponent is set, f32. `thm gmir GMIR/FPRefine.lean:57 narrowHalf`: f16 to i8 through i16, signed and unsigned | Other widths |
| `GMIR/Conversion.lean` | `def gmir GMIR/Conversion.lean:8 fromInteger`, `def gmir GMIR/Conversion.lean:51 toInteger` (f32 to i32, poison when out of range) | Nothing in this file | Nearest-even rounding |
| `GMIR/Float.lean` | Integer extension before a conversion | `thm gmir GMIR/Float.lean:6 convertExtended`, `thm gmir GMIR/Float.lean:12 convertZeroExtended`, for each width | |
| `GMIR/RoundTrip.lean` | f32 and i32 round trips | `thm gmir GMIR/RoundTrip.lean:72 floatIntFloat` for integral inputs, `thm gmir GMIR/RoundTrip.lean:202 intFloatInt` with known-bits facts | f16, f64, BF16 |
| `GMIR/FloatScale.lean` | Width of the exponent in frexp and ldexp rewrites | `thm gmir GMIR/FloatScale.lean:30 frexpResize`, `thm gmir GMIR/FloatScale.lean:43 extendScale` | Value of ldexp |
| `GMIR/BFloat.lean` | f32 to BF16: `def gmir GMIR/BFloat.lean:7 round`, `def gmir GMIR/BFloat.lean:10 truncate` | `thm gmir GMIR/BFloat.lean:15 skipNaN` under a payload premise, `thm gmir GMIR/BFloat.lean:40 oddPreserves` for shifts 17 to 24 | That `round` is nearest even for each f32 input |
| `GMIR/BFloatLower.lean`, `GMIR/BFloat64.lean` | Integer to BF16 through f32 with round to odd | `thm gmir GMIR/BFloatLower.lean:182 roundToOdd32`, `thm gmir GMIR/BFloat64.lean:180 roundToOdd64`, `thm gmir GMIR/BFloatLower.lean:217 arithmeticBits` under a NaN payload premise | The theorems use integer rounding, not a complete BF16 conversion |
| `GMIR/HalfPack.lean` | Raw 16-bit payload layout | `thm gmir GMIR/HalfPack.lean:19 three`, `thm gmir GMIR/HalfPack.lean:26 five` | Not arithmetic |
| `GMIR/Med3.lean` | f32 min and max to median | `thm gmir GMIR/Med3.lean:23 guarded` for ordered bounds, canonical inputs, and `nnan` or a non-NaN input | Denormal modes |
| `GMIR/Region.lean` | FP nodes of `Expr`: `def gmir GMIR/Region.lean:171 truncateFP`, `def gmir GMIR/Region.lean:190 splitFP` | None in this file for FP | |

The files of this table did not change after the preparation of this inventory. `tests/Trust.lean` checks the axioms of the named theorems at the base. `integration/mir.py` accepts
only `nnan` and `ninf` on sign operations and FP casts (and `nnan` on G_FMINNUM), and `nneg` on
G_UITOFP. It rejects the other fast-math flags as not modeled.

## Problems of the base

`gmir diff` has no floating-point operation in `integration/families/`, so a function with one gets no verdict. The
statement path (`gmir verify FILE`) has the evaluator of the table above, with these problems:

1. **`s16` is accepted as binary16.** `integration/mir.py` maps `s16` and `f16` to the width 16, and `GMIR/Decode.lean` tests
   only the width. BF16 has its own token.
2. **One NaN result.** `resize` always quiets a NaN, so it changes 0x7c01 to 0x7e01. LangRef permits more results. The base
   thus gives `REFUTED` for "extend, then truncate, to the value", which is permitted for `f16`.
3. **No environment.** Evaluation has no denormal mode and no `ieee` mode.

`baseDefects` in [ledger.json](ledger.json) has the inputs, the wrong answers and the stage that corrects each of them.

## Overlap and recommended owner

| Concept | lean-gmir | lean-rj-arith | Owner | Reason |
|---|---|---|---|---|
| Format parameters, decode, encode | `def gmir GMIR/FloatingFold.lean:11 fraction` and width tests | `def arith RjArith/Float/Format.lean:59 Format` | lean-rj-arith | A width cannot separate f16 from BF16. A `Format` value can |
| Exact value and rounding | `def gmir GMIR/FloatingFold.lean:50 pack`, `def gmir GMIR/FloatingFold.lean:38 roundQuotient` | `def arith RjArith/Float/Round.lean:289 round` | lean-rj-arith | It has theorems, denormal flush and an independent reference |
| BF16 rounding | `def gmir GMIR/BFloat.lean:7 round` | `round` with `def arith RjArith/Float/Format.lean:86 bf16` | lean-rj-arith for the value. lean-gmir keeps its rewrite theorems | One rounding definition |
| Round to odd | `def gmir GMIR/BFloat.lean:31 odd`, integers | `def arith RjArith/Float/Round.lean:164 roundOdd` | lean-rj-arith for values | `thm arith RjArith/Float/RoundTheory.lean:334 round_roundOdd` is more general |
| Integer to FP | `def gmir GMIR/Conversion.lean:8 fromInteger` | `def arith RjArith/Float/Convert.lean:70 fromInteger` | lean-rj-arith for the value. lean-gmir for `Value` and poison | Existing theorems use the lean-gmir definition, so an equality lemma is necessary |
| FP to integer | `def gmir GMIR/FloatingFold.lean:166 integer`, `def gmir GMIR/FloatingFold.lean:163 saturatingInteger` | `def arith RjArith/Float/Convert.lean:85 f32ToInteger` | lean-gmir | Only lean-gmir has poison, and each result width |
| Class mask and 16 predicates | `def gmir GMIR/FPBits.lean:13 classBit`, `def gmir GMIR/FPBits.lean:40 orderBit` | `def arith RjArith/Amdgpu/Compare/Class.lean:56 classIndex` | lean-gmir | It uses the LLVM bit order. BF16 needs a `Format` parameter |
| Sign operations and copysign | `def gmir GMIR/FPBits.lean:27 signOp`, `def gmir GMIR/FPBits.lean:31 copySign` | `def arith RjArith/Float/Unpacked.lean:362 negBits` | lean-gmir | It has theorems and poison, and all widths. lean-rj-arith has one f64 definition without a theorem |
| NaN result | `def gmir GMIR/FloatingFold.lean:67 propagate`, one result | `def arith RjArith/Float/Unpacked.lean:384 NaNRule`, one result | lean-gmir, as a new set | The set is part of the LLVM contract. The present functions are only candidate members |
| Extrema | `def gmir GMIR/FloatingFold.lean:143 minmax` | `def arith RjArith/Amdgpu/Fp/Fp64.lean:62 minmaxBits` | lean-gmir | LLVM has eight contracts. The library models instruction modes |
| Flags, environment, poison, lanes, memory | partial | none for GMIR | lean-gmir | These are LLVM concepts |
| AMDGPU instruction modes | none | `arith:RjArith/Amdgpu/` | lean-rj-arith | Do not move a flush or NaN rule of a target mode into generic GMIR |

### Known differences between the two models

- **Default NaN.** lean-gmir gives a positive quiet NaN (`def gmir GMIR/FloatingFold.lean:33 invalid`).
  The host model gives a negative one (`def arith RjArith/Float/Host.lean:46 defaultNaN`).
- **NaN operand order in FMA.** lean-gmir examines x, y, z. The host model examines y, x, z.
- **Rounding codes.** lean-gmir uses the LLVM codes 0 to 4 (0 is toward zero). The library uses
  hardware codes (0 is nearest even): `def arith RjArith/Float/Exact.lean:36 RoundingMode.ofField`.

### Adoption conditions

- lean-gmir has no Lake dependency at the base. Stage 29-A decides between an import and a proof of equality. Both projects
  use Lean 4.37.0, and the build of this stage shows that the commit is compatible.
- Prove an equality lemma before you replace a definition that a theorem in `tests/Trust.lean` uses.
  No such lemma exists in either project.
- Do not import a theorem whose key `other` in arith-build.json is not 0.
