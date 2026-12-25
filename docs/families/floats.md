# Floating-point formats, NaN results, denormal modes, comparison, arithmetic and fast-math flags

Declaration: [floats.py](../../integration/families/floats.py). Manual: [Instruction families](../families.md).
The sources and the limits of the other items are in [Formats](../phase29/formats.md), [Environment](../phase29/environment.md),
[Arithmetic](../phase29/arithmetic.md), [Fused operations](../phase29/fused.md) and [Fast-math flags](../phase29/fastmath.md).
Scope: Phase 2.9, items 29A01 to 29A12, 29B01 to 29B13, 29C01 to 29C03 and 29C08 to 29C15. The expected results are in
[ledger.json](../phase29/ledger.json). The conversions from and to an integer are in the family [conversions](conversions.md).
This family reads their formats.

| Opcodes | Meaning | Lean |
| --- | --- | --- |
| `G_FCEIL`, `G_FFLOOR`, `G_INTRINSIC_TRUNC` | Toward positive infinity, negative infinity and zero respectively | `FPIntegral.integral`, `FPIntegral.fixed` |
| `G_INTRINSIC_ROUND`, `G_INTRINSIC_ROUNDEVEN` | Nearest with ties away from zero or to even | `FPIntegral.halfAway`, `FPIntegral.value` |
| `G_FRINT`, `G_FNEARBYINT` | Nearest even in the [accepted environment](../pre-isel/limitations-Dround.md) | `FPIntegral.run` |
| `G_FCONSTANT` | The bit pattern of the constant | An integer constant |
| `G_FNEG`, `G_FABS` | A change of the sign bit | `neg_xor`, `abs_and`, `sign_masks` |
| `G_FPEXT`, `G_FPTRUNC` | One rounding, or one of a set of NaN results | `castRun`, `castRun_nan_iff`, `castValue_round` |
| `G_FCANONICALIZE` | The operand, or a quiet NaN | `canonRun`, `canon_quiet` |
| `G_FCMP` | A function of the bits: the comparison with one of the 16 predicates | `FPBits.orderBit` |
| `G_IS_FPCLASS` | A function of the bits: the value is in a class of the mask | `FPBits.classBit` |
| `G_FCOPYSIGN` | A function of the bits: the first operand with the sign of the second one | `copy_same` |
| `G_FADD`, `G_FSUB`, `G_FMUL`, `G_FDIV`, `G_FSQRT` | One rounding, or one of a set of NaN results | `arithRun`, `rootRun`, `arithRun_nan_iff` |
| `G_FMA` | One rounding of `x * y + z`, or one of a set of NaN results | `fmaRun`, `fmaRun_nan_iff` |
| `G_FMAD` | `G_FMUL` and then `G_FADD` | `fmadRun`, `fmad_steps` |
| `G_FMINNUM`, `G_FMAXNUM`, `G_FMINNUM_IEEE`, `G_FMAXNUM_IEEE`, `G_FMINIMUM`, `G_FMAXIMUM`, `G_FMINIMUMNUM`, `G_FMAXIMUMNUM` | An operand, or one of a set of NaN results | `extremeRun`, `extremeRun_nan_iff` |

[arithmetic.md](../phase29/arithmetic.md) has the meaning, the rules, the evidence and the limits of the comparisons and the basic
arithmetic, and [fused.md](../phase29/fused.md) those of the last three rows. This page is about the other opcodes.

`G_BITCAST`, `COPY`, `G_TRUNC`, `G_ZEXT` and `G_SELECT` also accept registers with a floating-point type. They move bits.

`G_FCMP`, `G_IS_FPCLASS` and `G_FCOPYSIGN` are `derived`: the reader gives them no meaning, and only the hook `project` writes
them, after `region_float.py` read the formats and the environment. `project` also writes the sign operations, the constants and
`G_BITCAST` as integer operations, and it gives a conversion its key. The strategy `float` uses `float_proof.py`.

`G_FPEXT`, `G_FPTRUNC` and `G_FCANONICALIZE` have the sites `cast` and `canon`, and `castIn` and `canonIn` in another denormal mode.
The sites `call`, `call2` and `call3` execute each operation of `FPProgram` with one, two or three operands. The basic arithmetic
has the sites `arith` and `root`. `G_FMA` and the minimum and maximum operations have the site `wide`, and `G_FMAD` has the sites of its
two operations.

## Formats

A format is a name, a width and a fraction size (`FPFormat`). The formats are `f16`, `bf16`, `f32` and `f64`. The
operation gets its formats from the declared types of its registers. A width is no format: `s16` and `i16` give no verdict,
and the reason starts with `fp-format-unknown`. The key of an operation contains the formats, for example `G_FPEXT:f16:f32`.
So `f16` and `bf16` never have the same key.

The same rule applies to the result of `G_FCONSTANT`. The keyword of its immediate (`half`, `bfloat`) is no evidence for the
format of the register, because the verifier compares only the size. If the type and the keyword name two formats, there is no
verdict (`fp-format-mismatch`).

A value is its bit pattern. No step uses a host float, and no step concludes equal bits from equal numbers.

## NaN results

Source: LangRef.md at the model pin, "Behavior of Floating-Point NaN values". The sign is free. The rest is one of these:

1. The preferred NaN: the quiet bit is set, and the payload is zero.
2. Quieting: the payload of the operand with the quiet bit.
3. Unchanged: the fraction of the operand. A zero fraction is an infinity, so it is not a result.
4. An extra payload that the target defines.

`nanAllowed_iff` proves that the executable results are exactly this set.

The pin does not give the extra payloads or the canonical NaN of AMDGPU. They are in the parameter `FPEnv`. A proof
(`FPProgram.Refines`) and a refutation (`FPProgram.Refuted`) hold for each `FPEnv`. A pair whose answer depends on `FPEnv`
gets no verdict, for example `nan_constant_other_payload` in [float_cases.py](../../tests/float_cases.py).

`G_FCANONICALIZE` never returns an unchanged signaling NaN. `G_FNEG` and `G_FABS` keep the quiet bit and the payload.

## One execution, one choice

A conversion is a choice site (`FPInst`, a constructor of the program and not an expression). All readers of its result see
the same bits. Two conversions of the same value can have two different NaN results. A refutation excludes each result of the
old side: the kernel runs the old side with a variable for each unknown bit (`FPProgram.refutes`).

## Rounding

A function without `strictfp` runs with round-to-nearest, ties to even (LangRef.md, "Floating-Point Environment"). Each conversion
is one rounding: `f64` to `f16` and `f64` to `f32` to `f16` can give two different results (`two_roundings`). `castValue_round`
proves that `castValue` is the rounded exact operand, for each pair of formats and each finite operand. `FPFormat.round_nearest`
and `FPFormat.round_even` state what the rounding is. The primitive is `FloatingFold.roundQuotient`.

## Denormal modes

Source: LangRef.md, "denormal_fpenv". The first entry is the output mode, and the second one is the input mode. A second pair
after `float:` is for `f32` only. A function without the attribute has `ieee|ieee`.

| Part | Rule | Lean |
| --- | --- | --- |
| Input | A subnormal operand must be read as zero. The mode of the operand format applies | `Flush.input`, no choice |
| Output | A subnormal result may be zero, and this is not mandatory. The mode of the result format applies | `Flush.output`, one choice for each result of an execution |

`preservesign` keeps the sign of the zero, and `positivezero` gives +0. A NaN is not a subnormal value. `castIn_value_iff` and
`castIn_via_iff` prove that the executable results are exactly the permitted ones. With `ieee` modes, `castIn_ieee` and `canonIn_ieee` give the
operations of the default environment.

The modes are a part of a conversion, of `G_FCANONICALIZE` and of a minimum or maximum operation: `G_FPTRUNC:f32:f16:preservesign:preservesign:ieee:ieee` has the input mode, the input mode and
the `f32` output mode in the reading `flush-widened`, and the output mode. Thus they are in the program that Lean checks, in the claim and in the
evidence. Two modes give two programs, and a proof of one says nothing about the other. An operation with default modes has the
short key.

The text of the pin has open points ([README.md](../phase29/README.md)). `FPEnv` has one parameter for each of them, so a proof
and a refutation hold in each reading. These pairs get no verdict:

- A conversion that reads a subnormal operand between `bf16` and `f32`, if the input mode of the operand format flushes
  (`flush-widened`). The text demands a zero. The lowering of the pin (`lowerFPEXT_BF16`, `lowerFPTRUNC_F32_TO_BF16`)
  calculates the result from the bits of the operand with integer operations, so it keeps the value (`castAt_shift`). The
  truncation without `nnan` also has an `FCMP_UNO`, which only finds a NaN. A value that is wrong in both readings is refuted.
- An extension of a subnormal `bf16` value to `f64`, if `bf16` and `f32` have different input modes. The lowering converts the
  shifted value from `f32`, in the input mode of `f32`.
- A truncation from `f64` to `bf16` that has a subnormal `f32` value between the two formats, if a mode of `f32` flushes and the
  answer depends on it. See the next section.
- A truncation of a negative subnormal `f64` value to `f16` in the input mode `positivezero`: the integer operations of the
  lowering keep the sign.
- `G_FCANONICALIZE` with an output flush and the input mode `ieee`: one text permits the flush, and one text demands it
  (`flush-canonicalize`).
- `G_FCANONICALIZE` in the mode `positivezero`: the sign of the zero for a negative subnormal value.
- A minimum or maximum operation that reads or returns a subnormal value, if the answer depends on the flush (`flush-minmax`,
  [fused.md](../phase29/fused.md)).
- `G_FCANONICALIZE` of `bf16`, if a mode of `bf16` or `f32` is not `ieee`: the reason is `fp-environment-open`. See the text
  below the next table.

### The path of each conversion

LangRef.md gives one rounding, the input mode of the source format and the output mode of the result format. This table has the path in the
pin for each pair of formats. A rule is a line of `AMDGPULegalizerInfo.cpp`, and a step is a line of `LegalizerHelper.cpp`. The
rules 1186, 1188 and 1191 to 1193 have the same numbers in [forms.json](../phase29/forms.json), which cites the pin. The subtarget
changes no scalar row. `in(F)` and `out(F)` are the input mode and the output mode of the format F. The second column has the
floating-point instructions after the legalizer, in their order. `Compiler.test_the_lowering` compares this column with the
output of `llc` for four subtargets.

| Conversion | Instructions | Rule | Modes of each step | Different from LangRef.md |
| --- | --- | --- | --- | --- |
| `f16` to `f32` | `G_FPEXT f16 f32` | 1191 | in(f16), out(f32) | No |
| `f32` to `f64` | `G_FPEXT f32 f64` | 1191 | in(f32), out(f64) | No |
| `f64` to `f32` | `G_FPTRUNC f64 f32` | 1183, 1186 | in(f64), out(f32) | No |
| `f32` to `f16` | `G_FPTRUNC f32 f16` | 1183, 1186 | in(f32), out(f16) | No |
| `f16` to `f64` | `G_FPEXT f16 f32`, `G_FPEXT f32 f64` | 1192 | 2177: in(f16), out(f32), then in(f32), out(f64) | No. The `f32` value is never subnormal (`half_not_subnormal`) |
| `bf16` to `f32` | None | 1193 | 9010 to 9016: a shift of the bits. No mode applies | in(bf16) flushes, and the operand is subnormal |
| `bf16` to `f64` | `G_FPEXT f32 f64` | 1193 | 9010 to 9013: a shift. 9018: in(f32), out(f64) | in(bf16) and in(f32) are different, and the operand is subnormal |
| `f32` to `bf16` | `G_FCMP` | 1188 | 9160 to 9187: integer operations. The comparison only finds a NaN (9178). No mode applies | in(f32) flushes, and the operand is subnormal |
| `f64` to `f16` | None | 1188 | 9058 to 9144: integer operations. No mode applies | in(f64) is `positivezero`, and the operand is negative and subnormal: the sign of the zero |
| `f64` to `bf16` | `G_FPTRUNC f64 f32`, `G_FPEXT f32 f64`, `G_FCMP`, `G_FABS`, `G_FABS`, `G_FCMP`, `G_FCMP` | 1188 | 9206: in(f64), out(f32). 9207: in(f32), out(f64). 9220 and 9225: in(f64). 9246: in(f32), out(bf16), and its lowering has integer operations | A mode of `f32` flushes, and the `f32` value is subnormal |

A result with an output mode is a permission in each row: the integer operations keep a subnormal result, and LangRef.md permits
this. No `f32` value is subnormal in `f64`, so out(f64) has no effect in row 7 and row 10.

`G_FCANONICALIZE` of `bf16` goes through `f32` (rule 1005), except with packed `bf16` instructions (rule 997). The path has three
steps (3492 and 3531 to 3535): `G_FPEXT` with in(bf16) and out(f32), `G_FCANONICALIZE` with in(f32) and out(f32), and `G_FPTRUNC` with
in(f32) and out(bf16). Each step has its own choice. `canonAt` is one operation, so it does not have each result of the path. With
`positivezero|preservesign` the operand `0x8001` can give `0x0000`: the first step flushes its result to +0. `canonAt` gives only
`0x8000` (`canonical_path` in [RegionFloatMode.lean](../../tests/RegionFloatMode.lean)). So this operation has a meaning only if all
modes of `bf16` and `f32` are `ieee`. Then no step has a choice, and the path has the result of the operation. In each other
environment there is no verdict, for each operand:

| Part | Refusal |
| --- | --- |
| Graph and search | `float_env.site_modes`, reason `fp-environment-open: G_FCANONICALIZE of bf16 ..` |
| Program of a proof or a refutation | `region_float.conversion`, and `FPInst.direct` in the type `FPProgram`: Lean has no program with this instruction in another mode |
| Strict replay | It calculates the graph from the snapshot again, with the same functions |

Stage 29-D owns the form (`openForms` in [ledger.json](../phase29/ledger.json)). `G_FCANONICALIZE` of `f16` without 16-bit
instructions goes through `f32` (rule 1097), and that value is never subnormal. So the path has the results of the operation.

| Rows | Product | Lean | Reference model | Cases |
| --- | --- | --- | --- | --- |
| Each row | `float_env.site_modes`, `float_format.value_at` | `castAt` | `float_model.convert` | `pair_*` |
| `bf16` to `f32`, `f32` to `bf16` | `wide` is `ieee` | `castAt_widened`, `castAt_shift` | `read_mode` | `shift_*`, `trip_bf16_*` |
| `bf16` to `f64` | `wide` is in(f32) | `castAt` | `read_mode` | `pair_bf16_f64_*_open` |
| `f64` to `f16` | `wide` is `ieee` | `castAt_widened` | `read_mode` | `pair_f64_f16_plus_open` |
| `f64` to `bf16` | `via_single` | `viaSingle`, `castIn_via_iff` | `through_single` | `via_*` |
| `G_FCANONICALIZE` of `bf16` | Refused, except in the default modes | `FPInst.direct` | `canonical_path` | `canonicalize_bfloat*` |

### `f64` to `bf16`

The lowering (`lowerFPTRUNC_F64_TO_BF16`, for each subtarget) has these steps:

1. `G_FPTRUNC` to `f32`. The output mode of `f32` applies.
2. `G_FPEXT` back to `f64`, and a comparison with the operand. The input mode of `f32` applies.
3. If the two values differ, the last bit of the `f32` result becomes odd.
4. `G_FPTRUNC` from `f32` to `bf16`. The output mode of `bf16` applies.

If no mode changes the `f32` value, this is one rounding. If a mode changes it, the comparison reads a zero, so step 3 also
changes an exact result. `viaSingle` in [FPMode.lean](../../GMIR/FPMode.lean) is the rounded result of these steps, and `castAt`
adds the output mode of step 4. This is the reading `flush-widened` of this conversion, so a proof and a refutation hold for it and for LangRef.md.

Steps 1 and 4 have two results, so an execution has two independent choices: the numbers 0 to 3 give the four combinations
(`castIn_via_iff`, `viaSingle_two_choices`).

Step 4 has two readings, with the field `stepped` of `FPEnv`. LangRef.md demands that it reads a subnormal `f32` value as zero in the
input mode of `f32`. Its own lowering (`lowerFPTRUNC_F32_TO_BF16`) reads the bits. A claim holds for both.

The operand `0x37b4000000000000` is the middle between the `bf16` values 2 and 3 (`viaSingle_tie`). The operand `0xb790000000000000` is the
middle between -0 and the least negative value.

| Environment | Operand | LangRef.md | Lowering | A new side that returns the constant |
| --- | --- | --- | --- | --- |
| `float: ieee\|preservesign` | `0x37b4000000000000` | `0x0002` | `0x0003`, or `0x0000` with `stepped` | 0, 2 and 3: no verdict. 4: `REFUTED` |
| `float: preservesign\|ieee` | `0x37b4000000000000` | `0x0002` | `0x0002` or `0x0000` | 2: `PROVED`. 0: no verdict. 3: `REFUTED` |
| `positivezero\|ieee, float: preservesign` | `0xb790000000000000` | `0x8000` | `0x8001`, `0x8000` or `0x0000` | `0x8000`: `PROVED`. 0 and `0x8001`: no verdict. `0x8002`: `REFUTED` |

[float_model.py](../../tests/float_model.py) calculates each step, without code of the product.

## The environment

[float_env.py](../../integration/float_env.py) reads the environment from the snapshot. It never uses a mode of the host, and it has
no default for a text that it cannot read. Two sources must agree: `denormal_fpenv` of the IR function, and `mode` in
`machineFunctionInfo`. LLVM prints a field of `mode` as `false` exactly if its mode is `preservesign`.

| Condition | Answer |
| --- | --- |
| The two sides have different modes | `target-mismatch`. Equal bodies are not "no change" if an instruction has an open effect |
| No IR function, or an unknown spelling | `fp-environment-unknown` |
| The two sources do not agree | `fp-environment-mismatch` |
| `strictfp`, an attribute that permits fast math, or IEEE mode off (the default of a shader) | `fp-environment` |
| `dynamic` for a format that an operation uses | `fp-environment` |
| Strict replay gets a snapshot with another mode | The evidence is rejected: the profile or the graph differs |

An instruction that depends on the environment outside its operands, or changes it, has no meaning here. It stays in the graph as
an unknown effect, also if nothing uses its result. So a pair in which only one side has it gets no verdict.

| Instruction | Reason |
| --- | --- |
| `G_STRICT_*` | `fp-strict: OPCODE` |
| `G_GET_ROUNDING`, `G_SET_ROUNDING`, and `G_GET_`, `G_SET_`, `G_RESET_` with `FPENV` or `FPMODE` | `fp-environment-access: OPCODE` |
| `G_INTRINSIC_FPTRUNC_ROUND` | `fp-rounding-mode: OPCODE` |

## Rules of a composition

A step `float` has one rule for one conversion without a partner on the other side.

| Rule | Use |
| --- | --- |
| `extend`, `truncate` | An extension and the later truncation to the same format give the operand (`Trip.half`, `Trip.bfloat`. Through `f64`: `Trip.halfDouble`, `Trip.bfloatDouble`, `Trip.singleDouble`). In another mode the operand must stay (`FPSim.extendIn`, `FPSim.truncateIn`) |
| `twin` | A second old conversion of one operand repeats the choice of the first |
| `constant` | An old conversion of a constant has a given permitted result. Later integer operations can read it as a constant |
| `old`, `new` | No later instruction needs the result |

With `float: preservesign`, `fptrunc(fpext x)` to `x` is correct for `f16`, and it has no verdict for `bf16`. The `f32` value of
each `f16` number is normal (`Keeps.half`). `bf16` and `f32` have the same subnormal range (`not_keeps_bfloat`), so the answer
depends on `flush-widened`.

A conversion with a partner is a step `site`. Lean checks each rule. A composition with a step `float` uses no certificate of
a region, and strict replay renders and checks the whole theorem again.

## The historical pair (29A08, F01)

`prelegalizer-combiner-fptrunc_fpext`, function `fptrunc_fpext_v2s16_to_v2s32_to_v2s16`, has lanes of the type `s16`.

| Format of the lanes | `x` for `fptrunc(fpext x)` | The opposite direction |
| --- | --- | --- |
| `s16` (the real input) | No verdict: the type names no format | No verdict |
| `f16` | Permitted. For a NaN, LangRef permits an unchanged result two times | Not permitted at `0x7c01` and `0x7e01`: the preferred NaN is a new result |
| `bf16` | Permitted | `0x7c01` and `0x7e01` are finite numbers, so both directions agree there |

One other NaN encoding is no refutation. The old set of results decides. This page freezes the case. Stage D closes F01 with
a replay of the vector function (29D04).

## Two roundings (29C03)

A conversion of a finite value is one rounding. `f64` to `f16` through `f32` has two, so it is another function: at
`0x3ff0020008000000` (1 + 2^-11 + 2^-25) the results are `0x3c01` and `0x3c00`. The same applies to `bf16` at `0x3ff0100000800000` and `0x3ff0100008000000`. No rule joins the
two paths, and `gmir diff` refutes both directions.

## Limits

These forms give no verdict, with a reason:

- An operation of `FPProgram` without a production rule, and each other floating-point operation (`unmodeled-opcode`).
- An explicit undef operand (`fp-undef-operand`) or an unsupported vector shape. See [fixed lanes and memory](../phase29/vectors-memory.md).
- A fast-math flag without a stated meaning on its operation (`fp-flags`). [fastmath.md](../phase29/fastmath.md) has the meaning of
  each flag and the other forms.
- An operation with an approximate result (`fp-approximate`, section E of the assignment, [fastmath.md](../phase29/fastmath.md)).
- For a conversion or `G_FCANONICALIZE`, an environment of the table above. Sign operations and constants have no environment.
- For `G_FCANONICALIZE` and a minimum or maximum operation of `bf16`, each denormal mode of `bf16` or `f32` that is not `ieee`
  (`fp-environment-open`).
- For arithmetic or a comparison on bf16, a non-default mode that needs an additional f32 step. Other formats
  use the static modes of the instruction, with a separate rounding for each part of `G_FMAD`.
- For `nsz`, a non-default denormal mode (`fp-flags`).
- The new side adds a conversion that no old conversion covers, also if the operand is a constant number. `gmir diff` finds
  a counterexample if there is one.
- A conditional block that becomes empty. This is a limit of the alignment for all operations.

## Standalone statements

`gmir verify FILE` does not use this family. It has one NaN result for each `G_FPEXT` and `G_FPTRUNC`, so it limits its answers:

- It does not refute a pair whose old value comes from a conversion of a NaN (`UNKNOWN`).
- It proves a direction only if the new side has no NaN result that the old side cannot have (`mir.more_results`). Each output
  with a conversion on the new side must be the same term on both sides. One old conversion must not become two new ones. A
  conversion of a number has one result, so it has no such condition. If the condition is false, the answer is `UNKNOWN` or a
  counterexample. The key `moreResults` in `layout` names the directions without a proof. It is a part of the claim key, and
  strict replay calculates it from the text again and refuses a proof of such a direction.
- A premise (`given N`) must not read a conversion that can have more than one NaN result, also not through other operations.
  Otherwise the premise can be false for the one result here and true in an execution, and the proof would say nothing about that
  execution. Both directions and strict replay refuse such a text (`traps.expand`, `UNSUPPORTED`). A conversion of a number is
  permitted.
- It has no verdict for a conversion with a 16-bit type without a format.

| Pair | Forward | Reverse |
| --- | --- | --- |
| `ret i64 0x7ffc000000000000` to `G_FPEXT i32 0x7fa00000` | `UNKNOWN`: also `0x7ff8000000000000` is permitted | `PROVED` |
| Two reads of one conversion to two equal conversions | `UNKNOWN`: they can have two results | `PROVED` |

`gmir diff` has the full set of results.
