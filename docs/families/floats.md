# Floating-point formats, NaN results, denormal modes, comparison and basic arithmetic

Declaration: [floats.py](../../integration/families/floats.py). Manual: [Instruction families](../families.md).
Scope: Phase 2.9, items 29A01 to 29A12, 29B01 to 29B09 and 29C01 to 29C03. The expected results are in [ledger.json](../phase29/ledger.json).
The sources and the limits of the other items are in [Formats](../phase29/formats.md), [Environment](../phase29/environment.md),
[Arithmetic](../phase29/arithmetic.md), [Fused operations](../phase29/fused.md) and [Fast-math flags](../phase29/fast-math.md).
The conversions from and to an integer are in the family [conversions](conversions.md). This family reads their formats.
Scope: Phase 2.9, items 29A01 to 29A12, 29B01 to 29B09 and 29C01 to 29C03. The expected results are in
[ledger.json](../phase29/ledger.json). The conversions from and to an integer are in the family [conversions](conversions.md).
This family reads their formats.

| Opcodes | Meaning | Lean |
| --- | --- | --- |
| `G_FCONSTANT` | The bit pattern of the constant | An integer constant |
| `G_FNEG`, `G_FABS` | A change of the sign bit | `neg_xor`, `abs_and`, `sign_masks` |
| `G_FPEXT`, `G_FPTRUNC` | One rounding, or one of a set of NaN results | `castRun`, `castRun_nan_iff`, `castValue_round` |
| `G_FCANONICALIZE` | The operand, or a quiet NaN | `canonRun`, `canon_quiet` |
| `G_FCMP` | A function of the bits: the comparison with one of the 16 predicates | `FPBits.orderBit` |
| `G_IS_FPCLASS` | A function of the bits: the value is in a class of the mask | `FPBits.classBit` |
| `G_FCOPYSIGN` | A function of the bits: the first operand with the sign of the second one | `copy_same` |
| `G_FADD`, `G_FSUB`, `G_FMUL`, `G_FDIV`, `G_FSQRT` | One rounding, or one of a set of NaN results | `arithRun`, `rootRun`, `arithRun_nan_iff` |

[arithmetic.md](../phase29/arithmetic.md) has the meaning, the rules, the evidence and the limits of the last four rows. This page
is about the other opcodes.

`G_BITCAST`, `COPY`, `G_TRUNC`, `G_ZEXT` and `G_SELECT` also accept registers with a floating-point type. They move bits.

`G_FCMP`, `G_IS_FPCLASS` and `G_FCOPYSIGN` are `derived`: the reader gives them no meaning, and only the hook `project` writes
them, after `region_float.py` read the formats and the environment. `project` also writes the sign operations, the constants and
`G_BITCAST` as integer operations, and it gives a conversion its key. The strategy `float` uses `float_proof.py`.

`G_FPEXT`, `G_FPTRUNC` and `G_FCANONICALIZE` have the sites `cast` and `canon`, and `castIn` and `canonIn` in another denormal mode.
The sites `call`, `call2` and `call3` execute each operation of `FPProgram` with one, two or three operands. The basic arithmetic
has the sites `arith` and `root`. `FPProgram` also has fused operations and minimum and maximum operations. The production path gives no verdict for these.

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
| Output | A subnormal result may be zero, and this is not mandatory. The mode of the result format applies | `Flush.output`, one choice for each execution |

`preservesign` keeps the sign of the zero, and `positivezero` gives +0. A NaN is not a subnormal value. `castIn_value_iff` and
`castIn_via_iff` prove that the executable results are exactly the permitted ones. With `ieee` modes, `castIn_ieee` and `canonIn_ieee` give the
operations of the default environment.

The modes are a part of a conversion and of `G_FCANONICALIZE`: `G_FPTRUNC:f32:f16:preservesign:preservesign:ieee:ieee` has the input mode, the input mode and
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
- `G_FCANONICALIZE` of `bf16`, if `bf16` and `f32` have different modes: the reason is `fp-environment-open`.

### `f64` to `bf16`

LangRef.md gives one rounding, the input mode of `f64` and the output mode of `bf16`. The lowering of the pin
(`lowerFPTRUNC_F64_TO_BF16`, for each subtarget) has these steps:

1. `G_FPTRUNC` to `f32`. The output mode of `f32` applies.
2. `G_FPEXT` back to `f64`, and a comparison with the operand. The input mode of `f32` applies.
3. If the two values differ, the last bit of the `f32` result becomes odd. Then integer operations round it to `bf16`.

If no mode changes the `f32` value, this is one rounding. If a mode changes it, the comparison reads a zero, so step 3 also
changes an exact result. `viaSingle` in [FPMode.lean](../../GMIR/FPMode.lean) is the result of these steps. It is the reading
`flush-widened` of this conversion, so a proof and a refutation hold for it and for LangRef.md. The operand
`0x37b4000000000000` is the middle between the `bf16` values 2 and 3 (`viaSingle_tie`):

| Environment | LangRef.md | Lowering | A new side that returns the constant |
| --- | --- | --- | --- |
| `float: ieee\|preservesign` | `0x0002` | `0x0003` | 2 and 3: no verdict. 4: `REFUTED` |
| `float: preservesign\|ieee` | `0x0002` | `0x0002` or `0x0000` | 2: `PROVED`. 0: no verdict. 3: `REFUTED` |

`Compiler.test_the_lowering` compares the floating-point instructions of each conversion with the output of the legalizer.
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

- A fast-math flag on a conversion or on an arithmetic operation, a rewrite flag or `nsz` (`fp-flags`), an undef operand (`fp-undef-operand`), a vector (`unmodeled-type`).
- An operation of `FPProgram` without a production rule, and each other floating-point operation (`unmodeled-opcode`).
- For a conversion or `G_FCANONICALIZE`, an environment of the table above. Sign operations and constants have no environment.
- For a comparison and for arithmetic, each environment that is not the default one (`fp-environment`), also a denormal mode that
  a conversion accepts. The default one has `ieee|ieee` denormal modes, no `strictfp`, and the IEEE bit.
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
