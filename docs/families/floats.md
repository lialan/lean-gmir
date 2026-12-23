# Floating-point formats, NaN results, comparison and basic arithmetic

Declaration: [floats.py](../../integration/families/floats.py). Manual: [Instruction families](../families.md).
Scope: Phase 2.9, items 29A01 to 29A08, 29B01 to 29B09 and 29C01 to 29C03. The expected results are in [ledger.json](../phase29/ledger.json).
The sources and the limits of the other items are in [Formats](../phase29/formats.md), [Environment](../phase29/environment.md),
[Arithmetic](../phase29/arithmetic.md), [Fused operations](../phase29/fused.md) and [Fast-math flags](../phase29/fast-math.md).
The conversions from and to an integer are in the family [conversions](conversions.md). This family reads their formats.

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

`G_FPEXT`, `G_FPTRUNC` and `G_FCANONICALIZE` have the sites `cast` and `canon`. The sites `call`, `call2` and `call3` execute each
operation of `FPProgram` with one, two or three operands. The basic arithmetic has the sites `arith` and `root`. `FPProgram` also
has fused operations, minimum and maximum operations and other denormal modes. The production path gives no verdict for these.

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

## Rules of a composition

A step `float` has one rule for one conversion without a partner on the other side.

| Rule | Use |
| --- | --- |
| `extend`, `truncate` | An extension and the later truncation to the same format give the operand (`Trip.half`, `Trip.bfloat`. Through `f64`: `Trip.halfDouble`, `Trip.bfloatDouble`, `Trip.singleDouble`) |
| `twin` | A second old conversion of one operand repeats the choice of the first |
| `constant` | An old conversion of a constant has a given permitted result |
| `old`, `new` | No later instruction needs the result |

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
- For a conversion, `G_FCANONICALIZE`, `G_FCMP` or an arithmetic operation, an environment that is not the default one
  (`fp-environment`). The default one has `ieee|ieee` denormal modes, no `strictfp`, and the IEEE bit. Sign operations and constants have no environment.
- An operation of `FPProgram` without a production rule, and each other floating-point operation (`unmodeled-opcode`).
- The new side adds a conversion that no old conversion covers, also if the operand is a constant number. `gmir diff` finds
  a counterexample if there is one.
- A conditional block that becomes empty. This is a limit of the alignment for all operations.

`WAITS FOR 29-A` (batch A): function verdicts in other denormal modes (29A10, 29A11), and the defects `statement-half`, `statement-s16` and
`mode-only` of the ledger. The first two are in `gmir verify FILE`, which this family does not use.
