# Floating-point formats and NaN results

This document gives the formats, the constants, the bit operations and the NaN
results in the GMIR program model (Phase 2.9, A1 and A2, 29A01 to 29A08).
[Rounding, denormal modes and the environment](environment.md) has A3.

| Part | File |
| --- | --- |
| Formats, permitted NaN results, operations | [FPSemantics.lean](../../GMIR/FPSemantics.lean) |
| A conversion as a choice site | [FPSite.lean](../../GMIR/FPSite.lean) |
| Programs, proof rules, refutation rule | [FPProgram.lean](../../GMIR/FPProgram.lean) |
| Exact conversions, extend then truncate | FPExact, FPTrip, FPSubnormal and [FPRoundTrip.lean](../../GMIR/FPRoundTrip.lean) |
| Import and executor | [region_float.py](../../integration/region_float.py) |

**Status.**

| Function | `gmir diff` and strict replay |
| --- | --- |
| It has only `G_FCONSTANT`, `G_BITCAST`, `G_FNEG`, `G_FABS`, the comparisons of [arithmetic.md](arithmetic.md) and integer operations | `PROVED` or `REFUTED`, by the function theorem |
| It has `G_FPEXT`, `G_FPTRUNC` or `G_FCANONICALIZE` | function verdict in the default environment, by the rules of [Floating point](../families/floats.md) |
| It has arithmetic | [Arithmetic](arithmetic.md) and [fused operations](fused.md) use the function checker |
| It has a conversion between an integer and floating point | [Conversions](conversions.md) |
| It has flags | [Fast math](fastmath.md) checks each permission and its scope |
| It has a form of the section Limits or `s16` as an FP type | no function verdict |

`region_replay.project` calls `region_float.projected`. Generation and strict
replay both start there, so each bit operation has one meaning in the pipeline.
The operations become integer instructions. `fpProgram_det` and
`fpProgram_det_refuted` prove that the claim about the integer program is the
claim of `FPProgram`, for each target.

A graph stores the width of a type and not its spelling. A change of only the
spelling, for example `G_FCONSTANT half 1.0` to the `bf16` constant with the same
bits, thus has the status `NO_GMIR_CHANGE`.

## Formats

| Format | Bits | Fraction bits | MIR type that identifies it |
| --- | --- | --- | --- |
| `f16` | 16 | 10 | `f16` |
| `bf16` | 16 | 7 | `bf16` |
| `f32` | 32 | 23 | `f32`, `s32`, `i32` |
| `f64` | 64 | 52 | `f64`, `s64`, `i64` |

- `s16` and `i16` do not identify a format. An FP operation on them has no
  meaning here, and the import stops with `fp-format-unknown`. The pattern
  `0x3c00` is 1 in `f16` and 2⁻⁷ in `bf16`.
- A `G_FCONSTANT` has the format of its register type. The keyword is no evidence
  for a format, so `s16` and `i16` are `fp-format-unknown`. A keyword with a
  different format is `fp-format-mismatch`.
- A constant is read as text, with integers and exact fractions. No value goes
  through a host float, so the sign of a zero and each NaN bit stay. A constant
  that overflows, or that underflows to zero, is a gap.
- `castValue` uses the primitives `FloatingFold.resize` and `BFloat.round`.
  `classBit_half`, `classBit_single` and `classBit_double` connect the class test
  of the primitives with the named format. `classBit_not_bfloat` shows that the
  primitive for the width 16 is not correct for `bf16`.

## NaN results

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The source is
`LangRef.md`: "Behavior of Floating-Point NaN values" (line 4353), `fptrunc`
(line 13260) and `fpext` (line 13306).

| Operation | Sign | Quiet bit | Payload |
| --- | --- | --- | --- |
| `COPY`, `G_BITCAST` | same | same | same |
| `G_FNEG` | inverted | same | same |
| `G_FABS` | 0 | same | same |
| `G_FCANONICALIZE`, the target keeps payloads | free | 1 | same |
| `G_FCANONICALIZE`, the target has one canonical NaN | one constant | 1 | one constant |
| `G_FPEXT`, `G_FPTRUNC` | free | see the next list | see the next list |

A conversion of a NaN has these permitted results. The payload moves at its high
end.

1. Preferred: the quiet bit is 1 and the payload is 0.
2. Quieting: the quiet bit is 1 and the payload is the moved payload.
3. Unchanged: the quiet bit and the moved payload. It is not permitted if both are
   0, because that pattern is an infinity.
4. Extra: the quiet bit is 1 and the payload is from a set of the target.

`LangRef.md` line 20217 requires that a target with one canonical NaN uses it.
`FPEnv.canonical` is that NaN for each format. It is a constant, so two executions
of `G_FCANONICALIZE` give the same bits (`canon_single`, `canon_twice_single`).
Without it, the sign of each execution is free (`canon_twice_free`).

The pin does not give the set of item 4 for AMDGPU. It is `FPEnv.extra`.
A proof and a refutation must hold for each `FPEnv`. `castRun_nan_iff` proves that
the executable site gives exactly this set.

One execution of a conversion makes one choice. All uses of the result read the
same bits. Two conversions of the same operand are independent.

## Environment

A conversion and `G_FCANONICALIZE` need a function whose snapshot shows its FP
environment. [The environment](environment.md) gives the modes and the gaps. An FP
flag on an instruction is also a gap. The bit operations need no environment.

## Expected results

The table was written from LangRef before the first run.
[float_site_cases.py](../../tests/float_site_cases.py) has the MIR.
[RegionFloatSites.lean](../../tests/RegionFloatSites.lean) has a theorem with the name of
each case, about the imported program, for each `FPEnv`.

| ID | Case | Old to new | Result |
| --- | --- | --- | --- |
| 29A03 | `bitcasts` | two bitcasts to the value | proved |
| 29A03 | `zero_sign` | +0 to −0 | refuted |
| 29A05, 29A08 | `trip_f16`, `trip_bf16` | extend and truncate to the value | proved |
| 29A05, 29A08 | `reverse_f16`, `reverse_f16_quiet`, `reverse_bf16` | the value to extend and truncate | refuted at `0x7c01`, `0x7e01`, `0x7f81` |
| 29A06 | `split_choice` | two reads of one conversion to two conversions | refuted at `0x7c01` |
| 29A06 | `merge_choice` | two conversions to two reads of one | proved |
| 29A07 | `double_neg` | two negations to the value | proved |
| 29A07 | `drop_canonicalize`, `add_canonicalize` | remove or add `G_FCANONICALIZE` | refuted at `0x7c01` |
| 29A07 | `drop_abs` | remove `G_FABS` | refuted at `0xfc01` |

The production test also has the pairs of `BITS` and `GAPS` in the same file: the
lowering of `G_FNEG` and `G_FABS` to masks for `f32` and `f64`, a select, constants
in two formats, and pairs that must stay without a verdict.

A refutation excludes every source choice. The proofs of `trip_f16` and
`trip_bf16` hold for all 65536 patterns.

## The historical pair (29A08), frozen for 29D04

| Item | Value |
| --- | --- |
| Corpus test | `prelegalizer-combiner-fptrunc_fpext` |
| Function | `fptrunc_fpext_v2s16_to_v2s32_to_v2s16` |
| LLVM test | `llvm/test/CodeGen/AMDGPU/GlobalISel/prelegalizer-combiner-fptrunc_fpext.mir` |
| Command | `llc -mtriple=amdgpu9.00-amd-amdhsa -run-pass=amdgpu-prelegalizer-combiner -o -` |
| SHA-256 of `before.mir` | `b257af8b19973edab45619f79caa746c4bc927cd6b3cb1dca7be59d7f7a8f77b` |
| SHA-256 of `after.mir` | `2668bb77d99e6338b9e6ebb739d4fcf4e94150df785f84950e1faf9094347565` |
| Rule | `fptrunc_fpext_fold` in `Combine.td` |

Observation: the type in the MIR is `<2 x s16>`. It gives no format. The result
is `fp-format-unknown`, and there is no verdict.

Expected results if there is evidence for a format, for each lane:

| Evidence | Extend and truncate to the value | The value to extend and truncate |
| --- | --- | --- |
| `f16` | permitted | not permitted: `0x7c01` and `0x7e01` can give the preferred NaN `0x7e00` |
| `bf16` | permitted | not permitted: `0x7f81` can give the preferred NaN `0x7fc0` |

In `f16`, `0x7c01` and `0x7e01` are NaNs, and each one is a permitted result for
itself, as "Unchanged". The source also permits other results, so one execution
with a different NaN is not a refutation. In `bf16`, the same two patterns are
finite, and each conversion of them has one result.

29D04 replays the pair as a vector function. This document is not a verdict for
the historical pair.

## Limits

- FP flags: [fastmath.md](fastmath.md).
- Vectors: [vectors-memory.md](vectors-memory.md).

## Commands

```sh
lake build
lake env lean tests/RegionFloatSites.lean
python3 -S -m unittest discover -s tests -p test_float_sites.py
```
