# Floating-point formats and NaN results

This document gives the formats, the constants, the bit operations and the NaN
results in the GMIR program model (Phase 2.9, A1 and A2, 29A01 to 29A08).

| Part | File |
| --- | --- |
| Formats, permitted NaN results, operations | [FPSemantics.lean](../../GMIR/FPSemantics.lean) |
| A conversion as a choice site | [FPSite.lean](../../GMIR/FPSite.lean) |
| Programs, proof rules, refutation rule | [FPProgram.lean](../../GMIR/FPProgram.lean) |
| Exact conversions, extend then truncate | FPExact, FPTrip, FPSubnormal and [FPRoundTrip.lean](../../GMIR/FPRoundTrip.lean) |
| Import and executor | [region_float.py](../../integration/region_float.py) |

**Status.** This is the model, the import, the executor and the proof rules. The
production pipeline gives no function verdict for a function with these
operations. The connection needs the choice semantics in the production path
(WAITS FOR 2.6 C2).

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
- A `G_FCONSTANT` has the format of its keyword. A register type with a different
  format is `fp-format-mismatch`.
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
| `G_FCANONICALIZE` | free | 1 | same, or 0 if the target has one canonical NaN |
| `G_FPEXT`, `G_FPTRUNC` | free | see the next list | see the next list |

A conversion of a NaN has these permitted results. The payload moves at its high
end.

1. Preferred: the quiet bit is 1 and the payload is 0.
2. Quieting: the quiet bit is 1 and the payload is the moved payload.
3. Unchanged: the quiet bit and the moved payload. It is not permitted if both are
   0, because that pattern is an infinity.
4. Extra: the quiet bit is 1 and the payload is from a set of the target.

The pin does not give the set of item 4 for AMDGPU. It is the parameter `FPEnv`.
A proof and a refutation must hold for each `FPEnv`. `castRun_nan_iff` proves that
the executable site gives exactly this set.

One execution of a conversion makes one choice. All uses of the result read the
same bits. Two conversions of the same operand are independent.

## Environment

A conversion and `G_FCANONICALIZE` need a function whose IR shows the default FP
environment. These are gaps: `strictfp`, a denormal attribute, an attribute that
permits fast math, `"amdgpu-ieee"="false"`, a changed mode in
`machineFunctionInfo`, and a dump without the IR function. An FP flag on an
instruction is also a gap. The bit operations need no environment.

## Expected results

The table was written from LangRef before the first run.
[float_cases.py](../../tests/float_cases.py) has the MIR.
[RegionFloat.lean](../../tests/RegionFloat.lean) has a theorem with the name of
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

- Extend and truncate to the value: permitted. `0x7c01` and `0x7e01` are each a
  permitted result of the source for the same operand, as "Unchanged". The source
  also permits other results, so one execution with a different NaN is not a
  refutation.
- The value to extend and truncate: not permitted. The target can return the
  preferred NaN `0x7e00`.

29D04 replays the pair as a vector function. This document is not a verdict for
the historical pair.

## Limits

- `f64` to `bf16`, and other denormal modes: WAITS FOR 2.9 A3.
- Extend and truncate for all `f32` patterns through `f64`: WAITS FOR 2.9 C1.
- FP flags: WAITS FOR 2.9 C2.
- Vectors: WAITS FOR 2.9 D1.

## Commands

```sh
lake build
lake env lean tests/RegionFloat.lean
python3 -S -m unittest discover -s tests -p test_region_float.py
```
