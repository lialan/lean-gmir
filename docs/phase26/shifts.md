# Shifts and their flags (I02)

This document defines `G_SHL`, `G_LSHR` and `G_ASHR` in the function theorem.
`shift` and `Expr.eval` in [Region.lean](../../GMIR/Region.lean) are the only
definition of the value. [RegionShifts.lean](../../tests/RegionShifts.lean) proves
what it means in integers.

## Model

`x` is the value and `w` is its width. `n` is the amount, which is unsigned in its
own type. The type of the amount can be narrower or wider than the type of `x`.

| Case | Result | Theorem |
| --- | --- | --- |
| `x` or `n` is poison | Poison | `shift_poison_value`, `shift_poison_amount` |
| `n >= w` | Poison, with or without a flag | `shift_large`, `flagged_large` |
| `G_SHL`, `n < w` | `x * 2^n` modulo `2^w` | `shl_value` |
| `G_LSHR`, `n < w` | Unsigned `x / 2^n`, rounded down | `lshr_value` |
| `G_ASHR`, `n < w` | Signed `x / 2^n`, rounded down | `ashr_value` |

A flag adds a condition. If the condition fails, the result is poison.

| Instruction | The result is defined if `n < w` and | Theorem |
| --- | --- | --- |
| `nuw G_SHL` | Unsigned `x * 2^n` is less than `2^w` | `shl_nuw_iff` |
| `nsw G_SHL` | Signed `x * 2^n` is in the signed range of `w` | `shl_nsw_iff` |
| `nuw nsw G_SHL` | Both conditions hold | `Means.both` in [Flags.lean](../../GMIR/Flags.lean) |
| `exact G_LSHR` | `2^n` divides unsigned `x` | `lshr_exact_iff` |
| `exact G_ASHR` | `2^n` divides signed `x` | `ashr_exact_iff` |

A shift is never immediate undefined behavior (`shift_is_no_trap`). Thus an unused
shift by a large amount has no effect. The theorems hold for each width of the
value and of the amount.

Other flags on a shift are not legal. They give `UNSUPPORTED`, and the tool never
removes them.

## No shift of a host language

A shift in C, Python or a processor can use only the low bits of the amount, or it
can give zero for a large amount. The function theorem uses neither rule:

- Lean evaluates `shift`, which compares `n` with `w` first.
- The executor in [region_semantics.py](../../integration/region_semantics.py)
  makes the same comparison before it uses a shift of Python. It only proposes
  inputs. Lean checks each refutation.
- The reference in the tests uses multiplication and division, not shifts.

The cases `*_masked_amount`, `*_large_is_zero` and `*_wraps` show the difference.
To replace the GMIR shift with a host shift is a refinement. The reverse direction
is `REFUTED`.

## Search for a counterexample

The semantics names the limit of a shift amount (`Semantics.limit`). The sampler
then also tries the amounts 1, `w-1`, `w` and `w+1` if the amount is not a constant.
Before this change, `nuw` to `nsw` on `G_SHL`, and shifts of 96 bits, had the
result `UNKNOWN`. The samples are not trusted.

The sampler changes at most three inputs in these rows. If a function has more
inputs, `related_inputs` takes those that the changed operations read. If it has
only one input, that input gets the amounts.

## Evidence

The pairs are in [shift_cases.py](../../tests/shift_cases.py), and
[test_shifts.py](../../tests/test_shifts.py) runs them through `gmir diff` and
strict replay.

| Case | Evidence |
| --- | --- |
| B09 | `*_by_0`, `*_by_31`, `*_by_32_*`, `*_by_33_*`, `amounts`, `test_they_agree_at_the_limits_of_each_width` |
| B10 | `ashr_is_*` pairs, `signs` |
| B11 | `*_exact_*`, `round_trip_*`, `justified_*` pairs, `conditions` |
| B12 | `*_drop`, `*_add` and `shl_*_to_*` pairs, `introduce_nuw`, `introduce_nsw`, `introduce_exact` |
| B13 | `real_*` pairs |
| B14 | `*_masked_amount`, `*_large_is_zero`, `*_wraps`, `*_short_amount` pairs, `masked_amount_is_stronger` |

The `real_*` pairs are the bodies of three functions of
`llvm/test/CodeGen/AMDGPU/GlobalISel/combine-simplify-demanded-bits.mir`, before
and after the AMDGPU post-legalizer combiner. The registers have new numbers.

```sh
python3 -B -S -m unittest discover -s tests -p test_shifts.py -v
lake env lean tests/RegionShifts.lean
```

| Scope | Widths of the value |
| --- | --- |
| Theorems | Each width |
| Comparison of Lean, executor and reference | 1 to 4 with each value. 7, 8, 16, 32, 64, 96 and 128 at the limits |
| Pairs with a verdict about the function | i1, i7, i8, i16, i32, i64, i96. Not each flag at each width |

## LLVM source

| Subject | Source |
| --- | --- |
| Value, large amount and flags | `llvm/docs/LangRef.md`: `shl`, `lshr`, `ashr` |
| Operand types | `llvm/include/llvm/Target/GenericOpcodes.td`: `G_SHL`, `G_LSHR`, `G_ASHR` |

- LLVM IR requires one type for the value and the amount. Generic MIR has a
  separate type for the amount (`type1`). This model reads the amount as an
  unsigned number of that type.
- LangRef says that `nsw` gives poison if a lost bit differs from the sign bit of
  the result. `shl_nsw_iff` proves the same condition as a signed range.
- No rule here depends on the target.

### A range test in LLVM that uses the other width

`canCreateUndefOrPoison` in `llvm/lib/CodeGen/GlobalISel/Utils.cpp` asks
`shiftAmountKnownInRange` if a constant amount is in range. That function compares
the amount with the width of the amount type, not with the width of the value. The
two answers differ only if the types differ:

| Shift | LLVM helper | This model |
| --- | --- | --- |
| `i32` value, `i64` amount 40 | In range, so no poison | Poison, because 40 >= 32 |
| `i64` value, `i32` amount 40 | Not in range, so possibly poison | Defined, because 40 < 64 |

This model uses the width of the value, for these reasons:

- LangRef defines the result as poison if the amount is equal to or larger than the
  number of bits in the value. The IR has one type for both operands, so the helper
  agrees with LangRef there.
- The helper is an analysis and not a definition. Its second answer is only less
  precise. Its first answer calls a poison result defined.

Thus a rewrite that is correct only with the first answer is not a refinement in
this model.

The author read these files in a local LLVM checkout. That checkout is not known
to be at the model pin `37a1706d0eac1774701a0a44d9fb4fa542f56fde`, and the text was
not compared with the pin. To compare it, use a clone that has the pin:

```sh
git show 37a1706d0eac1774701a0a44d9fb4fa542f56fde:llvm/docs/LangRef.md
git show 37a1706d0eac1774701a0a44d9fb4fa542f56fde:llvm/include/llvm/Target/GenericOpcodes.td
```

## Limits

- `G_USHLSAT`, `G_SSHLSAT`, funnel shifts and rotates are not part of I02.
- Vector shifts have no function verdict.
