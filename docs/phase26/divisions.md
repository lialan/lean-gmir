# Division and remainder (I04)

This document defines `G_UDIV`, `G_SDIV`, `G_UREM` and `G_SREM` in the function
theorem. `Expr.traps` in [Program.lean](../../GMIR/Program.lean) is the only
definition of the undefined behavior, and `Expr.eval` in
[Region.lean](../../GMIR/Region.lean) is the only definition of the value.
[RegionDivisions.lean](../../tests/RegionDivisions.lean) proves what they mean in
integers, for each width.

## Classification

`x` is the dividend and `y` is the divisor. Immediate UB ends the program. It does
not matter if an instruction uses the result. "Overflow" is the signed minimum by
minus one.

| Operands | `G_UDIV` | `G_UREM` | `G_SDIV` | `G_SREM` |
| --- | --- | --- | --- | --- |
| `y` is zero | Immediate UB | Immediate UB | Immediate UB | Immediate UB |
| `y` is poison | Immediate UB | Immediate UB | Immediate UB | Immediate UB |
| Overflow | Defined, no special case | Defined, no special case | Immediate UB | Immediate UB |
| `x` is poison, `y` is minus one | Poison | Poison | Immediate UB | Immediate UB |
| `x` is poison, `y` is another value that is not zero | Poison | Poison | Poison | Poison |
| All other operands | Rounded down | `x - x / y * y` | Rounded toward zero | Zero, or the sign of `x` |

The theorems are `udiv_traps_iff`, `sdiv_traps_iff` and `rem_traps` in
[Traps.lean](../../GMIR/Traps.lean), and `unsigned_values`, `signed_values`,
`toward_zero` and `poison_operands`.

Division and remainder of one sign have the same exceptional operands. This is a
result of the audit and not an assumption: LangRef says it separately for `srem`,
although the remainder itself does not overflow.

`exact` is legal on `G_UDIV` and `G_SDIV` only. If the division does not trap and
the remainder is not zero, the result is poison. The flag removes no undefined
behavior (`exact_hides_no_trap`). [Arithmetic flags](flags.md) has its condition.

## Local statements

A local rule compares values. `Expr.eval` gives an arbitrary value to `x / 0`, so a
rule about a division that can trap must not use this value. The first line
`undefined division` selects another meaning for the statement:

- All divisions of a side run.
- The outputs count only on inputs where no source division traps.
- On these inputs, no target division traps.

[traps.py](../../integration/traps.py) writes this meaning into the statement.
`guardRule` in Traps.lean is the form, and `guardRule_valid` proves that the form
and the meaning are equivalent. The Lean decoder (`coversTraps`) rejects each other
statement that uses a division which can trap, with the reason `unsupported divisor`.

A new proof strategy, `division`, uses the equations of
[DivisionFolds.lean](../../GMIR/DivisionFolds.lean): the remainder from the quotient,
a division in a wider type, powers of two, minus one and equal operands.

## Composition

`InstsSim.traps` composes a changed region whose new side can trap. Lean computes
the list of trap conditions of each side from the instructions. Each condition of
the new side needs a reason:

- The local statement proves it from conditions of the old side.
- Or the old side has the same condition on related operands.

The divisor can come from a changed region before it. The relation between the two
programs then says that a defined old value is equal to the new value. An old
division that runs has a defined divisor, so its condition holds on the new side
also.

`InstsSim.safeOnly` accepts an instruction that only the new side has if its divisor
is a known constant that is never exceptional.

The search for the reasons is in [region_traps.py](../../integration/region_traps.py)
and is not trusted. The step of `composition.json` stores positions in the two lists
(`traps`). Replay computes the lists again in Lean, so a wrong position gives no
theorem.

With branches, the coverage step demands that the old divisions of a region run
under the same control as the new ones (`trap_gaps`). A target that runs a division
on one more path has the gap `may-trap`.

## Search for a counterexample

`boundary_rows` in [the executor](../../region-core/python/region_core/exec/__init__.py)
also tries each signed limit with minus one, and the signed maximum. Before this
change, a narrow signed overflow (`*_widen_*_back`) and a divisor that `nsw` makes
poison had the result `UNKNOWN`. The samples are not trusted. Lean checks each
counterexample.

## Results that changed

| Pair | Before | Now |
| --- | --- | --- |
| An unused division by a safe constant is added | `UNSUPPORTED`, `may-trap` | `PROVED` |
| A changed region has a division by a register | `UNKNOWN`, `UNSUPPORTED` or a refutation | `PROVED` or `REFUTED` |
| A division reads a divisor from a changed region | `UNKNOWN` or `UNSUPPORTED` | `PROVED` or `REFUTED` |

## Evidence

The pairs are in [division_cases.py](../../tests/division_cases.py), and
[test_divisions.py](../../tests/test_divisions.py) runs them through `gmir diff` and
strict replay. A reference in Python, which is written from LangRef, checks each
expected verdict and each counterexample.

| Case | Evidence |
| --- | --- |
| B15 | The table above, `classification`, `one_bit`, `test_lean_the_executor_and_langref_agree`, `test_they_agree_at_the_limits_of_each_width` |
| B16 | `*_unused_*`, `*_poison_divisor`, `*_poison_dividend_by_minus_one`, `udiv_safe_divisor_back`, `arm_moved_up`, `arm_unused_register`, `introduce_unused`, `introduce_signed` |
| B17 | `*_unused_*_back`, `*_unused_seven`, `*_unused_exact` |
| B18 | `*_exact_*`, `*_ordinary_trip`, `illegal_exact_*`, `introduce_exact` |
| B19 | `*_changed_divisor`, `*_changed_dividend`, `*_between_regions`, `*_lowered_changed_divisor`, `*_reuses_quotient`, `arm_*`, `InstsSim.traps`, `test_the_theorem_has_the_condition` |
| B20 | `sdiv_4_*`, `srem_4_is_no_mask`, `srem_3_is_no_modulo`, `*_negative_divisor`, `*_lowered_wrong_*`, `shift_is_no_division`, `mask_is_no_remainder` |

The `real_*` pairs are four functions of `combine-urem-pow-2.mir` and
`combine-intdiv.mir` in `llvm/test/CodeGen/AMDGPU/GlobalISel`, before and after the
AMDGPU combiner. The registers and the spelling of the types are new.

**Corpus.** Four recorded AMDGPU combiner pairs have divisions: `combine-intdiv`,
`combine-urem-pow-2` and the two `combiner-divrem` files (66 functions). The five
changed scalar functions with an output are `PROVED`, and strict replay accepts
them: `udiv_shifted_zero`, `urem_s32_var_const1`, `urem_s32_var_const2`,
`urem_s32_var_shl1` and `urem_s64_var_shl1`. Four changed vector functions are
`UNSUPPORTED`. The 28 functions of the `combiner-divrem` files have no observable
output. The other functions did not change.

```sh
python3 -B -S -m unittest discover -s tests -p test_divisions.py -v
lake env lean tests/RegionDivisions.lean
```

| Scope | Widths |
| --- | --- |
| Theorems | Each width |
| Comparison of Lean, executor and reference | 1 to 5 with each value. 7, 8, 16, 32, 64, 96 and 128 at the limits |
| Pairs with a verdict about the function | i1, i7, i8, i16, i32, i64, i96. Not each operation at each width |

## LLVM source

The audit read these files at the model pin
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

| Subject | Source |
| --- | --- |
| Zero, overflow, rounding, sign of the remainder, `exact` | `llvm/docs/LangRef.md`: `udiv`, `sdiv`, `urem`, `srem` |
| A poison divisor is immediate UB, and so is a poison operand that has a value with UB | `llvm/docs/LangRef.md`: Poison Values |
| Same operand types, no flag on the remainder | `llvm/include/llvm/Target/GenericOpcodes.td` |
| No UB rule for the generic opcodes | `llvm/docs/GlobalISel/GenericOpcode.md` |
| Lowering of the remainder, widening | `llvm/lib/CodeGen/GlobalISel/LegalizerHelper.cpp` |
| Constant folding | `llvm/lib/CodeGen/GlobalISel/Utils.cpp`: `ConstantFoldBinOp` |

- The generic opcodes have no UB rule of their own. This model uses the rule of the
  LLVM IR instruction, from which the IR translator makes them.
- `GenericOpcodes.td` gives the four operations `hasSideEffects = false`. This lets
  LLVM delete an unused division. It does not permit LLVM to run a division on a new
  path, and this model refutes such a change.
- `ConstantFoldBinOp` does not fold a zero divisor. It folds the signed overflow to a
  value. That is a refinement, because the source has UB there.

## Limits

- `G_SDIVREM` and `G_UDIVREM` have the same exceptional operands.
  [Integer instructions with two results](multi-result.md) has their cases.
- Vector divisions have no function verdict.
- A division that moves to another block is not proved, also if it is correct. The
  result is not `REFUTED`.
- The composition has no rule for one changed region with instructions in two
  blocks. The planner divides such a region where a value goes from one block to
  the other. For example, a changed divisor in the entry block and a changed
  remainder in an arm are two regions (`arm_urem_from_entry`): the first one proves
  the pair of divisors, and the second one takes this pair as an input. This rule is
  the same for each operation. It needs one mate for each such value, with the same
  type and in the aligned block. Otherwise the status stays `REGIONS_PROVED`.
- A fold without an equation in DivisionFolds.lean can stay `UNKNOWN`. The mark
  `VALID` in the case file shows the pairs that the test does not require.
