# Arithmetic flags and poison (I01)

This document defines the arithmetic flags in the function theorem. The
definitions and proofs are in [Flags.lean](../../GMIR/Flags.lean).

## Model

A flagged instruction is `requireBit condition value`. The result is the value
if the condition holds, and poison if it does not. A second flag adds a second
`requireBit` around the first one. The result is defined only if both conditions
hold (`Means.both`).

`x` and `y` are the operands, and `w` is the width of the result.

| Instruction | The result is defined if | Theorem |
| --- | --- | --- |
| `nuw G_ADD` | The unsigned sum is less than `2^w` | `add_nuw_iff` |
| `nsw G_ADD` | The signed sum is in the signed range of `w` | `add_nsw_iff` |
| `nuw G_SUB` | Unsigned `y` is not more than unsigned `x` | `sub_nuw_iff` |
| `nsw G_SUB` | The signed difference is in the signed range of `w` | `sub_nsw_iff` |
| `nuw G_MUL` | The unsigned product is less than `2^w` | `mul_nuw_iff` |
| `nsw G_MUL` | The signed product is in the signed range of `w` | `mul_nsw_iff` |
| `exact G_UDIV` | Unsigned `y` divides unsigned `x` | `udiv_exact_iff` |
| `exact G_SDIV` | Signed `y` divides signed `x` | `sdiv_exact_iff` |
| `nuw G_TRUNC` | Unsigned `x` is less than `2^w` | `trunc_nuw_iff` |
| `nsw G_TRUNC` | The signed value does not change | `trunc_nsw_iff` |
| `nneg G_ZEXT` | Signed `x` is not negative | `zext_nneg_iff` |
| `disjoint G_OR` | No bit is set in both operands | `or_disjoint_iff` |

`G_ADD`, `G_SUB`, `G_MUL` and `G_TRUNC` also accept `nuw nsw` together. The
theorems hold for each width, which includes width one. The theorems for
`G_TRUNC` have the hypothesis that the result is not wider than the operand.

The flagged shifts keep their earlier model. Stage B2 (I02) audits them.

## Poison is not undefined behavior

- A failed condition gives poison. It does not stop the program.
- An unused poison value has no effect.
- To remove a flag is a refinement for each instruction (`Flags.drop`).
- To add a flag is wrong if the condition fails for a defined source value
  (`Flags.introduce_wrong`).

## Dependency on I04

`Expr.traps` in [Program.lean](../../GMIR/Program.lean) decides immediate
undefined behavior. The sources are a zero or poison divisor and the signed
overflow of a division. B1 does not change these conditions. It adds one rule:
a flagged division traps exactly when the division without the flag traps
(`Flags.traps_flag`). Thus `exact` cannot hide a division by zero.

The theorems about `exact` describe the value only. They say nothing about an
instruction that traps. Stage I04 must audit these items:

- The trap conditions against the pinned LLVM revision.
- A changed division whose divisor is not a literal. The region rule accepts a
  division on the new side only if the divisor is a known safe literal
  (`Expr.safeAt`).
- An added division with no use. The coverage step reports `may-trap` and gives
  no function verdict, also if the divisor is a safe literal.

## Production

`flag_tree` in [region_program.py](../../integration/region_program.py) writes
the conditions. The same tree gives the Lean text and the expected echo.
`mir.FLAGS` lists the legal flags of each operation. A proof, a refutation and
strict replay all use this renderer.

| Input | Result |
| --- | --- |
| A legal flag of the table above | The function theorem contains the condition |
| An illegal flag, for example `nuw G_XOR` | `UNSUPPORTED`, `unmodeled-flag` |
| `samesign G_ICMP` | Local region results only. The function model does not state this flag |

The tool never removes a flag to get a verdict.

Known facts about operands are not assumptions. A mask or an extension
justifies a flag only if it is part of the statement that Lean checks.

## Limits

The search can be incomplete for a correct pair. The result is then `UNKNOWN`.
Examples in `tests/flag_cases.py` have the mark `VALID`:

- An `exact G_SDIV` by a power of two that becomes `G_ASHR`.
- A new `nuw` or `nsw` on `G_ADD` after two masks.
- A new `nuw` on `G_MUL` of width one.

## Evidence

| Case | Evidence |
| --- | --- |
| B01 | `*_drop` and `*_both_to_*` pairs, `Flags.drop` |
| B02, B03 | `*_add` pairs, `RegionFlags.introduce_nsw`, `RegionFlags.introduce_nuw` |
| B04 | `*_nuw_to_nsw` and `*_nsw_to_nuw` pairs, `Means.both`, `nuw_is_not_nsw`, `nsw_is_not_nuw` |
| B05 | `mul_*` pairs, `mul_limits` |
| B06 | `trunc_*`, `zext_*`, `or_*` pairs, `cast_limits`, `division_and_or` |
| B07 | `illegal_*` pairs, `test_the_model_has_each_legal_combination` |
| B08 | `or_masked`, `or_masks_meet`, `*_other_operand`, `add_mask_signed` |

The pairs are in [flag_cases.py](../../tests/flag_cases.py), and
[test_flags.py](../../tests/test_flags.py) runs them.
`test_lean_the_executor_and_langref_agree` compares three statements of each
instruction: the Lean evaluator, the untrusted executor and a reference that
follows LangRef. It uses each operand value, and poison, for result widths 1 to 3.
`test_they_agree_at_the_limits_of_each_width` does the same at the values next
to each unsigned and signed limit.

```sh
python3 -B -S -m unittest discover -s tests -p test_flags.py -v
lake env lean tests/RegionFlags.lean
```

| Scope | Widths |
| --- | --- |
| Definitions and `_iff` theorems | Each width |
| Comparison of Lean, executor and reference | 1, 7, 8, 16, 32, 64, 96, and 33 for casts |
| Pairs with a verdict about the function | i1, i7, i8, i16, i32, i64, i96. Not each operation at each width |

## LLVM source

| Subject | Source |
| --- | --- |
| Meaning of each flag | `llvm/docs/LangRef.md`: `add`, `sub`, `mul`, `udiv`, `sdiv`, `or`, `trunc .. to`, `zext .. to` |
| Flags of generic MIR | `MachineInstr::MIFlag` in `llvm/include/llvm/CodeGen/MachineInstr.h` |
| Transfer from IR to generic MIR | `MachineInstr::copyFlagsFromInstruction` in `llvm/lib/CodeGen/MachineInstr.cpp` |

- The page about generic opcodes does not define the flags. This model gives a
  generic instruction the meaning of the IR instruction that it comes from.
- `copyFlagsFromInstruction` copies each flag without a change of meaning.
- `MachineVerifier.cpp` does not reject a flag on the wrong opcode. The table of
  legal flags follows the IR instruction classes: `OverflowingBinaryOperator`,
  `TruncInst`, `PossiblyExactOperator`, `PossiblyDisjointInst` and
  `PossiblyNonNegInst`.
- No rule here depends on the target.

The text for this document came from a local LLVM checkout that is not at the
model pin `37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The review of the first
draft of B1 compared LangRef, `MachineInstr` and `IRTranslator` at the pin and
found no difference in meaning. To repeat this, use a clone that has the pin:

```sh
git show 37a1706d0eac1774701a0a44d9fb4fa542f56fde:llvm/docs/LangRef.md
git show 37a1706d0eac1774701a0a44d9fb4fa542f56fde:llvm/lib/CodeGen/MachineInstr.cpp
```
