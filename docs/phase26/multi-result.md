# Integer instructions with two results (M01)

This document defines the twelve required instructions with two results in the
function theorem. `Overflow.eval`, `Carry.eval` and `divRem` are the only
definitions of the values.

## Values

| Instructions | First result | Second result |
| --- | --- | --- |
| `G_UADDO`, `G_USUBO`, `G_UMULO` | The value modulo 2^w | 1 if the exact unsigned value does not fit |
| `G_SADDO`, `G_SSUBO`, `G_SMULO` | The value modulo 2^w | 1 if the exact signed value does not fit |
| `G_UADDE`, `G_SADDE` | The sum with the carry input, modulo 2^w | 1 if the exact value does not fit |
| `G_USUBE`, `G_SSUBE` | The difference less the borrow input, modulo 2^w | 1 if the exact value does not fit |
| `G_UDIVREM`, `G_SDIVREM` | The quotient | The remainder |

The carry or borrow input is 0 or 1, also for the signed instructions.

| Operand | Overflow and carry | `G_UDIVREM` | `G_SDIVREM` |
| --- | --- | --- | --- |
| A poison operand that is not a divisor | Both results are poison | Both results are poison | Both results are poison, but immediate UB if the divisor is minus one |
| A zero or poison divisor | Not applicable | Immediate UB | Immediate UB |
| The signed minimum by minus one | Not applicable | Defined | Immediate UB |

A combined division has the same exceptional operands as the separate ones
([Division and remainder](divisions.md)). None of the twelve instructions has a
flag here.

## One evaluation

The Lean program has one instruction for each result. The two stand next to each
other and read the same operands, and the first one does not write an operand of the
second one. The two values are the two parts of one evaluation. A proof can therefore
use the relation between them. `test_both_results_come_from_one_evaluation` checks
this with `rfl` for each instruction and each width.

This form is correct because these instructions are deterministic. An instruction
that chooses a value must not have this form: its two parts could make different
choices.

An operand can be a choice ([Choices](choices.md)). The choice is then one
instruction that stands before the two results, and both of them read its register.
The two results of an instruction count together when a value for each use would make
a program ambiguous (`region_choice.sharing`).

## Proofs

- The strategy `pairs` ([pairs.py](../../integration/pairs.py)) proves local
  statements. It writes both results as facts about one exact value.
- The strategy `division` proves statements with a combined division. The line
  `undefined division` is legal for them.
- A region that adds a division which can trap needs a reason for each condition
  (`InstsSim.traps`). A combined division gives its condition two times, one time for
  each result.
- `Expr.monoOn` in [Mono.lean](../../GMIR/Mono.lean) accepts the overflow and carry
  expressions, so a region with them can be a step of a function theorem.
- The alignment pairs results and not instructions. One result or both can cross the
  boundary of a region. A result without a reader adds no requirement.

## Evidence

[test_multi_result.py](../../tests/test_multi_result.py) runs each pair through
`gmir diff` and strict replay.

| Case | `PROVED` | `REFUTED` |
| --- | --- | --- |
| D01 | `uaddo`, `uaddo_i7`, `uaddo_i128` | `wrong_carry` |
| D02 | `saddo`, `ssubo`, `wide_saddo`, `wide_ssubo` | `signed_for_unsigned`, `signed_for_unsigned_sub`, `wide_saddo_wrong`, `wide_ssubo_wrong` |
| D03 | `usubo` | `wrong_carry`, `wrong_borrow` |
| D04 | `wide_add`, `wide_sub`, `carry_in`, `real_add_chain`, `real_sub_chain` | None |
| D05 | None | `broken_add`, `broken_sub`, `real_add_chain_wrong`, `real_sub_chain_wrong` |
| D06 | `umulo_*`, `smulo_*` at i8, i16 and i32 | `signed_for_unsigned_mul` |
| D07 | `*divrem`, `*divrem_split`, `*divrem_literal` | `*divrem_new_trap`, `*divrem_dead_back`, `*divrem_poison_divisor` |
| D08 | None | `*divrem_wrong`, `*divrem_swapped` |
| D09 | `dead_carry`, `dead_overflow`, `*divrem_dead` | None |
| D10 | `crossing`, `real_add_carry` | None |

The `real_*` pairs, except the two wrong ones, are functions of
`postlegalizer-combiner-carry-into-uadde-usube.mir` in
`llvm/test/CodeGen/AMDGPU/GlobalISel`, before and after the AMDGPU combiner. The
registers and the spelling of the types are new.

The operands that are choices have their cases in
[test_choice_production.py](../../tests/test_choice_production.py): `test_d03` and
`test_d07`.

Three checks compare the definitions. Their widths are not the same.

| Test | Compared | Widths |
| --- | --- | --- |
| `Rendered` | The Lean text of each result with exact integers, and with poison | 1 to 3 with each operand. 8, 32 and 64 at the limits (8 for the divisions) |
| `Semantics` | The Python executor with exact integers | 1 to 4 with each operand |
| `Evaluator` in `test_region_alignment.py` | The Python executor with Lean | 8 and 32 (16 and 32 for the divisions) |

```sh
python3 -B -S -m unittest discover -s tests -p test_multi_result.py -v
```

## LLVM source

The audit read these files at the model pin
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`. `GlobalISel` is
`llvm/lib/CodeGen/GlobalISel`.

| Subject | Source |
| --- | --- |
| Operand and result types, no side effect | `llvm/include/llvm/Target/GenericOpcodes.td` |
| Names of the results | `llvm/docs/GlobalISel/GenericOpcode.md` |
| The overflow intrinsics become `G_*ADDO`, `G_*SUBO` and `G_*MULO` | `GlobalISel/IRTranslator.cpp`: `translateOverflowIntrinsic` |
| Values of the unsigned forms | `GlobalISel/LegalizerHelper.cpp`: `lower`, cases `G_UADDO` to `G_USUBE` |
| Values of the signed forms | `lowerSADDO_SSUBO` in the same file |
| Overflow of a product | `lower`, cases `G_SMULO` and `G_UMULO` |
| Values of `G_SADDE` and `G_SSUBE`, sign of the carry input | `widenScalarAddSubOverflow` and `narrowScalarAddSub` |
| A combined division is the two separate ones | `lowerDIVREM`, and `applyCombineDivRem` in `GlobalISel/CombinerHelper.cpp` |
| AMDGPU types | `llvm/lib/Target/AMDGPU/AMDGPULegalizerInfo.cpp` |

- `GenericOpcode.md` does not define the carry input of the signed forms. LLVM widens
  `G_SADDE` to `G_UADDE` on sign-extended operands, and then compares the result with
  its own sign extension. Thus the carry input adds 0 or 1, and the overflow is about
  the exact signed value.
- The pairs `lower_*`, `umulo_*`, `smulo_*`, `wide_*` and `*divrem_split` have the code
  that these functions make.
- AMDGPU makes `G_UADDO`, `G_USUBO` and the four carry instructions legal at 32 bits.
  It lowers `G_SADDO`, `G_SSUBO`, `G_SMULO` and `G_UMULO`.

## Limits

- Scalar integers only.
- The overflow, carry and borrow types must be `i1`. AMDGPU register bank selection
  can make a 32-bit carry. That form is `unmodeled-type`, because the pin does not
  define bits 1 to 31 of the carry. `AMDGPULegalizerInfo.cpp:909` makes the type
  legal, and `AMDGPURegisterBankInfo.cpp` reads the result only with a `G_TRUNC` to
  `i1` and makes the input with a `G_ZEXT`. But `selectG_UADDO_USUBO_UADDE_USUBE`
  (`AMDGPUInstructionSelector.cpp:565`) copies `SCC` to the 32-bit register, and
  `SIFixSGPRCopies.cpp:1207` makes this copy a select between -1 and 0. So the upper
  bits are not the zero extension that the input form suggests. A model with zero
  bits can prove a wrong rewrite, and a model with free bits can refute a correct one.
- A loop that uses a carry as its exit condition has no total-correctness proof. The
  reason is `missing-rank`.
- The strategy `pairs` accepts at most 6 inputs and 32 operations.
- The definitions hold for each width. The function proofs use 7, 8, 16, 32, 64 and
  128 bits, but not each instruction at each width.
- `G_UNMERGE_VALUES` belongs to M02 ([Bit-level composition](bit-composition.md)).
  [Package D](package-d.md) indexes both issues.
- `G_UMULL` and `G_SMULL` are version-dependent coverage. They are not generic
  opcodes of the model pin (`integration/opcodes.txt`).
