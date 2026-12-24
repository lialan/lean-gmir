# Contextual facts (A01)

A changed region can be wrong for free inputs and right in its place. This document
defines how the function theorem uses the place. [Facts.lean](../../GMIR/Facts.lean)
has the definitions and the proofs. [RegionFacts.lean](../../tests/RegionFacts.lean)
has a complete program that needs a fact, and the limits of a fact.

## What a fact is

A fact is an equation about the old program at one program point: register `dst` holds
the value of the expression `e`. It has the type of an instruction, so `Expr.eval` is
the only owner of its meaning. There are two sources.

| Source | Fact | Reason |
| --- | --- | --- |
| An instruction that cannot trap and does not read its own result | The equation of the instruction | The old program executed it (`made_on`) |
| An edge of a conditional branch | The condition is a defined 1 or a defined 0 | A branch on poison is undefined behavior (`Jump.Carries.next`) |

Known bits, sign bits, ranges, nonzero values, equalities and shift bounds have no fact
type of their own. They follow from the equations inside the local statement, where the
kernel checks them. For example, `y = zext x` in the statement gives the 24 zero bits.
Thus there is no abstract domain to trust, and an interval cannot forget a wrap.

- **Definedness.** An equation also holds for poison. `y = y & 255` does not say that
  `y` is defined (`bits_do_not_define`). Only a condition of an edge says that a value is
  defined (`edge_defines`, `ult_edge`).
- **Side.** All facts are about the old side. `FactFlow` does not mention the new
  program, so a transformation cannot justify itself. An old poison value lets the new
  value be anything, so an old fact says nothing about the new register. The proof uses
  `src(old) ⊑ dst(old) ⊑ dst(new)`: the local statement with its premises, then
  monotonicity of the new region.
- **Scope.** A fact ends when an instruction or a PHI writes a register that it
  mentions (`Origin.ok`, `fact_dies`, `phi_ends_edge`). The entry block has no fact,
  because the inputs are free.
- **Joins and loops.** A block can have a fact only if each edge into it carries the
  fact. This includes a backedge.

## Theorems

| Theorem | Statement |
| --- | --- |
| `FactsOn.append`, `FactsOn.subset`, `FactsOn.derive` | Combination, weakening and derivation |
| `FactFlow.mk` | Each fact after some instructions, an edge and its PHIs has a reason: it held before, an instruction made it, or the edge gives it |
| `InstsSimUnder.context` | A region whose local statement has facts as premises is a step of the block |
| `Program.refines_of_factBlocks` | The function theorem. Its conclusion is `Program.Refines`, without a premise |

## Local statements with premises

The definitions that a region uses go into its local statement as instructions. The
statement then reads the registers below them. A branch condition becomes a premise. The
line `given N` says that the first `N` values of the source `ret` are premises. The other
outputs count only where each premise is a defined 1. The target has `i1 true` in the
place of a premise. This is `extend_ult_128` in
[fact_cases.py](../../tests/fact_cases.py):

```text
given 1
inputs %x0:_(i32)

%a0:_(i8) = G_TRUNC %x0
%a1:_(i1) = G_ICMP intpred(ult), %a0, i8 -128
%a2:_(i32) = G_ZEXT %a0
ret %a1, %a2
=>
%b0:_(i8) = G_TRUNC %x0
%b1:_(i32) = G_SEXT %b0
ret i1 true, %b1
```

`given N` comes after the lines `undefined division` and `partial results` if the statement has them. The
statement has the form `guardRule` ([Traps.lean](../../GMIR/Traps.lean)). A certificate
of a statement with premises is a conditional result. It becomes a part of a function
theorem only through `InstsSimUnder.context`, which asks for the fact of each premise.

`--equiv` also checks the other direction of a local statement. Its premises are the same:
the context gives them, and not one of the sides. The conditions of divisions change with
the direction, so the outputs count where no division of the old target traps, and then no
division of the old source traps. [traps.py](../../integration/traps.py) encodes the text
again for this direction. If a premise reads a division that can trap, the result of the
direction is `UNSUPPORTED`. A premise that reads a conversion with a set of NaN results is `UNSUPPORTED` in both
directions, because it can have another value in another execution ([floats.md](../families/floats.md)).

## Pipeline

1. The pipeline first tries the function theorem without facts. A function that this
   proves or refutes does not change.
2. [region_facts.py](../../integration/region_facts.py) finds the available facts of the
   old side and writes the contextual statements. It is a search and it is not trusted.
3. The ordinary prover gets these statements. Two strategies are for them:
   `enumerate` evaluates each value of operands with 10 bits or less in total, and `premises`
   uses the equations of [FactFolds.lean](../../GMIR/FactFolds.lean).
4. [region_context.py](../../integration/region_context.py) renders the facts of the
   document. It takes each equation from the bound old program, never from the document.
   Lean checks each reason, and that each statement is the statement of its certificate.

The report row of a region keeps the result for free inputs, for example
`REGION_REFUTED`. The field `context` is then `PROVED`. The evidence
`composition.json` gets `facts`, one list for each block, and `contexts`, the
certificates of the contextual statements. Strict replay checks their digests, replays
them and checks the function theorem again.

The proof plan of such a theorem rests on the contextual statements that its steps and
edges use (`evidence.contextual` in RegionCore). The statement of such a region for free
inputs keeps its own status there. It can be refuted, so it is not a premise.

A refutation does not use facts. It is an input of the complete function, so a local
counterexample that no execution reaches is not a refutation.

### Poison inputs

An entry register can be poison. The search tries such an input only if no defined input shows a difference, one register at a
time. The counterexample names no value for this register, and Lean checks it as each other counterexample. A total claim
gets no poison input, because its admissible states can exclude it. A counterexample must not depend on how far a poison lane
spreads in a bitcast ([vector operations](vector-operations.md#bit-conversions)).

## Limits

- The changed code of one region must be in one block.
- A definition that contains a division gives no fact.
- A statement has at most 24 definitions for its operands and 8 branch conditions. With
  fewer facts the result is `UNKNOWN` or a region status, and never a wrong verdict.
- A function whose new side lists its blocks in another order can use definitions that
  the regions already have, but shared instructions do not leave a region there.
- [Facts across control flow](joins.md) has the facts at joins and loop headers, `G_ASSERT_*`,
  poison, choices (`G_FREEZE`, `G_IMPLICIT_DEF`) and the real inputs (27A11 to 27A18).

## Expectations for batch A

The table freezes the expected results of the first part of package A before batch A runs.
Each case is a function pair of [fact_cases.py](../../tests/fact_cases.py). The expected
result comes from the rules of LangRef: `test_facts.Expectations` compares it with an
interpreter that uses nothing of the pipeline. The scope of each `PROVED` and `REFUTED` is
the production function, with strict replay. [batch-a.md](batch-a.md) has the results of
batch A for all cases, 27A01 to 27A18.

| ID | Cases with `PROVED` | Cases with `REFUTED` |
| --- | --- | --- |
| 27A01 | `zext_and_255`, `zext_and_255_in_arm` | `free_and_255` (256), `zext_and_127` (128), `zext_and_127_in_arm` |
| 27A02 | `sext_again`, `sext_inreg_in_arm` | `free_sext` (128), `zext_then_sext` (128), `zext_inreg_in_arm` |
| 27A03 | `or_again`, `known_bits_and_248`, `known_bit_8_is_8`, `known_bit_4_is_0`, `two_masks_15` | `or_says_nothing_of_input`, `known_bits_and_240`, `known_bit_16_is_0`, `known_bit_16_is_16`, `two_masks_31` |
| 27A04 | `extend_ult_128`, `extend_sgt_minus_1` | `extend_ult_129`, `extend_slt_0` (128) |
| 27A05 | `wrap_250_255`, `wrap_one`, `wrap_exact_value`, `wrap_empty` | `wrap_245_255` (245), `wrap_full`, `wrap_ignored` |
| 27A06 | `nuw_below_255`, `nsw_below_127` | `nuw_other_edge` (255), `nuw_no_bound`, `nsw_unsigned_bound` |
| 27A07 | `self_division`, `self_division_free` | `early_division` (a zero divisor on the path that returns 7) |
| 27A08 | `equal_edge` | `unequal_edge` |
| 27A09 | `power_of_two`, `power_or_zero` | `three` (5), `power_or_zero_back` |
| 27A10 | `shift_below_32`, `shift_up_to_31` | `shift_up_to_32` (32), `shift_other_edge`, `shift_other_amount` |
| Two independent facts (A3) | `two_facts_mask_and_edge` | `two_facts_edge_only` (16), `two_facts_mask_only` (15) |

`wrap_empty` has an empty range on an edge that no execution takes. The premises of its local
statement are false, and this gives the proof. `late_division` (27A07, the correct direction of
`early_division`) is a correct pair, and the test accepts any result for it except `REFUTED`. The other directions `self_division_free_back` and `three_back`
are `REFUTED`, and so is `power_of_two_back`, which is wrong only for a poison divisor
([poison inputs](#poison-inputs)).

A fact ends at an instruction that writes its registers (`RegionFacts.fact_dies`), and a changed
fact, edge, point, order or certificate is rejected
(`test_facts.Production.test_lean_rejects_a_changed_fact`,
`test_replay_binds_the_contextual_certificate`).

## Open items

| Item | Status | Owner |
| --- | --- | --- |
| A fact about one lane of a vector | Closed by stage 27-C: each lane is a register of the program model ([vector-flow.md](vector-flow.md)) | - |
| Facts in a function with a floating-point choice, for example `G_FPEXT` or `G_FADD` | Closed by stage 29-C: `FPSimOn` ([FPFacts.lean](../../GMIR/FPFacts.lean)) | - |

## Reproduction

```sh
lake build
lake env lean tests/RegionFacts.lean
python3 -B tests/test_facts.py Expectations Meaning
python3 -B tests/test_facts.py Production
python3 -B tests/test_fact_directions.py
```

`Expectations` compares each case with an interpreter of the MIR text. It uses nothing of
the pipeline. It tries each value of the narrow operand.
