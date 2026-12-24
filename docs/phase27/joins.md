# Facts across control flow, assertions and real inputs (A01, A4 to A6)

This document continues [facts.md](facts.md). It covers the acceptance cases 27A11 to 27A18.

## Facts at joins and loop headers

An equation of an instruction or a branch condition ends at a PHI that writes its register. A PHI can start a new fact.
Such a value fact is `["value", w, r, op, n]`. It says that register `r` of width `w` is equal to `op r n`.

| `op` | Meaning |
| --- | --- |
| `G_AND` | Each bit that is zero in `n` is zero in `r` |
| `G_OR` | Each bit that is one in `n` is one in `r` |
| `G_UMIN` | `r` is at most `n`, as an unsigned number |
| `G_UMAX` | `r` is at least `n`, as an unsigned number |

The equation also holds for poison. A value fact never says that `r` is defined.

Each edge into the block needs its own reason (`composition.joins`). The reason names the facts before the jump that it
uses, the condition of the edge if it uses it, and a local statement with its own certificate. The statement is
`op(source, n) = source`, where `source` is the operand of the PHI for this predecessor. A literal operand needs no
certificate, because the kernel computes both sides.

- **Join.** The fact holds after the join only if both edges give it. The operand of each predecessor decides.
- **Loop header.** The edge from outside is the entry case. The backedge is the induction step, and it can use the fact at
  the header, because the header carries it to the latch. The entry case does not have it.
- **Circular reasons.** A fact that only the latch supports has no entry case, so there is no proof
  (`no_circle` in [RegionJoins.lean](../../tests/RegionJoins.lean)).

| Theorem in [JoinFacts.lean](../../GMIR/JoinFacts.lean) | Statement |
| --- | --- |
| `FactFlow.deduce` | An edge carries a fact if the facts before it give the equation for the operands of its PHIs |
| `FactFlow.append` | Facts with different reasons go together |
| `Context.Gives.of_rule` | The certificate of the local statement gives the premise of `deduce` |

`Program.refines_of_factBlocks` is unchanged. It asks for all facts on all edges.

[region_invariants.py](../../integration/region_invariants.py) proposes the facts. It is a search and it is not trusted. It
computes bits and an unsigned interval for each register and goes round each loop until nothing changes. A wrong proposal
gives no proof. [region_joins.py](../../integration/region_joins.py) is the trusted part. It writes the Lean text.

If two branch conditions contradict each other, no execution arrives at the block. Then both conditions go into the local
statement, and its premises are false. Only edges on each path to the block give these conditions, so this is evidence
that the block is not reachable. `arm_reachable` has almost the same conditions, and a reachable input refutes it.

## Assertions

[region_asserts.py](../../integration/region_asserts.py) defines the meaning and cites the pinned LLVM sources.

```text
G_ASSERT_ZEXT x, k = x if x is the zero extension of its low k bits, else poison
G_ASSERT_SEXT x, k = x if x is the sign extension of its low k bits, else poison
G_ASSERT_ALIGN x, n = x if x is a multiple of n, else poison
```

The selector of LLVM replaces the destination of each of these hints with the source. LLVM does not say what a wrong
promise means. Poison for the one result is the weakest meaning that lets a transformation use the promise.

| Change | Result |
| --- | --- |
| Use a promise of the old program | PROVED |
| Replace the destination by the source | PROVED |
| Add an assertion that the old program supports | PROVED |
| Add an assertion that only supports itself | REFUTED |

The meaning gives poison to the result of the assertion. It says nothing about the source register, so a new assertion
cannot limit the inputs of the old program.

The value of `G_ASSERT_ALIGN` can be an integer or a pointer. The AMDGPU rules have S32, S64 and the pointer types
(`AMDGPURegBankLegalizeRules.cpp`). The alignment is a power of two. In the integer form it is at most 2^w, as in a local
statement. The function path writes the pointer form as integer operations on the address, with the same meaning
([Pointers](../phase28/pointers.md)). `assert_align_pointer` is the case for it.

The three assertions are `stable` ([Assertions](../families/assertions.md)). A saved pair without a compiler identity can thus
use them. This relies on the meaning above for all LLVM revisions that have these operations.

## Poison and choices

`(x +nuw 1) & 0` is zero for each defined operand and poison for `x = 2^32 - 1`. `zero_of_poison` and
`branch_on_zero_of_poison` show the difference in both directions: a branch on the poison value is undefined behavior.

For `G_FREEZE`, [context_choice_cases.py](../../tests/context_choice_cases.py) has the function pairs of 27A16, and
[RegionJoins.lean](../../tests/RegionJoins.lean) has the same two cases as programs with choices:

- `repeated_refines`: two uses of one freeze give equal values, also for a poison operand.
- `independent_differs` and `pair_differs`: two freezes can give different values, so the change is refuted.

A function theorem can use facts in a program with choices (`ChoiceProgram.refines_of_factBlocks` in
[ChoiceFacts.lean](../../GMIR/ChoiceFacts.lean)): a fact stays after a choice site that does not write its registers.
If a function has a choice and a region needs a fact, the pipeline uses this theorem. Else it uses the theorem without facts.
`both_fact_and_choice` in [vector_flow_cases.py](../../tests/vector_flow_cases.py) has a fact of a lane and a choice.

## The real combiner input

[context-facts.mir](../../tests/codegen/context-facts.mir) is an input of `amdgpu-prelegalizer-combiner`. The programs are
written for this test. `gmir pass` runs the real pass and captures both sides, and no snapshot is changed by hand.
A scan of the LLVM code generation tests found no pair in the supported model whose change needs a fact from another block,
so the tests of LLVM itself give no such case here.

| Function | What the combiner knows | Where the producer is |
| --- | --- | --- |
| `byte_in_arm` | A shift by 24 leaves 8 bits | The block before the branch |
| `aligned_in_arm` | `G_ASSERT_ALIGN` promises a multiple of 16 | The block before the branch |
| `masked_join` | Both operands of a PHI have at most 6 bits | The two arms |
| `masked_loop` | The state is zero at the entry and has 4 bits after each round | The loop |

In `masked_join` and `masked_loop` the region is `REGION_REFUTED` for free inputs, and only the facts give the proof. In
`byte_in_arm` and `aligned_in_arm` the planner can take the definition into the region, so the region can also have a proof
without facts.

In `byte_in_arm_wide` the shift is 23. The combiner then keeps the mask. The test makes the same change in both snapshots of
`byte_in_arm`, so that the mask is removed although it counts. The result is `REFUTED`. The other functions have a similar
change of the code before the region. In `aligned_in_arm` the promise is then 8 and not 16.
These are the cases `reachable_*` of [batch A](batch-a.md). In the cases `mutant_*` the old side is the real one, and only the
new side has a wrong change of the unchanged code. They are `REFUTED` too. [combiner_cases.py](../../tests/combiner_cases.py)
has all of these changes.

### Worked trace: `masked_join`

The tool does each step without a hint. The files are in the evidence directory of the function.

1. **Change.** The combiner removes `%8 = G_AND %7, 63` in `bb.3`.
2. **Region.** The changed region is `G_AND` and `G_XOR` on the old side and `G_XOR` on the new side (`regions.json`). Its
   live-in values are `%7` and `%0`. The producers are unchanged code outside the region: `%7` is a PHI, and its operands
   are `G_AND %0, 15` in `bb.1` and `G_AND %1, 63` in `bb.2`.
3. **Free inputs.** For `%7 = 64` the old side gives `%0` and the new side gives `64 ^ %0`. The region is `REGION_REFUTED`.
   No execution has this input, because `%7` is at most 63.
4. **Fact.** `composition.facts` has the value fact `%7 = %7 & 63` at the start of `bb.3`.
5. **Reasons.** `composition.joins` has one reason for each edge, with its own certificate:
   `(%0 & 15) & 63 = %0 & 15` from `bb.1`, and `(%1 & 63) & 63 = %1 & 63` from `bb.2`. `FactFlow.deduce` uses them.
6. **Local obligation.** The fact replaces the free input `%7` (`composition.contexts`):

   ```text
   inputs %x0:_(i32), %x1:_(i32)

   %a0:_(i32) = G_AND %x0, i32 63
   %a1:_(i32) = G_AND %a0, i32 63
   %a2:_(i32) = G_XOR %a1, %x1
   ret %a2
   =>
   %b0:_(i32) = G_AND %x0, i32 63
   %b1:_(i32) = G_XOR %b0, %x1
   ret %b1
   ```

7. **Discharge.** `InstsSimUnder.context` asks that each equation of the statement is a fact at the region. No premise
   stays open.
8. **Function theorem.** `Program.refines_of_factBlocks` gives `Program.Refines old new` for the complete function, without
   a premise. Strict replay checks all steps again.

If the PHI reads `%1` in the place of `%6` in both snapshots, `%0 = 100` and `%1 = 64` give `%7 = 64`. The input of step 3 is
then reachable, and the function is `REFUTED`.

## Reproduction

```sh
lake build
lake env lean tests/RegionJoins.lean
python3 -B tests/test_joins.py Expectations Alignments Meaning
python3 -B tests/test_joins.py Production
GMIR_LLC=/path/to/llc python3 -B tests/test_joins.py Verifier Combiner
gmir pass tests/codegen/context-facts.mir --llc /path/to/llc --output out
# Batch A, 27A01 to 27A18. IN, OUT and READ must not exist.
python3 -B -S tests/batch_a.py inputs IN --llc /path/to/llc
lake env python3 -B -S tests/verdicts.py record . IN OUT --replay
python3 -B -S tests/batch_a.py check IN OUT READ
```

`Expectations` compares each pair of [join_cases.py](../../tests/join_cases.py) with an interpreter of the MIR text. It uses
nothing of the pipeline.

The product reads each pair of the case tables as a snapshot before the legalizer, with live-in registers and full copies of
the inputs ([legal_mir.py](../../tests/legal_mir.py)). A 2-bit or 8-bit value is a `G_TRUNC` of a 32-bit register.
`test_joins.Verifier` shows that MachineVerifier accepts both sides of each pair, and that it rejects the same function without
the live-in list or with a narrow `COPY`. `batch_a.py inputs` runs MachineVerifier on each MIR file of the batch and stops if
it rejects one, or if it accepts one of the two illegal forms.

## Limits

- A value fact is about a PHI of the old program. Its literal comes from bits and an unsigned interval, so a relation
  between two registers is not found.
- If a pass inverts the branch before two similar arms, the aligner can pair the arms the wrong way. The result is then a
  region status and never a verdict of the function (`masked_join_inverted`). The other pairing is a candidate too, but
  the plans have equal gaps, and `align` keeps the first one. A second criterion, for example fewer changed instructions,
  would select it.
- An interval at a loop header goes to the next power of two after three rounds.
- An unused instruction that stays between the instructions of a changed region can stop the composition ("interleaved with
  other code"). The result is then `REGIONS_PROVED` and not a verdict of the function.
- A region that changes several blocks, and a definition that contains a division, give no contextual proof.
- The program model has scalar registers only. Each lane of a vector is such a register, so a fact is about one lane
  ([vector-flow.md](vector-flow.md)).
- A function with a floating-point choice can have a proof with facts ([FPFacts.lean](../../GMIR/FPFacts.lean)), but not if it also
  needs a rewrite that a fast-math flag permits ([fastmath.md](../phase29/fastmath.md)).
