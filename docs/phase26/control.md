# Control flow, observations and poison (B01)

This document defines `G_SELECT`, `G_PHI`, `G_BR`, `G_BRCOND`, returns and loop
control in the function theorem. The definitions are `choose` in
[Region.lean](../../GMIR/Region.lean) and `transfer` and `Jump.exec` in
[Program.lean](../../GMIR/Program.lean). No other definition of these operations
decides a function. [RegionControl.lean](../../tests/RegionControl.lean) proves the
theorems of this table.

## Model

| Case | Result | Theorem |
| --- | --- | --- |
| `G_SELECT` with a defined condition | The selected operand. The other operand has no effect | `select_defined_iff` |
| `G_SELECT` with a poison condition | Poison, also if the two operands are equal | `select_poison_condition` |
| `G_AND` or `G_OR` with a poison operand | Poison | `strict_poison` |
| `G_BRCOND` with a poison condition | Immediate undefined behavior | `branch_poison` |
| `G_BRCOND` with a defined condition | The PHIs of the taken edge only | `branch_true`, `branch_false` |
| `G_PHI` | The operand of the taken edge, in the state before the edge | `phi_value` |
| Several PHIs | One parallel assignment. Their order has no effect | `phi_exchange` |
| A return of poison | A normal return that shows poison | `poison_observed` |

Poison is a value and undefined behavior is an execution. Thus a poison value that
no instruction reads has no effect (`dead_poison_removed`, `dead_poison_added`).
A branch on poison and a division with a poison divisor have undefined behavior. A
poison dividend gives poison, or undefined behavior for a signed division by minus
one ([Division and remainder](divisions.md)).

An observation holds all output registers as one value, so the outputs stay
correlated.

## Branches with exchanged successors

The new side can use the opposite condition and exchange the two successors. The
relation at a program point (`Rel`) has a list `flips` for this case. The pair
`(a, b)` states that the new `i1` register `b` refines the complement of the old
register `a`. The complement of poison is poison.

1. The alignment pairs the edges and gives the condition the view `not`.
2. The local statement of the region complements the old side of this output. The
   independent checker derives the view from the edges of the two graphs, and it
   builds the same statement.
3. `InstsSim.flipRegion` uses the local theorem to establish the pair. If the
   region also has a division that can trap, `InstsSim.flipTraps` does both. The
   rule without a complement, `InstsSim.traps`, is a special case of it.
4. `termOK` accepts exchanged successors only with such a pair. It accepts equal
   successors only with the ordinary relation.

Before this change, the plan had the gap `guard-inverted`, and the function had no
verdict.

Two branches can read two registers with equal expressions. The local statement then
has one output for the two ports. A step with the list `slots` gives the output of the
certificate for each port, and `Rule.Valid.at` or `TrapValid.at` gives the theorem
with one output for each port.

`edgeOK` also accepts PHIs in another order, and a PHI that only one side has. A
PHI without a partner makes no claim, so a later use of it needs its own proof.

`invert_combine` has the shape that the combine `opt_brcond_by_inverting_cond` writes.
The combine loads the constant `true` again, also if the function has it. The
alignment then pairs one constant with two. The composition gives each constant at
most one partner, and the other load stays on its side alone
(`constant_loaded_twice`, `constant_one_more_load`).
The recorded AMDGPU corpus has no conditional branch, so no recorded pair covers this
rule.

If the two successors look equal, the alignment tries both ways to pair them. If
several branches are like this, it also tries the positions of the blocks, because a
pass that inverts conditions keeps the block list.

## Search for a counterexample

The sampler now also tries the largest signed and the largest unsigned value of one
input, with a small and a large value of the other inputs. A comparison with a
wrapped value can then take both branches. The samples are not trusted: Lean checks
each refutation.

## Evidence

The pairs are in [control_cases.py](../../tests/control_cases.py), and
[test_control.py](../../tests/test_control.py) runs them through `gmir diff` and
strict replay. It compares each verdict with an interpreter of the MIR text that
uses nothing of the pipeline.

| Case | Evidence |
| --- | --- |
| B21 | `select_*_arm_*`, `select_guards_*` pairs, `select_defined_iff` |
| B22 | `strict_*` pairs, `and_to_select`, `or_to_select`, `select_to_and`, `select_to_or` |
| B23 | `phi_*` pairs, `branch_true`, `branch_false`, `phi_value` |
| B24 | `invert_*`, `invert_combine`, `invert_two_branches`, `invert_remainder` and `loop_inverted` pairs, `inverted_refines` |
| B25 | `invert_*_only`, `invert_at_equality`, `invert_signedness`, `loop_inverted_wrong`, `condition_only`, `successors_only` |
| B26 | `dead_*` pairs, `dead_poison_removed`, `dead_poison_added` |
| B27 | `observe_*`, `loop_sum_nuw_back`, `poison_observed` |
| B28 | `loop_*`, `shared_diamond` pairs, [test_region_compose.py](../../tests/test_region_compose.py), [test_region_loop_mutants.py](../../tests/test_region_loop_mutants.py) |

```sh
python3 -B -S -m unittest discover -s tests -p test_control.py -v
lake env lean tests/RegionControl.lean
```

[package-b.md](package-b.md) is the index of B01 to B28.

## LLVM source

| Subject | Source |
| --- | --- |
| Poison condition, selected operand, incoming value of the edge | `llvm/docs/LangRef.md`: `br`, `select`, `phi`, "Poison Values" |
| A return operand with `noundef` | `llvm/docs/LangRef.md`: `noundef`, "Poison Values" |
| Operand shapes | `llvm/include/llvm/Target/GenericOpcodes.td`: `G_SELECT`, `G_PHI`, `G_BR`, `G_BRCOND` |
| No poison rule for the generic opcodes | `llvm/docs/GlobalISel/GenericOpcode.md` |
| `br` becomes `G_BRCOND` and `G_BR` | `llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp`: `emitSwitchCase` |

The audit read these files at the model pin
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

- LangRef: a `br` on poison has undefined behavior. A `select` with a poison
  condition gives poison. A `phi` has the value of the predecessor block that
  executed just before.
- LangRef has the example of a `br` on poison with two equal labels: it is undefined
  behavior also there (`branch_equal_arms_nsw_back`).
- LangRef: a return of poison is a normal return, except if the function or the call
  has `noundef` on the return value. Then it is undefined behavior. MIR does not
  keep this attribute, so the model observes the poison value. For a source function
  with `noundef`, the model asks for more than LLVM and can refute a change that
  LLVM permits. It accepts no wrong change.
- `GenericOpcodes.td` gives no rule for a poison condition of `G_BRCOND`. This model
  gives `G_BRCOND` the meaning of the IR instruction `br`. This is an interpretation
  and not a statement of the generic MIR documentation.
- The conditions of `G_SELECT` and `G_BRCOND` have the type `i1` in the function
  model. A target can use a wider condition with its own Boolean contents. The
  function model does not state this rule, so such a function has no verdict.

To compare the text, use a clone that has the pin:

```sh
git show 37a1706d0eac1774701a0a44d9fb4fa542f56fde:llvm/docs/LangRef.md
git show 37a1706d0eac1774701a0a44d9fb4fa542f56fde:llvm/include/llvm/Target/GenericOpcodes.td
```

## Limits

The search can be incomplete for a correct pair. The pairs with the mark `VALID`
have no function verdict, or they can get `PROVED` later:

- A fact that only one path has, such as `x < y` in one arm (`select_arm_nuw_back`).
- A strict operation that replaces a select, when only another operand shows that
  the skipped value is defined (`strict_*_defined_back`).
- A new flag that only a loop invariant justifies (`loop_counter_nuw_back`).
- A change in a block that no execution enters (`phi_never_taken_back`).
- An unused PHI that only one side has (`dead_poison_phi`).

`G_BRINDIRECT`, `G_BRJT` and irreducible loops are not part of B01.
