# The behavioral refinement contract (C02)

This is the authoritative definition of GMIR translation validation. The
definition is `BehaviorRefines` in
[Behavior.lean](../../region-core/lean/RegionCore/Behavior.lean).
`GMIR.Program.Refines` in [Program.lean](../../GMIR/Program.lean) is this
definition on two GMIR programs, so the function theorem that the pipeline
renders states the contract.

| Item | Revision |
| --- | --- |
| lean-gmir base | `a704fd0c63369949e9a23ded543e273e39407c59` |
| LLVM model pin | `37a1706d0eac1774701a0a44d9fb4fa542f56fde` (`integration/region_opcodes.json`) |
| Lean | 4.37.0 |

## Definition

For each admissible input, a program has a set of behaviors (`Outcome`):

| Behavior | Meaning |
| --- | --- |
| `ret l o` | Events `l`, then a normal return with the observation `o` |
| `ub l` | Events `l`, then immediate undefined behavior |
| `div d` | An infinite execution. `d` holds for each finite prefix of its events |

The target refines the source if both conditions hold on each admissible input:

1. The target has a behavior.
2. For each target behavior `t`, the source has a behavior `s` that allows `t`.

| Source behavior | Target behaviors that it allows |
| --- | --- |
| `ret l o` | `ret l o'`, where `o` and `o'` are related as one joint value |
| `ub l` | Each behavior that shows at least the events `l` |
| `div d` | `div d'` with the same events |

The target choice comes first and the source answers it. A source choice can
depend on the target choice (`SetRefines.choose`).

How the contract treats the items of the specification:

- **Poison** is a value in the observation, not a behavior. `ObsRefines` relates
  source poison to each target value and a defined source value only to itself.
- **An unspecified result** is a set of returns, one for each permitted value.
  It does not include poison.
- **Correlated outputs** stay correlated, because one observation holds all outputs.
- **Empty sets** cannot give a proof. Condition 1 rejects an empty target set.
  `NMachine.nonempty` proves that each machine satisfies it: a machine has a
  step in each state (`progress`), so a model cannot lose a behavior by being stuck.
- **Divergence** is a defined behavior. A target cannot add it, and it cannot
  replace a source divergence with a return.
- **Unsupported semantics, exhausted resources and invalid input** are verifier
  results (`Judgment`). They carry no evidence for or against the claim, and
  `Outcome` has no constructor for them.
- **Invalid programs** are outside the domain of the contract. The type
  `Program` holds a proof of `closedBlocks`: the entry block and each jump
  target exist. `Program.relabel` keeps this property. Lean gives an error for
  a program with a missing block, so neither a proof nor a refutation can name
  one (`invalid_no_verdict`). `Program.undefined_cause` proves that UB comes
  from an instruction that traps or a branch on poison.
- **Total correctness** is stronger: `Program.Total` is the contract and
  termination of the source on a nonempty set of inputs.

## Theorems

All proofs use only `propext`, `Classical.choice` and `Quot.sound`.

| Required result | Theorem |
| --- | --- |
| Reflexivity | `SetRefines.refl`, `BehaviorRefines.refl`, `Program.Refines.refl` |
| Transitivity | `SetRefines.trans`, `BehaviorRefines.trans`, `Program.Refines.trans`. Restriction: the observation relations must compose |
| Behavior inclusion | `SetRefines.of_subset`; `refines_eq_iff`: without source UB and with equal observations, refinement is inclusion of a nonempty set |
| Deterministic programs | `behaviorRefines_iff`, `refines_nondet_iff` |
| Nondeterministic choices | `SetRefines.choose` |
| Region composition | `TargetSim.behaviorRefines` for nondeterministic machines, `behaviorRefines_of_lockstep` for deterministic ones, `Program.refines_of_blocks` for GMIR blocks, `Program.Refines.relabel` for block order |
| Acceptance | `Program.refines_of_blocks`, `Judgment.sound` |
| Refutation | `not_refines_iff` (sound, and complete if the target set is not empty), `not_behaviorRefines_of_return`, `not_behaviorRefines_of_divergence`, `Program.not_refines_of_refutes`, `Judgment.refutes` |
| Deterministic compatibility | `FunctionRefines.behavior`, `functionTotal_iff`, `Program.refinesOn_iff`, `Program.total_iff` |

`TargetSim` is sound but not complete. The source answers one target step at a
time, so it cannot prove a pair in which the source must choose before the
target does.

## The relation before this change

`FunctionRefines` says: for each source return, a related target return exists.
Before this change, `Program.Refines` was this clause. For deterministic
programs it gives the contract only together with `KeepsDivergence`: if the
source diverges, the target diverges. `spin_not_give` is a pair that satisfies
the clause and not the contract. For nondeterministic programs the clause is
not sufficient even without divergence:

| Case | `FunctionRefines` | Contract |
| --- | --- | --- |
| Source returns {0}, target returns {0, 1} | Its clause holds (`sourceDriven_accepts_expansion`) | Refuted (`A02_expansion`) |
| Source diverges, deterministic target returns | Holds vacuously (`spin_not_give`) | Refuted |
| Deterministic source returns | Exact: the target cannot have UB or diverge | Same |
| Source has UB | Allows each target | Same, if the target keeps earlier events |

An exchange of the quantifiers is also not enough. "Each target return is a
source return" holds for a target that never returns
(`targetReturns_accepts_divergence`).

### The bridge

For deterministic machines, `behaviorRefines_iff` is an equivalence:

```text
BehaviorRefines  <->  FunctionRefines  and  KeepsDivergence
```

Neither part implies the other. The hypotheses that give `KeepsDivergence` are explicit:

- Both sides take one step together (`behaviorRefines_of_lockstep`). Each
  composed GMIR proof has this form, because block `i` faces block `i`.
- The source does not diverge on an admissible input (`FunctionRefines.behavior`).
  `divergence_hypothesis_needed` shows that this cannot be dropped.

`returns_of_cuts` and `LoopProof` let the sides take different numbers of
steps, and they prove only the return clause. To get the contract, add source
termination, for example with `LoopTotal`.

### Dependencies and reuse

| Item | Decision |
| --- | --- |
| `Machine`, `Step`, `returns_of_lockstep`, `returns_of_cuts` | Reused. `Machine.nondet` gives the behavior set of a `Machine` |
| `FunctionRefines`, `FunctionTotal` | Kept as proof steps. No GMIR definition uses them as its conclusion |
| `Program.Refines`, `Program.Total` | Redefined with the contract. Names and rendered statements are unchanged |
| `Program.refines_of_blocks`, `Program.Refines.relabel`, `Program.not_refines_of_refutes`, `Program.not_total_of_refutes` | Same statements, proved again for the stronger definition |
| `Program` | Same blocks, with the new field `closed`. Before this change a missing block was UB, so an invalid source refined to each target. The renderer writes `by decide +kernel` for the field, so the kernel checks each rendered program |
| `GMIR.Refines`, `ObsRefines` | Reused as the observation relation |
| `Freeze.Valid` | Already has the correct order: the source choice follows the target choice. Package C must connect it to `NMachine` |

No duplicate semantics was added. The composed block proofs already matched
each step of both sides, so the stronger definition needs no new evidence in a
rendered proof.

## LLVM sources

Line numbers are for the model pin.

| Rule | Source |
| --- | --- |
| UB > poison > undef > freeze(poison) > concrete value, replacement only to the right | `llvm/docs/UndefinedBehavior.md`, 21-22 and 432-435 |
| UB does not travel back over observable behavior without `willreturn` | `UndefinedBehavior.md`, 80-112; `LangRef.md`, 2532-2546 |
| Poison can become each value of the type | `UndefinedBehavior.md`, 236-237 |
| `undef` can become a concrete value, not poison | `UndefinedBehavior.md`, 208-209 |
| Silent divergence is UB only under `mustprogress` | `LangRef.md`, 2958-2973 |

Interpretations and ambiguities:

- **These are LLVM IR documents.** The GMIR documents do not define refinement,
  UB or divergence. We apply the IR rules to GMIR because GlobalISel translates
  IR and passes rely on them. This is an assumption, not a quoted GMIR rule.
- **`willreturn` and `mustprogress` are not used.** The contract keeps the events
  before UB and keeps divergence defined. `SetRefines.mustProgress` proves that a
  proof stays valid if silent divergence is UB on both sides. A refutation that
  depends only on divergence may not apply to a `mustprogress` function. The
  report of such a refutation must say this.
- **Volatile accesses and calls have no events yet.** The GMIR program model has
  no effects, so its event type is `Empty`. A model with effects must use
  `NMachine` with events. Memory stays unsupported.

## Acceptance cases

The machine-level cases are in
[RegionBehavior.lean](../../tests/RegionBehavior.lean), the GMIR cases in
[RegionTotal.lean](../../tests/RegionTotal.lean). These results are
mathematical. They do not show that a command reports the verdict.

| Case | Theorem |
| --- | --- |
| A01 | `A01_narrowing` |
| A02 | `A02_expansion` |
| A03 | `A03_identical` |
| A04 | `A04_disjoint` |
| A05 | `A05_correlated`, which also shows that each component alone is accepted |
| A06 | `A06_new_ub`; GMIR: `trap_direction` |
| A07 | `A07_new_divergence`, `A07_cycle`; GMIR: `give_not_spin`. The evidence is a proof of divergence. `no_decision`: exhausted resources refute nothing |
| A08 | `A08_empty`, `A08_no_return` |
| A09 | `A09_source_ub`, `lattice`; GMIR: `trap_direction` |
| A10 | `A10_bridge`; GMIR: `count_mask_refines`, `count_mask_total` and the other `tests/Region*.lean` proofs |

**Independent check.** [test_behavior.py](../../tests/test_behavior.py) compares
the contract with a reference on all 65,025 pairs of nonempty subsets of eight
behaviors. The reference applies the replacement steps of the LLVM lattice
until nothing changes. It does not use the Lean definition. `menu_refines`
proves that the Lean table decides the contract. The reference treats UB with
events as described above, so it shares that reading of LLVM.

```sh
lake build
python3 -B -S -m unittest discover -s tests -p test_behavior.py -v
lake env lean tests/RegionTotal.lean
```

## Open for the next stage

These items concern production acceptance. This stage does not close them.

1. **Conclusion label.** Contracts and evidence still name the default conclusion
   `source_returns_implies_target_returns`. The theorem now proves more than the
   label says. The label, the schema and the replay identity need a new name or
   revision. The checker digest covers the changed Lean files, so strict replay
   already rejects older evidence.
2. **Report of invalid programs.** The graph builder rejects a missing block, and
   the Lean theorem cannot be stated for one. The entry points must report such
   input as invalid, not as a failed proof.
3. **Refutation by divergence.** `Program.refutes` covers a wrong result and
   target UB. The theorems for divergence exist, but no checked certificate for
   a GMIR program uses them. Such a pair stays open and is not refuted.
4. **Nondeterministic GMIR programs.** The program model is deterministic.
   Package C must give it choices through `NMachine`.
5. **Division inside an expression.** `Expr.traps` examines only the top
   operation of an instruction. The renderer writes one opcode for each
   instruction and puts a division only there, so a rendered program is not
   affected. A program written by hand can hide a trap in an operand. Package B
   (I04) must close this.

Phase 2.5 has open items in [its record](../phase25/acceptance.md#open-items).
None blocks the definition or its proofs. U02, U05 and U07 (entry point
comparison and tampering tests) affect the next stage.
