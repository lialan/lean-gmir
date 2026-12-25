# GMIR function entry in Phase 2.10 B

The base is `e828a9de8886b94a0ae644cf48e0cb7bb0cc3df1`. The project adopts
`gmir-entry-v2` for ordinary physical live-ins. This is a GMIR comparison
assumption. It gives no additional LLVM IR attributes, memory permissions
or guarantees about selected code.

## Derivation and claim

The reader projects each raw snapshot. [The interface](../../region-core/python/region_core/contract.py)
collects the union of entry uses, including uses in guards, merges and returns.
Each slot records its location, type, origin and the sides that use it. A
physical input read only by the target still needs a value. A lane mask on a declaration
does not rename its register. The adapter checks storage units and recognized AMDGPU
reservations such as `$sp_reg`. A missing declaration for an ordinary register in an
explicit list gives no claim. The contract,
the two endpoint semantics, the report and strict replay name the policy.
Replay rebuilds the interface and compares the entire contract. It refuses
the old comparison schema and the stage A policy `gmir-entry-v1`. The latter
allowed poison at physical entry. The in-memory answer key includes the
policy and statement. Persistent cache keys bind the profile and premises.

| Origin | Consequence |
| --- | --- |
| Ordinary physical input | One arbitrary defined word shared by both sides until the next definition. Every projected LLVM lane is required. |
| COPY from that input | Reads its bits. A defined pointer need not be dereferenceable. |
| Virtual live-in or COPY from a virtual register | No new definedness. COPY propagates the source value. |
| G_IMPLICIT_DEF or undef use | Existing choices and refusal rules apply. One instruction shares a register choice across repeated reads. |
| G_FREEZE | Keeps a defined operand. An execution fixes its choice for all uses of the result. |
| Region, PHI or backedge | Only predecessor facts, the incoming edge and proved invariants justify definedness. |
| Pair, alias or subregister | Identical views share one slot. Lanes of the same shape partition a word. Overlapping storage through distinct views or unsupported mappings blocks a function claim via the [storage checks](../../region-core/python/region_core/storage.py). |
| Hardware aperture | Real `$src_*` registers are physical. A witness cannot select their bits. The pure-program checker proves the difference for every completion of a partial input, then checks a defined completion against the entry contract. |
| Object symbol | Only the `$object.` namespace is synthetic. Placement and alignment rules apply independently. |

[The Lean contract](../../GMIR/EntryContract.lean) takes the width and register
ID of each required location. The all-zero file proves nonemptiness for any
such list. Plain and choice programs use the same register predicate.
Memory programs conjoin it with the memory entry condition on the same world.
FP quantifies over environments outside the predicate. All-state composition,
including contextual, loop and range steps, implies the restricted claim by
`restrict`. Operand range certificates retain their full scope. A witness for
a range operation must cover all required readings. A joint FP and memory
instruction with an additional unresolved range still gets the existing
explicit refusal in `region_float_memory.require_total`. Total adds the
remaining input slots and retains source termination. The sequential
[execution scope](../verification-scope.md) and each memory contract's
noninterference premise are unchanged.

All symbolic paths and the vector memory fallback use `region_program.admissible`.
A register omitted in `entryRegs` still denotes poison. Lean proves
`EntryContract.Holds` for the concrete assignment used by the negation,
including memory witness registers. The kernel also checks behavior, source
coverage and endings. A missing required key cannot satisfy the premise.
An explicit poison marker fails input validation. Flagged operations may
still create poison. No entry rule is applied to the outputs of a step.

## Historical refutations and expected regressions

The [witness inventory](withdrawn.md) lists 16 rows with missing physical
inputs in the published Phase 2.7 batches and 396 archived assignments
(including reruns). It includes witness omissions in unrelated, unused
operands. The old reports and denominators are historical. A withdrawn
witness leaves the claim UNKNOWN until a new certificate or legal refutation
is checked. The following are expected outcomes, with CI pending.

| Tests and records | Reason and expected result |
| --- | --- |
| `test_symbolic.py` methods `test_poison_entry`, `test_freeze_sharing`, `test_merged_register`, `test_branch_poison`, `test_target_read_after_poison_store` | The pure entry mask has no separating model. Internal signed overflow retains each negative control. `RegionEntryContract.lean` proves the mask identity on the legal domain. |
| `region_fixtures.py`, `test_regions.py`, `test_region_discovery.py` and `discovery_cases.py` | `and_zero_exchanged` and `mask_can_be_poison` remain REFUTED from internal signed or unsigned overflow. |
| `choice_cases.py`, `choice_flows.py`, `test_choice_production.py`, `verdicts.py`, Phase 2.6 [choices](../phase26/choices.md) and [deferred](../phase26/deferred.md) | Oversized shifts supply the operand for `c02_no_poison`, `c04_independent`, `c04_two_choices`, `c05_split`, `c06_sunk`, `c15_split`, `c15_undef_returns_apart`, `c16_joint` and `d03_other_carry`. Keep REFUTED. The open wide controls retain the shared-choice question. Model-only tests retain arbitrary inputs. |
| [Batch A](../phase27/batch-a.md), [facts](../phase27/facts.md), [joins](../phase27/joins.md), `test_facts.py`, `test_joins.py` | `fact_cases.power_of_two_back` and `join_cases.zero_of_value_back` use overflowing additions. `context_choice_cases` uses an oversized shift for `freeze_independent`, `freeze_exchanged` and `freeze_pair`. Keep REFUTED. |
| [Scalar forms](../phase27/scalar-forms.md), [fields](../phase27/fields-and-fixed-point.md), `field_cases.READS_MORE`, `test_fields.py` | All five reverse cases use an overflowing signed add for the extra base. Keep REFUTED with both physical inputs. |
| [Vectors](../phase27/vectors.md), [vector flow](../phase27/vector-flow.md), [acceptance F27-045](../phase27/acceptance.md), `test_vector.py`, `test_vector_flow.py` | `vector_cases.c05_bounded_same_back` overflows before masking. The two splat and three split-choice controls in `vector_cases` and `vector_flow_cases` shift by the operand width. Keep REFUTED. |
| [Vector operations](../phase27/vector-operations.md), `test_deferred_27.py`, `test_vector_ops.py` | Withdraw the 18 poison-lane witnesses among the 96 `legalize-shuffle-vector.s16.mir` functions. Local and internal poison remain possible, including the bitcast ambiguity check. |
| [Phase 2.8 workloads](../phase28/acceptance.md), [P0](../zero-fuzzing.md), `test_memory_record.py`, [packing](packing.md) | Withdraw the three `PACKED_STORES` witnesses. Historical comparison still checks the old byte loss. Stage C requires three replayed function proofs at the original alignments and rejects all three archived inputs. |
| Audit28 `noundef-input`, `dead-on-return-fixed`, `writeonly-arg` | Old assignments omit a physical input. The target-only input in the store regression cannot refute zero versus a masked zero. No inference about dead stores or argument attributes follows. |
| [FP fused](../phase29/fused.md), [FP vectors](../phase29/vectors-memory.md), [acceptance](../phase29/acceptance.md), `test_region_fused.py`, `test_float_vectors.py`, `test_float_modes.py` | Rebuild sparse assignments using defined inputs. The independent all-state vector examples can still reason about poison. No new equivalence follows for a register bitcast. |
| Remaining archived rows in the index, including `test_fixed_point.py`, `test_integer_flows.py`, `test_memory.py`, `test_region_float.py`, `test_fastmath.py` and the form probes | Require a new model including even unused physical operands. Preserve wrong-result expectations where the difference comes from a value, instruction choice or internal poison. |

## Checks

The target is the pinned AMDGPU LLVM revision
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The compatible Lean 4.37.0
sources inspected were lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`
and lean-rj-isa `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`. B reuses GMIR
values, register files, choice and memory machines. It introduces no new
arithmetic, ISA instruction or package dependency.

With the pinned `llc` on PATH, the focused reproductions are

```sh
lake build
lake env lean tests/RegionEntryContract.lean
PYTHONPATH=tests:region-core/tests python3.13 -B -m unittest test_entry_contract
python3.13 -B tests/no_fuzzing.py
```

The CI matrix discovers both new test files. Its function test checks
MachineVerifier, verdicts, strict replay and resealed forgeries.
