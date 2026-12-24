# Formal discovery in the production verifier

Cut removes concrete input search. A proposal carries no verdict. A function
claim requires a theorem about both original programs under the recorded
contract. A local counterexample alone cannot refute the function.

The source letters below follow the P0 order. **a** denotes a theorem or
verified rewrite, **b** symbolic execution, **c** a decision procedure or
solver, **d** sound abstract interpretation, **e** induction, **f** program
structure and **g** a complete split checked in Lean. Deleted code and explicit
evaluation make no proposals. Paths beginning with `core/` are relative to
`region-core/python/region_core/`.

## Functions and regions

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| integration/regions.py | evaluate | Ran local statement search | Deleted | Local statements go to proof.prove_batch |
| integration/regions.py | Case.__init__ | Accepted external providers | Providers deleted | Bind the comparison, budget and capture |
| integration/regions.py | Case.sample | Generated states, banks and loop traces | Deleted | No entry execution for discovery |
| integration/regions.py | Case.prepare | Passed banks into alignment | Structural **f** | Project both CFGs, check dominance and pair coverage in binding.check_function |
| integration/regions.py | Case.assemble | Passed banks into discovery | Structural **f** | Six arguments to discover. Every required port needs a producer in the proof plan |
| integration/regions.py | Case.settle | Retried with four times the inputs | Structural **f** | Bind each statement and certificate in check_binding. Reopen def-use neighbors of open goals |
| integration/regions.py | Case.plan_choices | Could stop on a proposed witness | Structural **f**, proof rules **a** | Joint choice statements and shared uses checked by region_program.check |
| integration/regions.py | Case.propose_context | Could suppress context proofs | Facts **d**, rules **a** | Check each local premise and its origin in the contextual program theorem |
| integration/regions.py | Case.propose_memory_context | Could suppress context proofs | Facts **d**, rules **a** | Check each local premise and its origin in the contextual program theorem |
| integration/regions.py | Case.compose | Stopped on an unconfirmed candidate | Rules **a,e** | Continue composition after rejection. Preserve conflicting checked evidence under TOOL_ERROR |
| integration/regions.py | Case.compose_regions | Short-circuited on a proposed refutation | Proof rules **a,e** | Composition, frame, entry, transfer, exit and progress in region_program.check. Reject conflicting checked results as TOOL_ERROR and retain both documents |
| integration/regions.py | Case.compose_context | Composed a contextual plan | Rules **a,e** | Check per-edge facts and all local goals in the program theorem |
| integration/regions.py | Case.compose_choices | Tried choice and floating-point inputs | Rules **a**, symbolic **b,c** | Case.proposals solves for a separating behavior. Check every source choice in the original programs |
| integration/regions.py | Case.compose_memory | Tried generated layouts and byte states | Rules **a**, symbolic **b,c** | Case.proposals solves for a memory witness. Check addresses, permissions, contents and endings |
| integration/regions.py | Case.prove_memory | Composed memory steps | Rules **a** | region_memory.check checks the sequential composition |
| integration/regions.py | Case.refute | Lifted executions | Symbolic **b,c** | Case.proposals asks independent solvers. Check the original programs with region_program.check_refutation or region_memory.check_refutation |
| integration/regions.py | Case.proposals | New function and path queries | Symbolic **b,c** | refute_path includes port views, prefix definitions, guards and PHI edges. No local result alone decides a function |
| integration/regions.py | Case.confirm | Wrote the accepted witness | Evidence only | Record the checked theorem, programs, graph and contract digests |
| integration/regions.py | Case.realign | Selected another alignment after local failure | Structural **f** | Rebind the changed goals under the original contract |
| integration/regions.py | Case.tied | Ranked alignment alternatives | Structural **f** | Compare remaining obligations |
| integration/regions.py | Batch.turn | Advanced alternate plans | Structural **f** | Submit changed statements and recheck composition |
| integration/regions.py | Batch.realign | Batched alignment retries | Structural **f** | Bind fresh and reused theorems |
| integration/regions.py | Case.report | Reported sampled inputs and differential time | Deleted fields | Report/v3 and Timing/v2 |
| integration/regions.py | Clock.row | Reported sampled inputs and differential time | Deleted fields | Report/v3 and Timing/v2 |
| integration/regions.py | Batch.totals | Reported sampled inputs and differential time | Deleted fields | Report/v3 and Timing/v2 |
| integration/region_program.py | decisive | Selected observations to try | Deleted | render_refutation binds all observations to the original programs |
| integration/region_pointer.py | place | Generated object addresses | Deleted | require_layout checks a supplied placement |
| integration/region_pointer.py | independent | Re-executed a witness with altered addresses | Deleted | require_each_place and the Lean refutesAbove theorem check independence where required |
| integration/region_pointer.py | correspond | Matched objects and lowered addresses | Structural **f**, rules **a** | Declared identities, types and address spaces bound by projection and program echo |
| integration/region_pointer.py | placement | Matched objects and lowered addresses | Structural **f**, rules **a** | Declared identities, types and address spaces bound by projection and program echo |
| integration/region_pointer.py | lower | Matched objects and lowered addresses | Structural **f**, rules **a** | Declared identities, types and address spaces bound by projection and program echo |
| integration/region_semantics.py | limit | Supplied operand bounds for trials | Deleted | function and traps remain explicit semantics |
| integration/region_semantics.py | Semantics.place | Supplied input generators | Deleted | function and traps remain explicit semantics |
| integration/region_semantics.py | Semantics.corners | Supplied input generators | Deleted | function and traps remain explicit semantics |
| integration/float_ops.py | boundary | Provided floating-point trial bit patterns | Deleted | No replacement input table |
| integration/float_ops.py | corners | Provided floating-point trial bit patterns | Deleted | No replacement input table |
| integration/family.py | Operation.samples | Stored evaluator test metadata | Deleted | None |
| integration/family.py | Operation.limit | Named an operand for input generation | Deleted | None |
| integration/families/shifts.py | shift | Marked the shift count for input generation | Metadata deleted | Keep typed operand checks and poison semantics |
| integration/region_schedule.py | depends | Ordered instructions | Structural **f**, rule **a** | Read/write dependencies, permutation and inverse pulls checked by Reorder in the composition |
| integration/region_schedule.py | propose | Ordered instructions | Structural **f**, rule **a** | Read/write dependencies, permutation and inverse pulls checked by Reorder in the composition |
| integration/region_schedule.py | codes | Ordered instructions | Structural **f**, rule **a** | Read/write dependencies, permutation and inverse pulls checked by Reorder in the composition |
| integration/region_ranges.py | Facts | Derived ranges | Abstract interpretation **d,e** | Transfer, joins and loop widening to closure, checked by rangesOK |
| integration/region_ranges.py | certificate | Derived ranges | Abstract interpretation **d,e** | Transfer, joins and loop widening to closure, checked by rangesOK |
| integration/region_joins.py | Joins.reason | Constructed join proofs | Rules **a,f** | Each predecessor must supply the edge fact used in the contextual theorem |
| integration/region_joins.py | Joins.block | Constructed join proofs | Rules **a,f** | Each predecessor must supply the edge fact used in the contextual theorem |
| integration/region_joins.py | Joins.finish | Completed a join proof | Rules **a,f** | Check every predecessor in the contextual theorem |

## Region core

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| core/exec/__init__.py | sample_rows | Generated assignments | Deleted | None |
| core/exec/__init__.py | boundary_rows | Tried boundary and neighboring values | Deleted | None |
| core/exec/__init__.py | limits | Collected operand bounds for trial rows | Deleted | None |
| core/exec/__init__.py | read_by | Traced entry locations for trial selection | Deleted | None |
| core/exec/__init__.py | related_inputs | Generated correlated bindings | Deleted | None |
| core/exec/__init__.py | straight | Selected the straight-line batch executor | Deleted | None |
| core/exec/__init__.py | sweep | Executed sets of states | Deleted | run accepts one explicit input |
| core/exec/__init__.py | differential | Built traces, banks and candidate differences | Deleted | Solver interface in Case.refute |
| core/exec/__init__.py | poison_witness | Mutated bindings to poison | Deleted | Poison is part of the semantic constraint |
| core/exec/__init__.py | difference | Compared observed rows | Deleted | Original refinement proposition checked in Lean |
| core/exec/__init__.py | refines | Compared observed rows | Deleted | Original refinement proposition checked in Lean |
| core/exec/__init__.py | check_statement | Searched local goals for a distinguishing input | Deleted | Region statements use proof.prove_batch |
| core/exec/__init__.py | ref_type | Resolved widths for trial execution | Deleted | None |
| core/exec/__init__.py | common | Joined data rows | Deleted | Discovery has no bank parameter |
| core/keys/__init__.py | Classes | Identified values and changes | Structural **f** | Full typed expression keys and def-use. The binding checker independently reconstructs all coverage |
| core/keys/__init__.py | number | Identified values and changes | Structural **f** | Full typed expression keys and def-use. The binding checker independently reconstructs all coverage |
| core/keys/__init__.py | locate_changes | Identified values and changes | Structural **f** | Full typed expression keys and def-use. The binding checker independently reconstructs all coverage |
| core/alignment/__init__.py | align | Accepted external data providers | Structural **f** | CFG routes, ports and cuts must pass graph.gate.check_plan and check_function |
| core/alignment/__init__.py | replan | Rebuilt a plan after a change | Structural **f** | Check released context, added joints and coverage |
| core/alignment/control.py | similarity | Scored blocks by instruction overlap | Deleted | No layout assumption |
| core/alignment/control.py | exchanged | Scored branch and layout guesses | Deleted | No layout assumption |
| core/alignment/control.py | Shape | Ordered branch pairings | Structural **f** | Successor signatures and both guard polarities. Each route must prove the guard relation and cover every outcome |
| core/alignment/control.py | lockstep | Ordered branch pairings | Structural **f** | Successor signatures and both guard polarities. Each route must prove the guard relation and cover every outcome |
| core/alignment/control.py | candidates | Ordered branch pairings | Structural **f** | Successor signatures and both guard polarities. Each route must prove the guard relation and cover every outcome |
| core/alignment/matching.py | Samples.agree | Ranked and vetoed ports | Deleted | No provider or data veto |
| core/alignment/matching.py | pair_phis | Selected PHI correspondences | Structural **f,e** | Incoming classes or typed aligned headers. Check every incoming transfer including backedges |
| core/alignment/matching.py | choose_phis | Selected PHI correspondences | Structural **f,e** | Incoming classes or typed aligned headers. Check every incoming transfer including backedges |
| core/alignment/matching.py | match | Synchronized consumers with data vetoes | Structural **f** | Typed operation, effects, ordered operands and def-use. A synchronized operand adds a producer obligation |
| core/alignment/matching.py | match.settle | Synchronized consumers with data vetoes | Structural **f** | Typed operation, effects, ordered operands and def-use. A synchronized operand adds a producer obligation |
| core/alignment/plan.py | positional | Paired positions | Structural **f** | Check typed pairs and matched control |
| core/alignment/plan.py | control_cuts | Formed control cuts | Structural **f** | Check entry and successor coverage |
| core/alignment/plan.py | arcs_of | Joined routes | Structural **f** | Check route endpoints and branch conditions |
| core/alignment/plan.py | dataflow_cuts | Formed def-use cuts | Structural **f** | Check live ports and dominance |
| core/alignment/plan.py | build | Constructed cuts and retained vetoes | Structural **f** | Dominance, context blocks, entry, arcs, excluded guard pairs and live ports checked by graph.gate and binding |
| core/alignment/plan.py | finish | Serialized the plan | Structural **f** | Recheck ownership and the contract digest |
| core/planner/__init__.py | Planner.__init__ | Accepted an evaluator and a witness | Arguments deleted | Keep the two graphs, contract, budget and plans |
| core/planner/__init__.py | Planner.log | Logged sample witnesses | Witness field deleted | AttemptLog/v2 records structural and symbolic diagnostics |
| core/planner/__init__.py | Planner.prepare | Used local trial differences during closure | Structural **f** | Start with the structurally closed plan |
| core/planner/__init__.py | Planner.measured | Evaluated local statements during closure | Structural **f** | Close under CFG and def-use, enforce statement limits, log failed obligations |
| core/planner/__init__.py | Planner.retry | Reran local evaluation after expansion | Structural **f** | Rebuild cuts and close under the statement limits |
| core/planner/__init__.py | Planner.measure | Recorded sampled local differences | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | Planner.weak_region | Selected a region by trial failure | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | Planner.repair | Kept growth on sample agreement | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | Planner.holder | Located the region to resample | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | Planner.fall_back | Retried plans until samples agreed | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | visible | Formatted trial inputs and observations | Deleted | None |
| core/planner/__init__.py | Planner.divide | Proposed cut pairs | Structural **f** | Check joint types and aligned blocks. Retry another order after structural rejection |
| core/planner/__init__.py | Planner.cut | Evaluated a split plan | Structural **f** | Rebuild the plan and require all new statements |
| core/planner/__init__.py | Planner.settle | Expanded around observed differences | Structural **f** | Follow SSA producers and consumers. Recheck the wider obligation and keep local scope until composition |
| core/planner/__init__.py | Planner.readers | Found consumers to include | Structural **f** | Require a def-use edge from a region output |
| core/planner/__init__.py | Planner.writers | Found producers to include | Structural **f** | Follow input definitions back to the context |
| core/planner/__init__.py | Planner.chain | Computed a possible expansion | Structural **f** | Recheck the resulting statement and coverage |
| core/planner/__init__.py | Planner.wider | Collected neighboring pairs | Structural **f** | Release matching claims and close again |
| core/closure/__init__.py | close | Closed changed regions | Structural **f** | Def-use closure, control edges and ownership checked by binding.check_function and check_binding |
| core/closure/__init__.py | project | Projected a local DAG | Structural **f** | Check every reference and output in check_binding |
| core/closure/__init__.py | definition_path | Followed producer definitions | Structural **f** | Bind the complete local DAG |
| core/closure/__init__.py | live_roots | Marked observable roots | Structural **f** | Check every live return and control dependency |
| core/closure/__init__.py | own_nodes | Assigned changed instructions | Structural **f** | Check complete ownership and frame coverage |
| core/graph/model.py | check_dominance | Identified control and loop duties | Structural **f,e** | Check each edge transfer, initialization, preservation, progress, exit and frame in the bound program theorem |
| core/graph/relate.py | Correspondence | Identified control and loop duties | Structural **f,e** | Check each edge transfer, initialization, preservation, progress, exit and frame in the bound program theorem |
| core/graph/loopdoc.py | loop_records | Identified control and loop duties | Structural **f,e** | Check each edge transfer, initialization, preservation, progress, exit and frame in the bound program theorem |
| core/graph/loopdoc.py | obligations | Identified control and loop duties | Structural **f,e** | Check each edge transfer, initialization, preservation, progress, exit and frame in the bound program theorem |
| core/effects/__init__.py | backward | Calculated live effects | Structural **f**, transfer **d** | Backward write transfer and observed roots rechecked in binding and composition |
| core/effects/__init__.py | demand | Calculated live effects | Structural **f**, transfer **d** | Backward write transfer and observed roots rechecked in binding and composition |
| core/effects/__init__.py | observed_entries | Calculated live effects | Structural **f**, transfer **d** | Backward write transfer and observed roots rechecked in binding and composition |
| core/statement/__init__.py | build | Constructed local goals | Structural **f** | Reconstruct typed outputs and direction in check_binding, check rewrite.Valid in Lean |
| core/statement/__init__.py | complement | Constructed local goals | Structural **f** | Reconstruct typed outputs and direction in check_binding, check rewrite.Valid in Lean |
| core/statement/__init__.py | render | Constructed local goals | Structural **f** | Reconstruct typed outputs and direction in check_binding, check rewrite.Valid in Lean |
| core/discovery/__init__.py | discover | Consulted banks | Structural **f** | Relations remain open until their proofs succeed |
| core/discovery/__init__.py | veto | Rejected a relation on data disagreement | Deleted | None |

## Joined discovery and search

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| core/discovery/relfind.py | discover | Used executions to propose relations | Symbolic **b,d,e** | Prove initialization, transfer and exit for the proposed relation |
| core/discovery/autoalign.py | solve | Ranked alignments using traces | Structural **f** | Each route must close the corresponding relational obligations |
| integration/region_choice.py | entry_states | Enumerated entry values | Deleted | Use symbolic input variables |
| integration/region_choice.py | sampled | Generated choice assignments | Deleted | Quantify over all permitted source choices |
| integration/region_choice.py | find_refutation | Tried choice executions | region_cycle.refute_choices **b,c** | Check the selected target against every source behavior in the original choice programs |
| integration/region_plan.py | Logic.operation | Ran an interpreter on constant operands | Symbolic **b** | The program composition must prove the selected rule and all shared uses |
| integration/region_float_search.py | find_refutation | Tried FP bit patterns | refute_constants **b,c** | Check FP observations, flags and allowed source choices in the original programs |
| integration/region_cycle.py | find | Guessed a repeated state from a trace | refute **b,e** | Check a reachable cycle and its preservation. A timeout gives no behavior |
| integration/region_cycle.py | witness | Guessed a repeated state from a trace | refute **b,e** | Check a reachable cycle and its preservation. A timeout gives no behavior |
| integration/region_memory_search.py | entries | Generated register and memory states | Deleted | Solve register, address, permission and byte constraints jointly |
| integration/region_memory_search.py | refutation | Tried concrete memory witnesses | symbolic_memory.refute and refutation **b,c** | region_memory.check_refutation checks the complete memory witness and endings |
| integration/region_pointer.py | require_each_place.evaluate | Transferred abstract addresses | transfer **d** | Track possible dependence on placement. layout_constraints restricts proposals and Lean checks the original claim |

## Rewrites and worker

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| integration/proof.py | trials | Tried fixed values and guard neighbors | Deleted | None |
| integration/proof.py | sampled | Tried assignments including nine i1 pairs | Deleted | None |
| integration/proof.py | direct | Tested values before proof | Rules **a,g** | Registry membership, direct lemmas, closed reduction or complete Boolean and poison cases in proof_source |
| integration/proof.py | binary_boolean | Selected two-input i1 rules for trials | Complete split **g** | Lean checks all bit and poison cases |
| integration/proof.py | local_step | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | refine_expr | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | congruence_steps | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | bit_equality | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | specialized_step | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | known_and | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | guarded_xor | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | masked_input | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | transfer_step | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | consequences | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | search | Batched direct and specialized proofs | Rules **a** | Specialization must reproduce the registry theorem and discharge the original premises |
| integration/proof.py | specialization_query | Batched direct and specialized proofs | Rules **a** | Specialization must reproduce the registry theorem and discharge the original premises |
| integration/proof.py | specialize | Batched direct and specialized proofs | Rules **a** | Specialization must reproduce the registry theorem and discharge the original premises |
| integration/proof.py | candidates | Selected between proof and trial witness | Rules **a**, symbolic **b,c** | On model rejection continue with independent tactics |
| integration/proof.py | model_witness | Replaces the trial witness path | Symbolic **b,c** | observe checks the guard and outputs once. Lean checks Assignment.refute and the observation equality |
| integration/proof.py | tactics | Generated proof scripts | Rules **a,c,g** | WordSym soundness, family theorems, bit-vector decisions or exhaustive poison and value splits under rewrite.Valid |
| integration/proof.py | family_tactics | Generated proof scripts | Rules **a,c,g** | WordSym soundness, family theorems, bit-vector decisions or exhaustive poison and value splits under rewrite.Valid |
| integration/proof.py | enumerate_theorem | Generated proof scripts | Rules **a,c,g** | WordSym soundness, family theorems, bit-vector decisions or exhaustive poison and value splits under rewrite.Valid |
| integration/proof.py | prove_batch | Accepted or rejected proof attempts | Kernel check | Rejected witnesses leave other tactics available. Audit theorem axioms before issuing evidence |
| integration/proof.py | certify | Accepted or rejected proof attempts | Kernel check | Rejected witnesses leave other tactics available. Audit theorem axioms before issuing evidence |
| integration/proof.py | nan_choice | Checked witness restrictions | conversion_inputs and observe check one witness | Check NaN ambiguity and scalable splat consistency. Replay recomputes observations |
| integration/proof.py | lane_witness | Projected a scalable witness | Explicit assignment only | Require splat consistency and recheck the scalar observation |
| integration/frozen.py | search | Derived freeze mappings and split witnesses | Rules **a,f** | Source sharing and live-in preservation checked by the Freeze theorems. Decoding uses only the structural predicate |
| integration/frozen.py | projectable | New decoder predicate | Replay only | Validate the freeze mapping without running search |
| integration/mir.py | sample | Encoded a binding | encode_inputs | Validate names, widths and masks without execution |
| integration/mir.py | evaluate | Submitted trial batches | Explicit assignment only | eval accepts one bound row per item |
| integration/mir.py | evaluate_inputs | Evaluated CLI bindings | Explicit assignment only | Encode lanes from the parsed input file |
| GMIR/Worker.lean | Sample | Represented one input | Binding | One explicit value and masks or poison |
| GMIR/Worker.lean | sample | Decoded an input | decodeBinding | Validate width and mask consistency |
| GMIR/Worker.lean | evalBatch | Evaluated lists of assignments | Deleted | eval requires a purpose and one row |
| GMIR/Worker.lean | resultOf | Searched inputs on a registry miss | Rule **a** | Exact theorem lookup or unknown. validate decodes only |
| GMIR/Worker.lean | verifyBatch | Searched inputs on a registry miss | Rule **a** | Exact theorem lookup or unknown. validate decodes only |
| GMIR/Worker.lean | query | Tried values for mask implications | Decision **c** | Exact cube inclusion. A missing required one fails in the least model, and any unconstrained required zero may be set. No rewrite verdict |
| GMIR/Worker.lean | checkWitness | Replaces the witness loop | Explicit regression witness only | Check the guard and failed refinement for one binding |
| GMIR/Worker.lean | replay | Checked the recorded witness | Replay only | Require the same DAG, witness and exact certificate |
| integration/worker.py | exchange | Sent batches of assignments | Explicit requests only | Protocol 2 rejects an unbound eval item |
| integration/worker.py | issue | Sent assignments to the registry | Registry or single witness | Separate verifyBatch and checkWitness requests |
| integration/worker.py | replay | Checked the recorded witness | Replay only | Require the same DAG, witness and exact certificate |
| integration/worker.py | check_refutations | Checked candidate output differences | Replay only | Lean checks the declared output for the given assignment |
| integration/region_replay.py | strict | Rebuilt evidence | Replay only | Reconstruct the original contract, direction and statement. Check recorded proofs and witnesses without solver calls |
| integration/region_replay.py | prepare_statement | Rebuilt evidence | Replay only | Reconstruct the original contract, direction and statement. Check recorded proofs and witnesses without solver calls |
| integration/proof.py | decode_certificate | Rebuilt evidence | Replay only | Reconstruct the original contract, direction and statement. Check recorded proofs and witnesses without solver calls |
| integration/proof.py | replay_many | Rebuilt evidence | Replay only | Reconstruct the original contract, direction and statement. Check recorded proofs and witnesses without solver calls |

## Entry points and version boundaries

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| integration/cli.py | dispatch | Ran eval on input files | Explicit assignment only | Bind the parsed file to user-eval |
| integration/mir.py | read_rewrite | Sent an empty evaluation for type checking | Structural **f** | validate only decodes the rule |
| core/exec/__init__.py | run | Executed each trial | Explicit assignment only | Require the canonical root input |
| core/exec/__init__.py | insert | Updated partial writes | Explicit execution only | Require the active executor scope |
| integration/region_partial.py | follow | Traced execution for the partial-operation check | Witness only | Check the entry against the active binding |
| integration/region_semantics.py | function | Built concrete instruction evaluators | Explicit execution only | Require a scope at application |
| integration/region_semantics.py | traps | Tested immediate undefined behavior | Explicit execution only | Require a scope at application |
| integration/family.py | Operation.run | Ran an operation on concrete operands | Explicit execution only | Require a scope before evaluating operands |
| core/evidence.py | budget | Set a differential input count | Field deleted | Validate Budget/v2 |
| core/check.py | prepare | Loaded the previous budget and refutation | Replay only | Require Budget/v2 and the recorded manifest binding |
| core/store/__init__.py | ProofCache | Indexed by checker dependencies | Replay only on hit | Add a v2 namespace and recheck the certificate |
| integration/dependencies.py | search_digest | Identified discovery sources | Version 3 | Digest the symbolic engines alongside other search sources |
| integration/library_cache.py | identity | Identified compiled library checks | Format 4 | Reuse a successful check of matching content |

Budget/v2, Timing/v2 and AttemptLog/v2 reject the former shapes. SampleBank/v1
is removed. Old reports remain historical data. Strict replay validates the
budget version and checker dependencies. ProofCache uses a v2 directory,
the library cache uses format 4 and the search digest includes version 3.
A cache hit still requires certificate replay.

## Evaluation and replay

Protocol 2 has separate validate, verifyBatch, eval and checkWitness requests.
The registry path does no evaluation on a miss. A closed statement has just
one empty assignment. Boolean proofs use Lean case analysis.

worker.evaluate_for binds canonical input bytes and emits gmir.evaluate.
A scope requires a parsed CLI input (user-eval), a model or the unique empty
assignment (check-model), or a decoded witness (replay-witness). Each eval item carries
its purpose and one row. Encoded lanes share the same original input.
Scope exit clears the binding even on rejection.

proof.decode_certificate reconstructs the statement and the recorded
observation. Adapter.recorded_refutation checks the manifest digest before
binding the recorded entry. Both replay paths check the original claim.
No replay invokes a solver. Independent proof paths remain open if a query
is unsupported, reaches a limit or returns no confirmed witness.

Composition runs first. A successful function proof ends the search.
`TOOL_ERROR` reports a conflict only when both checks ran and returned
incompatible evidence. Realignment can change a path query. It reuses
the full-function query for the same programs and contract.

## Complete domains in semantic tests

The locations below refer to cc0fd0c. Paths are relative to tests/ unless
shown otherwise. Duplicate entries for different stages refer to the same
check. A Lean result concerns the indicated semantics. A proof about those
semantics does not establish agreement with a Python interpreter, a host
library or the MIR importer. A regression example cannot establish coverage.

Run `lake env lean tests/CompleteDomains.lean` for the named arithmetic
theorems and `python3.13 -B -m unittest discover -s tests -p test_generic.py`
for the generated kernel proofs. `complete_domain.complete` asks Lean to
prove membership in the actual list of tuples for every combination of
finite indices. A separate last index represents poison when requested.

| Former check | Complete result or remaining gap |
|---|---|
| test_region_convert.py 148, 151, 155, 158 | Complete for f16 and bf16 at integer widths 8 and 32. The Lean results cover all those inputs. The old importer and independent Python conversion comparison is no longer exhaustive. `conversion` and `classified_all` cover every f16 and widened bf16 input, both signednesses and every integer width. They characterize truncation, poison and saturation. `bfloatDecode` preserves the sign, class and magnitude under widening. |
| test_arith_sites.py 120, 123 and test_region_arith.py 79 | Complete for half sqrt and for the two 16-bit formats in the region test. The separate bfloat host test covered the positive half and four other patterns. Lost the exhaustive Python and host result comparison. `squareRoot` gives the invalid cases, signed zeros, infinities and the rounding argument for every 16-bit pattern. `rootProxy_order` proves comparison and equality at every rounding threshold by squaring. |
| test_arith_sites.py 142, 148 and test_float_inventory.py 308 | Complete for bfloat classification under widening and for all 16 predicates per selected pair. The pairs themselves were partial. Lost the exhaustive Python widening comparison and predicate sweep. `classBit_half` and `bfloatDecode` cover all input classes. |
| test_float_sites.py 81, 323 | Complete for the host value of every finite half and bfloat. Partial for canonicalization (three NaNs, selectors 0 through 15, two environments). Neither Python comparison is exhaustive now. |
| float_model.py 370, test_arith_sites.py 335 and test_float_inventory.py 266 | Partial for formats, masks, operands and mantissas. |
| test_divisions.py 52 | Complete at widths 1 through 5 including poison. Lost the three-way Python, executor and Lean comparison. `GenericIntegers.test_division` checks signed and unsigned quotient and remainder against integer arithmetic for every defined pair at widths 1 through 5 by kernel reduction. RegionDivisions.lean handles trapping and exactness rules. |
| test_bcore_semantics.py 141, 153, 166, 174, 194, 201 and test_fixed_point.py 102, 548 | Complete for floor and ceiling through width 5, condition and poison tables through width 4, and the five-bit fixed-point cases. Lost the independent Python tables including the four-bit wrong variants. `fixed`, `fixedZero` and `fixedRuns` cover every width, scale, operation and edge policy. They characterize the rounding choices by error below one unit, saturation, zero divisors and execution. `FixOp.value_left`, `value_right`, `value_choice` and `runs_one` handle poison. |
| test_fixed_point.py 454, 460 | Complete for the enumerated four- and five-bit forms, at every legal scale. Lost the iff comparison of the inferred bounds with every defined quotient of plain, masked, extended and constant operands. |
| test_bcore_semantics.py 222 and test_fields.py 140, 154 | Complete for register fields at value widths 1 through 4 and index widths 1 through 3 including poison, and the small forms through width 4. The wider cases and fixed data for invalid fields were partial. Lost the Python comparison, including every small insert and extract form. `registerField` proves the range condition and every selected or extended bit for arbitrary widths. `dynamicField_source`, `dynamicField_offset` and `dynamicField_size` cover poison. `fields` checks each byte and legal three-bit slice. |
| test_bits.py 86, 97 | Complete on the small shapes with every operand at most six bits and on unary byte shapes. Wider multi-input tables were partial. Lost the interpreter comparison for the remaining shapes including permutations, averages and saturating operations. `counts` and `truncations` cover all bytes for the six counts and three saturating truncations to four bits. |
| test_multi_result.py 230, 312 | Complete on defined inputs through width 4 and on the rendered projections including poison through width 3. Wider inputs were partial. Lost the exhaustive rendered-expression and executor comparisons. `overflowPairs`, `divisionPairs` and `GenericIntegers.test_carry` cover both projections on defined inputs through width 4, including both carries. `Overflow.poison` covers both operands at every width. |
| test_flags.py 303 and test_shifts.py 64 | Complete with poison for legal flag forms with output widths 1 through 3 and inputs through width 4. Mixed shifts covered value widths 1 through 4 and amount widths 1 through 3. Lost exhaustive agreement with the Python evaluator and renderer. `GMIR/Flags.lean` proves the integer conditions of all listed flags at arbitrary legal widths. `tests/RegionShifts.lean` proves all three shift values, both no-wrap conditions, both exactness conditions, poison propagation and out-of-range amounts for independent widths. `overflowPairs` checks the two arithmetic flags through width 4. |
| test_region_choice.py 207, 417 | Complete on the low-width entries. The extension to 32 bits was partial. `entries` uses the kernel-certified full product including poison. The structural truncation check does not prove importer equivalence at 32 bits. |
| test_choices.py 26–29 | Complete for all bytes and shared high bytes. ChoiceProbe.lean instantiates `sharedXor`, `sharedSwap` and `badFill` for all bytes and quantifies over the shared fill. |
| test_integer_flows.py 302, 307 and test_scalar_domains.py 175, 266, 267, 389 | Complete for all 256 source choices per specified flow and all tuples in the scalar complete profile (including four-bit binary, unary byte and 16-bit byte swap). Wider boundary profiles were partial. Lost the independent Python comparison of those outputs and shared choices. |
| test_scalar_pairs.py 330, 331 | Complete for all 256 high parts for each supplied low part. Lost the explicit Python sets. The reference now represents the same sets by free-bit masks. |
| test_history.py 72 | Partial for 64-bit data. The old transport checked the ordered sequence 0 through 255. The batch input interface was removed. |
| test_historical_loads.py 54, 57 and test_memory.py 157 | Complete for the historical byte and for a single free byte per given memory. Two picks and the heaps were partial. Lost exact Python set equality for every one-byte completion. |
| test_loads.py 146, 169 | Complete for the high-bit choices of each given load state. Partial for the states. Lost the independent set of results over all those choices. |
| byte_model.py 227, test_free.py 83, 223, test_memory.py 196, test_stores.py 196 and test_objects.py 52 | Partial for addresses, contents, frames and permissions. |
| test_fact_directions.py 82 and test_facts.py 52 | Complete for four-bit tuples including poison in both directions. The byte sweep used selected second operands. Lost the exhaustive comparison of the decoded refinement with the Python premise, trap and value rules. |
| test_fact_implication.py 43 | Complete for disjoint mask pairs at widths (2,2), (2,1), (1,2) on the listed predicates. `status_property` now checks vacuity, nonvacuous implication or its failure over these domains in Lean. The Python evaluator still checks refuting models but no longer enumerates every mask. |
| test_range_facts.py 289 and test_ranges.py 50, 62, 79, 169 | Complete for the 16 register offsets per fixed fixture and the three-bit operand pairs on each listed interval, branch predicate and fixed-point scale. The 160 generated cases were partial. Lost exhaustive comparison of inferred bounds and the decision to admit a box. |
| test_region_alignment.py 156 and region-core/tests/test_fuzz.py 21 | Partial for graphs and alignments. |
| region-core/tests/test_relfind.py 322 | Partial. The old test constrained one returned witness. |
