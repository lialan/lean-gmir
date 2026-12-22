# The behavioral refinement contract (C02)

This is the authoritative definition of GMIR translation validation. The
definition is `BehaviorRefines` in
[Behavior.lean](../../region-core/lean/RegionCore/Behavior.lean).
`GMIR.Program.Refines` in [Program.lean](../../GMIR/Program.lean) is this
definition on two GMIR programs, so the function theorem that the pipeline
renders states the contract. Evidence names it `behavioral_refinement`.

| Item | Revision |
| --- | --- |
| lean-gmir base | `a704fd0c63369949e9a23ded543e273e39407c59` |
| LLVM model pin | `37a1706d0eac1774701a0a44d9fb4fa542f56fde` (`HEADER` in `integration/worker.py`) |
| Lean | 4.37.0 |

## Scope

The contract is about one execution context. The nondeterminism in it is the choice of a
value: `undef`, `freeze` and unspecified bits. It is not the choice of a scheduler between
several agents, and a verdict makes no claim about a concurrent environment.
[Verification scope](../verification-scope.md) has the boundary of Phases 2.6 to 2.9.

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
  from an instruction that traps or a branch on poison. The order of definitions
  is a condition of the graph check, not of `Program`: see
  [Order of definitions](#order-of-definitions).
- **Register numbers** are not observable. A return shows a physical location by
  its name (`place`) and a virtual register only by its position in the list of
  observed values. `Program.Refines.rename` proves that the numbers of the
  target do not change the result.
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
| Region composition | `TargetSim.behaviorRefines` for nondeterministic machines, `behaviorRefines_of_lockstep` for deterministic ones, `Program.refines_of_blocks` for GMIR blocks, `Program.Refines.relabel` for block order, `Program.Refines.rename` for register numbers |
| Acceptance | `Program.refines_of_blocks`, `Judgment.sound` |
| Refutation | `not_refines_iff` (sound, and complete if the target set is not empty), `not_behaviorRefines_of_return`, `not_behaviorRefines_of_divergence`, `Program.not_refines_of_refutes`, `Program.not_total_of_refutes`, `Judgment.refutes` |
| Divergence evidence | `Program.diverges_of_cycles`, `Program.fate_sound` |
| Local statements | `Rule.valid_iff`: a region claim is the contract for two machines that return all outputs of the rule in one step |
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
| `Program.refines_of_blocks`, `Program.Refines.relabel` | Same statements, proved again for the stronger definition |
| `Program.refutes`, `Program.not_refines_of_refutes`, `Program.not_total_of_refutes` | Two step limits became two `Ending` values, so one check covers a wrong result, UB and divergence |
| `Rule.Valid` | Unchanged. `Rule.valid_iff` connects it to the contract |
| `Program` | Same blocks, with the new field `closed`. Before this change a missing block was UB, so an invalid source refined to each target. The renderer writes `by decide +kernel` for the field, so the kernel checks each rendered program |
| `GMIR.Refines`, `ObsRefines` | Reused as the observation relation |
| `Freeze.Valid` | Already has the correct order: the source choice follows the target choice. It is the model of local statements only. [choices.md](choices.md#local-statements) has the theorems that connect it to `ChoiceProgram`, and the definitions that it refuses |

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
mathematical. [Production](#production) lists what the commands report.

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
lake env lean tests/RegionRename.lean
```

## Production

Each command that compares two functions uses `Batch` in `integration/regions.py`,
so there is one acceptance rule. Strict replay applies it again:

| Verdict | Evidence that the kernel checks |
| --- | --- |
| `PROVED` | `Program.Refines old new`, from the local certificates and one step lemma for each step |
| `REFUTED` | `¬ Program.Refines old new`, from one entry state and one ending for each side |

With `--total` the statement is `Program.Total` or its negation.

### One proposition for each pair

The programs of a claim are `Program(graph)` for each side in
`region_program.py`. They depend only on the two bound graphs. A proof, a
refutation and strict replay render the same two programs, and Lean prints them
back. Their digests are in `programs` of `function.json` and `refutation.json`.

The steps of a composed proof number the target by its partners in the source.
`top` goes from these numbers to the numbers of the claim with
`Program.Refines.relabel` and `Program.Refines.rename`. The kernel checks two
conditions: the table is injective and moves no physical location
(`renamingOK`), and the source reads no virtual register before it writes it
(`Program.readsOK`). `check_needed` in
[RegionRename.lean](../../tests/RegionRename.lean) shows why the second one is
necessary.

An earlier version of this stage was unsound here. The proof stated the theorem
for the numbers of the steps, the refutation used the positions, and the return
observation contained the register number. For a pair that returns a virtual
register and has one dead constant in the target, the kernel accepted both.
The `dead_*` pairs are the regression cases, and
`test_replay_rejects_a_refutation_of_a_proved_pair` forges that evidence.

Cost of the two checks for a chain of instructions in one block, one Lean run on a
shared machine:

| Instructions on each side | CPU without, s | CPU with, s | Peak without, GB | Peak with, GB |
| --- | --- | --- | --- | --- |
| 1,009 | 3.7 | 4.7 | 1.8 | 2.0 |
| 10,009 | 34.5 | 45.1 | 2.5 | 5.9 |
| 30,009 | 87.6 | 119.2 | 3.6 | 14.9 |

The table is a tree of shifted intervals (`Shifts`), and its check has one step for
each interval. A changed region moves everything after it by one distance, so the
number of intervals follows the number of changed regions. Stage A2 had one entry for
each register. Each lookup then shifted the complete table, and the chain of 100,009
instructions passed the limit of 600 s for one Lean run. The remaining cost is
`readsOK`, which visits each instruction once. If no register number differs, the
proof has no rename step.

`render` rejects a register number that is not below the number of
instructions of both sides together, before it makes a table. The composer uses
no larger number. Without this limit a forged `composition.json` with one sparse
number could use all memory before the Lean time limit applies.
`test_a_sparse_register_number_is_rejected` forges it.

### Order of definitions

In SSA MIR each definition dominates its uses. The Lean model does not have this
condition: a register that no instruction wrote has its entry value. Thus a
theorem about a program with a wrong order says nothing about the MIR.
`Graph.check_dominance` in RegionCore rejects such a program for the search and
for strict replay. It covers the operands, the values and guards of location
writes, the edge transfers, the branch conditions and the observed values of
each reachable block. A phi in the entry block is also rejected, because the
function start is no predecessor and gives the phi no value. The function gets
`INVALID_INPUT`, and the other functions of the run continue.

An earlier version of this stage did not check the source of a copy to a
physical register. Such a pair could get `PROVED`, or stop the command with a
`KeyError`. A phi in an entry block that is a loop also stopped the command.
`test_replay_rejects_a_use_before_its_definition` makes the evidence of these
versions, and strict replay rejects it. For the wrong order the evidence has a
theorem that Lean accepts. For the phi it has no function claim, because the
loop has no preheader.

### Two machines

The contract compares two functions on one machine (`MACHINE` in
`region_core/contract.py`). If the target records differ or contradict
themselves, no function claim is allowed. This holds for a proof and for a
refutation, with each conclusion. The row has the reason `target-mismatch` or
`contradictory-target`. A refuted local rule stays `REGIONS_REFUTED`, because a
local statement has no machine. Strict replay applies the same rule
(`target_gaps` in `check.py`). Before this change only the proof was blocked.

The features are an ordered list, as in the `target-features` attribute. LLVM
applies them in order: a later `-x` clears `x` and each feature that implies
`x`. So `+flat-global-insts,-flat-address-space` and
`-flat-address-space,+flat-global-insts` select different machines, and the
two orders compare as `different`. Two orders with one effective set also
compare as `different`. This loses a claim but never joins two machines.

The machine is read without a parser of our own. Earlier versions read the
target attributes and the module flags with regular expressions on the
original text. Each version missed a form that LLVM accepts: a group after
`prefalign(16)`, the order of the features, the module flags, an escaped
metadata name (`!llvm.module.\66lags`) and the AArch64 streaming-mode
attributes. So the design now fails closed (`integration/target.py`):

1. The pinned `llvm-as` reads the IR module of the MIR file (the YAML block
   `--- |`), and the pinned `llvm-dis` prints it again. This is the parser that
   `llc` uses for the module of a MIR file. The printed text has one form: names
   and strings have decoded escapes, each function attribute is in a group, and
   each group lists its attributes in one order.
   `integration/ir_tools.sh` builds the two tools from the pinned commit.
2. The machine of a function, `provenance.machine` of its profile, is the
   triple, the data layout, each module flag of `!llvm.module.flags` with each
   metadata node that it names written in place, and the printed function
   header. In the header each attribute group is replaced by its attribute set,
   and each metadata node by its text. Only the function name, the parameter
   names and the `!dbg` attachment are left out: they do not select a machine.
   No attribute is left out, so no list of attribute names is needed.
3. `target` in `region_core/contract.py` compares the complete machine. Any
   difference blocks each function claim with `target-mismatch`.
4. A module that the tools do not accept, a second different module in one
   file, another YAML block form, a missing IR function or missing tools give no
   machine. The function gets `UNSUPPORTED` with the reason `target-unknown: ...`
   and has no contract, so it has no function claim.
5. Generation and strict replay build the profile with the same
   `build_profile`, from the raw snapshot. Replay compares the profile digest
   with the evidence, so a machine that replay reads differently is rejected.

Where LLVM picks one of two values, for example an attribute in the header and
another value in its group, the machine has the value that LLVM picks, as `llc`
does when it reads the same module. `llc` adds `-mcpu` and `-mattr` to the
attributes of each function before it prints a snapshot
(`codegen::setFunctionAttributes`, called from `llcdriver.cpp`), so a printed
function without `target-cpu` was compiled for the default CPU.

`test_two_machines_have_no_function_claim` uses another header form for each
pair. `test_the_order_of_the_features_is_part_of_the_machine` uses the two
orders above on one CPU. `test_function_headers` has the forms that LLVM reads
and those that give `target-unknown`.
`test_the_module_flags_are_part_of_the_machine` compares `gfx900` with xnack
off and on, also with the escaped name of the flag list: no proof, no
refutation, and replay rejects forged claims.
`test_the_streaming_mode_is_part_of_the_machine` adds
`aarch64_pstate_sm_enabled`, `aarch64_pstate_sm_body` or
`aarch64_pstate_sm_compatible` on one side
(`AArch64TargetMachine::getSubtargetImpl` reads them).
`test_a_header_that_the_tools_do_not_accept_has_no_function_claim` gives one
run a header that `llvm-as` rejects, and makes replay read the machine of a
proved and a refuted function as unknown: replay rejects both.

The options `-amdgpu-xnack` and `-amdgpu-sramecc` of `llc` win over the module
flags. A capture whose recorded command (`argv`) has one of them gets the
capture gap `target-override` (`capture_gaps`), so the function gets
`UNKNOWN` with this reason, and replay rejects a function claim.
`test_a_target_override_of_the_command_has_no_function_claim` covers it.

### Untrusted capture

A capture with the trust `pr-modified-format-or-opcodes` supports no function
claim, proved or refuted. The patch can change how a dump reads, so the
snapshots may not show the compiled functions. One rule (`capture_gaps` in
`region_core/contract.py`) decides this for the batch, for `check.py` and for
the run index.

The trust has one source: the recorded sensitive paths (`trust.paths`).
`capture_trust` in `region_core/contract.py` makes the trust record from them,
`region_capture.document` writes only that record, and `check.py` computes it
again from the recorded paths and rejects each capture whose record differs
(`capture.json.trust`). So a capture that records `MIRPrinter.cpp` and states
`local-files` is rejected, with its proof or refutation, and so is an untrusted
capture without a sensitive path. `gmir offline` takes the paths of
`capture.json` and of `patch.diff` together, and refuses an input
`capture.json` whose record does not follow from its paths. Such a function gets
`UNKNOWN` with the trust as its reason, and its evidence has no
`function.json` or `refutation.json`.
`test_an_untrusted_capture_has_no_function_claim` runs `gmir offline` without
`patch.diff` and replays the result, and replay rejects a forged claim.
`test_the_trust_of_a_capture_follows_from_its_paths` covers the records that
disagree, and `test_untrusted_capture_cannot_decide` in `test_pipeline.py` the
sensitive patch.

`patch_files` in `region_capture.py` reads the paths of `patch.diff` from each
file header, with the prefixes `a/` and `b/`, with another prefix
(`--src-prefix`, `diff.mnemonicPrefix`) or with none (`--no-prefix`,
`diff.noprefix`). It counts the lines of each hunk, so the content of a file
is not read as a header. A patch that it cannot follow completely, for example
a combined diff, a submodule change, colored output or a truncated hunk, gives
the entry `contract.UNREADABLE_PATCH` in `trust.paths`. This entry counts as a
sensitive path, so the capture is untrusted and replay derives the same trust.
`test_patch_paths` covers the forms that `git` writes, and
`test_the_prefix_of_a_patch_does_not_change_the_trust` runs `gmir offline` and
strict replay with them.

The manifest repeats the trust as `trust.capture`. `check_manifest` in
`check.py` requires that it equals the trust of `capture.json`, so a reader of
the manifest and the replay rule see one trust. A change of one side is
rejected (`manifest.trust.capture`), also below a run index whose digest binds
the changed manifest. `test_the_manifest_and_the_capture_state_one_trust`
covers both sides.

### Evidence for a refutation

`refutation.json` has the entry state and `ends`, one `Ending` for each side.
The contract gives the type of each input. An input can be a register that only
the return reads, for example if one path writes it and another path keeps its
entry value (the `kept_*` pairs). Replay rejects an input that the contract
does not have.

| `kind` | Evidence | Check |
| --- | --- | --- |
| `returns`, `undefined` | `fuel`, a step limit | The run ends in this way within the limit |
| `diverges` | `lead`, `period` and `keep` | After `lead` steps, `period` more steps lead back to the same block, with the same values in the registers `keep` |

`keep` must control each branch and each possible trap in the cycle
(`Block.sliceOK`). Another register, such as an accumulator, can change in each
pass. `region_cycle.py` proposes the cycle and is not trusted. A run that uses
all its steps has no ending, so it gives no refutation.

A refutation whose source diverges has the assumption
`source-divergence-is-defined` in the report and in the replay answer. It does
not apply to a `mustprogress` function.

### Library audit

Each certificate and each function claim uses the compiled library. Strict
replay runs `leanchecker` on it once, before the first of them, also if the
evidence has a function claim and no local certificate. One run checks the
libraries `GMIR` and `RegionCore` (`LIBRARIES` in `integration/worker.py`):
`GMIR.Program` imports the behavior semantics from `RegionCore`, and
`leanchecker` checks only the module prefixes that it gets. `test_each_function_claim_has_a_library_audit`
records the modules of the run and fails if one is missing. If this check fails,
replay rejects the evidence. `rechecked` lists `certificates` and `library` only
if replay checked them. `libraryChecks` counts the checks of one replay, also
when one process replays more than once, one after the other. The number is defined
for one replay at a time: replays in parallel threads of one process share the
counter. `gmir replay` makes one replay in each process, so its number is exact. No
verdict and no acceptance depends on this number.

### Identity

The conclusion is part of `contract.json`. Its digest is in the manifest, the
proof, the refutation, the composition and the semantic key. The retired label
`source_returns_implies_target_returns` is not in the schemas, so replay rejects
evidence that has it. The checker digest covers the Lean files, the schemas and
the renderer. It is in each certificate key and in each key of the `.olean`
cache, so no cached result of the earlier definition is used.

### Cases through the commands

[refinement_cases.py](../../tests/refinement_cases.py) has the MIR pairs.
[test_refinement.py](../../tests/test_refinement.py) runs them with `gmir diff`
in three modes, replays each output and forges the evidence. It also compares
each verdict with a second interpreter that uses no pipeline code.

#### What A2 can test for sets of several results

GMIR programs are deterministic in this model, until package C gives them
choices. `G_IMPLICIT_DEF` is `UNSUPPORTED` until then. Thus the two levels test
different things:

| Level | Sets of results | What it detects |
| --- | --- | --- |
| Commands, on MIR | One result for each entry state. Poison in an output permits each value of it | Exchanged sides, a relation that needs only one correct output, ignored target UB or divergence, ignored source divergence, source UB as a value, poison as UB (`test_the_cases_detect_a_wrong_relation`). Outputs that are compared over all inputs in place of one entry state (`test_the_outputs_are_compared_for_one_entry_state`) |
| Lean, on `SetRefines ObsRefines` | All pairs of nonempty subsets of seven two-output results | Also the order of the quantifiers for a set of several results, and lost correlation, as in {(0,0), (1,1)} against {(0,1)} (`JointOutputs` in `test_behavior.py`) |

The commands cannot detect the last two mistakes. For one entry state, a
deterministic source permits each combination of the values that its outputs
permit, so the joint relation and the relation for each output alone agree.
`refines_is` in [RegionSets.lean](../../tests/RegionSets.lean) proves that
`Program.Refines` is the relation of the second row on the behavior sets of the
two programs. A production case with a real choice set (C16, C19) belongs to
package C.

| Case | Pair | Verdict | Endings (source, target) |
| --- | --- | --- | --- |
| A01 | `a01_narrowing` | `PROVED` | |
| A02 | `a02_expansion` | `REFUTED` | returns, returns |
| A03 | `a03_identical`, `a03_identical_back` | `PROVED` | |
| A04 | `a04_disjoint`, `a04_disjoint_back` | `REFUTED` | returns, returns |
| A05 | `a05_correlated` | `REFUTED` | returns, returns |
| A05 | `a05_joint_narrowing`: the source permits (any value, x & 1) | `PROVED` | |
| A05 | `a05_joint_expansion`: the second output is wrong | `REFUTED` | returns, returns |
| One proposition | `dead_proved`, `dead_proved_back`, `dead_changed`, `dead_physical` | `PROVED` | |
| One proposition | `dead_refuted` | `REFUTED` | returns, returns |
| No local certificate | `dead_constant` | `PROVED` | |
| Input that only the return reads | `kept_proved` | `PROVED` | |
| Input that only the return reads | `kept_refuted` | `REFUTED` | returns, returns |
| Input that only the return reads | `kept_undefined` (A06), `kept_diverges` (A07) | `REFUTED` | returns, undefined or diverges |
| A06 | `a06_division`, `a06_branch` | `REFUTED` | returns, undefined |
| A07 | `a07_diverges` | `REFUTED` | returns, diverges |
| A07 | `a07_removed` | `REFUTED`, with the assumption | diverges, returns |
| A08 | `a08_undefined` | `REFUTED` | returns, undefined |
| A08 | `a08_forever` | `REFUTED` | returns, diverges |
| A09 | `a09_source_ub`, `a09_dead_poison`, `a09_dead_poison_back` | `PROVED` | |
| A09 | `a09_poison_is_not_ub` | `REFUTED` | returns, undefined |
| A09 | `a09_any_result` | `REGIONS_REFUTED`: no function result | |
| A10 | The existing suites, with the changes below | | |
| Resource limit | `open_slow` | `REGIONS_REFUTED`: no function result | |
| Unsupported | `open_choice` | `UNSUPPORTED` | |
| Invalid input | `invalid_block`, `invalid_order`, `invalid_order_in_block`, `invalid_order_in_target`, `invalid_entry_phi`, `invalid_path` | `INVALID_INPUT` | |

`a09_any_result` is a valid refinement that the pipeline cannot prove: the
source has UB on each input, and the changed region is wrong as a local rule.
The local status is not a function verdict.

### Changed verdicts

| Pair | Before | Now | Reason |
| --- | --- | --- | --- |
| Loop mutant E (`test_region_loop_mutants.py`) | `REGIONS_REFUTED` | `REFUTED` | The kernel proves that the target diverges |
| `F6_trap_moved_up` (`test_region_lean_binding.py`) | `UNSUPPORTED` | `REFUTED` | The sampling now knows that a division traps, so it finds the entry state |
| Dead code or order is the only difference | `UNKNOWN`, `no changed region` | `PROVED` | The composition does not need a changed region. Lean checks each step |
| The source has a division that no instruction reads | `UNSUPPORTED`, `may-trap` | `PROVED` if the rest is proved | Source UB allows each target. `InstsSim.oldOnly` proves the step |
| The return reads a virtual register that a changed region defines | `REGIONS_PROVED` | `PROVED` | The register number is not part of the observation |
| The two snapshots name different machines, and an entry state separates the functions | `REFUTED` | `UNSUPPORTED` or `REGIONS_REFUTED` | The contract needs one machine |
| A jump to a missing block, or a duplicate block | `UNSUPPORTED` | `INVALID_INPUT` | The contract has no meaning for such a program |
| An operand that is read before its definition, or not defined on each path | `UNSUPPORTED` | `INVALID_INPUT` | Same |
| A phi in the entry block | An internal error that stopped the run, or `UNSUPPORTED` | `INVALID_INPUT` | Same |
| A counterexample with an input that only the return reads | `UNKNOWN` | `REFUTED` | The contract gives the type of the input |
| A function header with text after the attribute group, such as `!dbg` | `UNSUPPORTED`, `missing field target-cpu`, or a record without a CPU | The result for the machine that the header names | The pinned `llvm-as` reads the header |
| A module that the pinned `llvm-as` does not accept, or no IR module | `UNSUPPORTED`, `missing field target-cpu`, or a record from the text | `UNSUPPORTED`, `target-unknown: ...` | No machine without the LLVM parser |
| Two snapshots that differ in a module flag or a function attribute that no list named, such as an escaped flag list name or `aarch64_pstate_sm_enabled` | `PROVED` or `REFUTED` | `UNSUPPORTED` or `REGIONS_REFUTED`, `target-mismatch` | The complete printed machine is compared |
| A copy to a physical register with such an operand | `PROVED`, another result or an internal error | `INVALID_INPUT` | Same. The check did not cover this read |

No valid pair of these suites lost a `PROVED` verdict.

**Corpus.** The 81 recorded AMDGPU combiner pairs (771 functions, default
conclusion) ran again and were compared with the accepted Phase 2.5 run on the
same inputs. All 80 `PROVED` and 10 `REFUTED` functions keep their verdict. Two
functions changed, both from `UNKNOWN` (`no changed region`) to `PROVED`:
`negative_and_test_incorrect_types` and `negative_or_test_incorrect_types` in
`combine-binop-s64-with-s32-mask`. No other status or reason changed. The run
did not replay the 81 outputs. It was before the check of the definition order
covered writes and entry phis. That check rejects none of the 1,536 graphs that
the reader builds from the corpus, so it changes none of these verdicts. The
run was also before the machine came from the pinned LLVM tools. Of the 683
recorded MIR files, 162 have an IR module, and the pinned `llvm-as` accepts each
of them. For each of their 1,538 functions that had a CPU and feature record,
the tools give the same record. They also read two more functions on each side
of `regbankcombiner-d16-load-debugloc`. Their reason changes from `missing field
target-cpu` to `no observable output`, and they stay `UNSUPPORTED`. The other
521 files have no IR module. Their functions had no record and stay
`UNSUPPORTED`, now with the reason `target-unknown: no embedded IR module`.
The comparison called `target.describe` and the `subtargets` reader of the
stage base on each file.

```sh
python3 -B -S -m unittest discover -s tests -p test_refinement.py -v
# The corpus has one directory for each before.mir and after.mir pair.
python3 docs/phase25/measure.py <new-output> <corpus>
```

## Open for later packages

1. **Nondeterministic GMIR programs.** The program model is deterministic.
   Package C must give it choices through `NMachine`.
2. **Division inside an expression.** `Expr.traps` examines only the top
   operation of an instruction. The renderer writes one opcode for each
   instruction, and an operand is a register or a literal (`lean_atom`). The one
   other division is the remainder in the condition of `exact`. It traps only if
   the instruction does (`exact_hides_no_trap`). Thus a rendered program is not
   affected. Lean does not reject a program written by hand that hides a trap in
   an operand, and strict replay does not accept such a program.
3. **Divisions in a changed region of the target.** Closed by I04:
   [Division and remainder](divisions.md).

Phase 2.5 has open items in [its record](../phase25/acceptance.md#open-items).
None blocks the contract. For the function claims of `gmir diff`,
`test_refinement.py` adds forgeries of the new evidence (U05, U07). The
[acceptance record](acceptance.md#open-items-of-phase-25) has the present state of
each item.
