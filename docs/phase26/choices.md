# Nondeterministic values

This document gives the semantics of undefined values, `G_FREEZE` and `G_ANYEXT`
in the GMIR program model. The definitions are in
[Choice.lean](../../GMIR/Choice.lean). The import and the executor are in
[region_choice.py](../../integration/region_choice.py).

**Status.** `gmir diff` and strict replay use this model. A proof is possible for
unchanged choice sites and for changed regions that contain sites. A refutation is
possible if the source choices are few enough to examine. See
[Production](#production) for the limits.

## Model

A `ChoiceProgram` is a `Program` in which an instruction can be a choice site.

| Site | MIR | Result |
| --- | --- | --- |
| `pick w d` | `G_IMPLICIT_DEF`, an `undef` operand, one use of an `IMPLICIT_DEF` register | any defined value |
| `freeze w d s` | `G_FREEZE` | the operand, or any defined value if the operand is poison |
| `anyext v w d s` | `G_ANYEXT` | the operand in the low `v` bits and any high bits, or poison if the operand is poison |
| `use w d s f` | one use of a register that has no value on some paths | any defined value if the flag `f` is 1, or the register `s` |

- A site makes one choice each time that it executes, and writes it to a
  register. All later reads get the same value, in each block and each region.
- Two sites are independent. Two executions of one site in a loop are also
  independent.
- The claim is `BehaviorRefines`, the contract in [refinement.md](refinement.md).
  Each target behavior needs a source behavior that allows it, with all
  observations together. `Program.withChoices_refinesOn` proves that a program
  without sites has the same claim in both models.

### `IMPLICIT_DEF`

`IMPLICIT_DEF` and `G_IMPLICIT_DEF` have different rules. `IMPLICIT_DEF` defines a
register without a value, and each use can read a different value.

- The definition has no Lean instruction. The importer puts a site before each
  instruction that uses the register. The site makes a new choice each time that
  it executes, also in a loop.
- All operands of one instruction with the same register share the choice. This
  includes an ordinary use and an `undef` use, as in `G_XOR %0, undef %0`.
  includes an ordinary use and an `undef` use, as in `G_XOR %0, undef %0`. The pin
  does not state this rule for an ordinary use, so such a function has no verdict
  (`implicit-def-undef-operand`).
- The choice belongs to the MIR instruction and the register. This is also true if the pipeline writes one MIR instruction
  as several graph instructions (see [One instruction in several parts](#one-instruction-in-several-parts)).
- An `undef` operand of a PHI, a branch or a return is the same as a use of an
  `IMPLICIT_DEF` register. The graph gets an `IMPLICIT_DEF` for it in the entry
  block, one for each instruction and register.
- Two forms have no program. The first is an `undef` use of a register that has a
  value on some paths only, if the same instruction also has an ordinary use of
  it. The second is a return with an ordinary use and an `undef` use of one register.
- A `G_FREEZE` is a use. Its result is one stable value.
- `COPY` and PHI are not uses. Their result also has no value.
- A PHI can get a value on one path and no value on another path. A physical
  location can have its entry value or no value. For these the importer adds a
  register of width 1, the flag, and the site is `use`.
- A `COPY` of an `undef` operand is the same as `IMPLICIT_DEF`.
- A return is one instruction. Each observed register is a use.

The effect is visible in this program. The result can be 1. With
`G_IMPLICIT_DEF`, the model gives only 0.

```text
%0:sreg_32(i1) = IMPLICIT_DEF
%1:_(i1) = G_FREEZE %0
%2:_(i1) = G_FREEZE %0
%3:_(i1) = G_XOR %1, %2
```

### One instruction in several parts

The hook `lower` of a family can write one MIR instruction as several graph instructions. All of them must read one value for
one register. If each part selected its own value, a correct pair could get a counterexample that no execution has.

- The name of each part starts with the name of the MIR instruction. `region_graph.derived` checks this after the hooks `lower`
  and again after the hooks `project`, and
  that the parts stand next to each other in the block of the MIR instruction. A graph without this form is refused.
- `ChoiceProgram.uses` stores the selected value for the MIR instruction and the register. The first part that reads the
  register has the site. The other parts read the register of this site. No family has a rule of its own.
- A `COPY` is not a use. If a family writes another operation as a `COPY` of a register without a value, the use is lost. Such a
  part gets the gap `ambiguous-undefined-value`.

This list has each operation that becomes several parts, and the operations with two operands of one type that stay one part.
[shared_choice_cases.py](../../tests/shared_choice_cases.py) has the pairs, and
[test_shared_choices.py](../../tests/test_shared_choices.py) runs them with strict replay. It also makes the wrong
counterexamples of the earlier model, and strict replay rejects them.

| Operation | Parts that can read one register | Result for a register without a value |
| --- | --- | --- |
| `G_SELECT` with a wide condition | The condition and the selection | `REFUTED` for a wrong pair. No proof: the condition can have a value that is not 0 or 1 |
| `G_UADDE`, `G_USUBE`, `G_SADDE`, `G_SSUBE` with a wide carry | The carry and the operation | The same. No verdict if the function uses both results (`sharing`) |
| `G_ICMP`, `G_FCMP` with a wide result | One part has all operands. The other one extends the result | `PROVED` and `REFUTED` |
| `G_BRCOND` with a wide condition | One: the instruction has one register operand | No second read is possible |
| `G_FMAD` | The product and the sum | `PROVED` for equal instructions ([fused operations](../phase29/fused.md)) |
| `G_FCMP` on `bf16` | One: `upper_half` makes one part for each register | Refused: the part has two readers (`sharing`) |
| `G_BITCAST` with a scalar floating-point type | One, but the graph has a `COPY` for it | Refused: `ambiguous-undefined-value` |
| Conversions between an integer and `bf16`, `G_IS_FPCLASS` | One: the instruction has one register operand | No second read is possible |
| `G_ADDRSPACE_CAST`, `G_PTR_ADD` with `nusw`, `G_ASSERT_ALIGN` | The comparison, the move and the sum | Refused: a pointer register has no value from `IMPLICIT_DEF`, and `G_INTTOPTR` of an integer without a value has a gap |
| Vector operations | Each lane | One value for each lane (`undefined_reads` in [region_vector.py](../../integration/region_vector.py)): `PROVED` and `REFUTED` |
| Loads and stores, also indexed, extending, truncating and vector forms | The address, the bytes and the lanes | Refused: `ambiguous-undefined-value` ([memory](../phase28/memory.md)) |
| `G_MEMCPY`, `G_MEMCPY_INLINE`, `G_MEMMOVE`, `G_MEMSET`, `G_MEMSET_INLINE` ([bulk operations](../phase28/bulk.md)) | The test of the ranges, the load and the store read the pointers. The store reads the byte | Refused: `ambiguous-undefined-value` |
| Results of one operation (carry, overflow, quotient and remainder, words), merges, fields, fixed-point operations | One part, or one program instruction for each result behind one site | `PROVED` and `REFUTED` |

## Sources

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

| Rule | Source |
| --- | --- |
| `G_IMPLICIT_DEF` is an undefined value. `G_ANYEXT` leaves the high bits unspecified. `G_FREEZE` stops undef and poison. | `GenericOpcode.md` |
| `G_ANYEXT` does not create undef or poison, so all uses of one result read the same high bits. | `GlobalISel/Utils.cpp`, `canCreateUndefOrPoison` |
| `G_IMPLICIT_DEF` is undef and not poison. | `GlobalISel/Utils.cpp` |
| Undef uses of one register in one instruction can rely on one value. Different registers and different instructions are independent. | `MachineOperand.h`, `IsUndef` |
| `IMPLICIT_DEF` "defines a register without a value", and "each use may observe a different value". | `TargetOpcodes.def` |
| A use of an `IMPLICIT_DEF` register becomes an `undef` operand. A `COPY` or PHI that reads only `undef` operands becomes `IMPLICIT_DEF`. | `ProcessImplicitDefs.cpp` |

`ProcessImplicitDefs.cpp` was read at the pin. The pass changes a `COPY` or a PHI
only if each operand is `undef`, and it follows a physical register only in one
block. `region_choice.implicit_definitions` permits exactly the registers that the
pass changes. A PHI that has a value on one path, a PHI that reads itself, and a
physical register thus give no function verdict (`implicit-def-copy`).

**Open point.** The pin does not state that two uses of one `G_IMPLICIT_DEF`
read the same value. LLVM IR `undef` permits a new value for each use. The model
gives one value to each execution of a `G_IMPLICIT_DEF`. `region_choice.sharing`
lists the definitions for which the two readings can give different behaviors.
A use in another block is in this list if a loop has the use and not the definition.
A function with such a definition gets no function verdict: the renderer calls
`ChoiceProgram.require_supported`, for a proof and for a refutation. Strict replay
uses the same renderer. The statements without a function have the
[same rule](#local-statements).

## Proof rules

| Purpose | Lean |
| --- | --- |
| Compose instruction lists | `ChoicesSim.append` |
| Use a local certificate for a region without a choice | `ChoicesSim.det` |
| Match one site on both sides | `ChoicesSim.pick`, `.freeze`, `.pickFreeze`, `.anyext`, `.anyextZext`, `.use` |
| Ignore a site that only one side has | `ChoicesSim.oldOnly`, `.newOnly` |
| Fix the source sites, then use an ordinary local certificate | `ChoicesSim.fixed` |
| Prove a changed region with several correlated outputs and context constants | `ChoicesSim.region`, `ChoiceValid.of_coins` |
| Conclude for the function, loops included | `ChoiceProgram.refines_of_blocks` |
| Refute | `ChoiceProgram.not_refines_of_refutes` |

In a proof, the target choice is arbitrary and the source choice can depend on
it. A refutation gives one target execution, and `allDoneB` examines every source
execution from the same entry state. One execution of each side is not evidence.

`ChoicesSim.fixed` applies if the target region has no site. It gives each source
`pick` a number and each source `anyext` a sign or zero extension. The result has
no choice, so the existing search and `Rule.Valid` apply. A `freeze` or a `use`
has no fixed value, because its operand can be poison or have no value.

**Limits.**

- `allDoneB` enumerates the source choices that are possible from the entry state. Its
  cost is exponential in the number of open choice bits, and not in the width of the
  type. A 32-bit `G_FREEZE` of a defined value has one result, so `c19_frozen_input`
  has a refutation. A 32-bit `G_FREEZE` of poison or a 32-bit `G_IMPLICIT_DEF` has
  2^32 results, and the search stops. The target choices have no such limit.
- `--total` supports integer functions whose only sites are unread picks.
  [ChoiceProgram.Total](../../GMIR/ChoiceUnread.lean) requires a nonempty domain,
  normal return of every source execution on that domain and refinement of
  the original programs. Lean checks the rank on the deterministic source
  and the simulation that transfers termination. A separating trace refutes
  the refinement conjunct. Ranged operations still require all readings.
- Finite refutations require the source to return without UB at the entry.
  When both programs become deterministic after checked unread-site elimination,
  the default comparison and `--total` can also check a cycle on either side.
  Lean transfers the separation back to both original programs before
  refuting total correctness. For ranged operations it checks all executions
  on both sides at the separating entry.
- The simulation has one source block for each target block. It does not prove a
  freeze that moves from one block to a later block.
- A site is a bit pattern with an integer width. `G_IMPLICIT_DEF`, `G_FREEZE`, `IMPLICIT_DEF` and an `undef` operand can have a
  scalar floating-point register: the site gives its bits, and no floating-point rule is used. A vector has one site for each lane
  ([vectors.md](../phase27/vectors.md)). A pointer has no site. A free result of floating-point arithmetic, for example the bits of a
  NaN, is another kind of site ([floats.md](../families/floats.md)).

## Production

`region_program.programs` selects `ChoiceProgram` for both sides if one side has a
choice site. Other functions use `Program` as before.

- **Proof.** The composition has a step `site` for one site on each side. A step
  without a site has the same theorem as before, and `ChoicesSim.det` carries it
  over. A step `planned` proves a changed region that contains sites. The theorem
  is `ChoiceProgram.Refines Composition.old Composition.new`.
- **Refutation.** For finite choice traces, `refutation.json` has the choices of
  one target execution and a bound for every source execution. A cycle records
  its lead, period and register dependencies. The kernel checks the endings
  and the separation against every source execution from the same entry state.
- **Strict replay** builds both programs again from the snapshots, renders the
  theorem again and gives it to the kernel.

A correct pair without a verdict has one of these reasons:

| Reason | Meaning |
| --- | --- |
| `nondeterministic-value` | the search found no composition and no refutation |
| `ambiguous-undefined-value` | the pin permits two readings of an undefined value |
| `implicit-def-copy` | the pinned pass does not change this `COPY` or PHI to `IMPLICIT_DEF` |
| `implicit-def-undef-operand` | an instruction has an `undef` operand and an ordinary use of a register without a value, and the pin does not say that both read one value |

### Local statements

`check`, `prove`, `verify FILE` and the value slices of the live commands do not use
`ChoiceProgram`. A rewrite with a `G_FREEZE` uses `Freeze.Valid`
([Freeze.lean](../../GMIR/Freeze.lean), [frozen.py](../../integration/frozen.py)), which
has a choice for each freeze and none for a definition. The two models agree if at most
one independent `G_FREEZE` reads each lane of a `G_IMPLICIT_DEF`:

- `local_freeze` in [RegionChoice.lean](../../tests/RegionChoice.lean) proves that both
  then have the same results, and `local_input` proves it for a live-in.
- `shared_definition` proves that two freezes of one definition read one value in
  `ChoiceProgram`. `local_splits` shows that the local choices can differ.

So `frozen.decode` refuses a shared definition with the status `UNSUPPORTED` and the
reason `ambiguous-undefined-value`. This is the rule for functions. A second freeze of a
frozen value is not independent, and it makes no choice. Strict replay and
`gmir replay` read the rewrite with the same function, so they reject a certificate of
the earlier reading. `SharedDefinition` in
[test_phase26_fixes.py](../../tests/test_phase26_fixes.py) makes such a certificate, and
it compares each small statement with an independent enumeration of `ChoiceProgram`.

This list has each place that gives a meaning to `G_IMPLICIT_DEF`, `IMPLICIT_DEF` or an
undefined operand outside `ChoiceProgram`. The audit was a search for these names and for
`undef` in the Lean files and in the Python files of the pipeline.

| Place | Meaning | Result |
| --- | --- | --- |
| `mir.read_rewrite` with a `G_FREEZE`, then `frozen.decode` | One choice for each freeze | **Corrected.** It refuses a shared definition |
| `mir.read_rewrite` without a `G_FREEZE` | None. The scalar decoder has no such operation, also for an unused lane | Refused, except for the models below |
| `check`, `prove`, `verify`, `export-lean`, `analyze`, `replay`, `region_replay.prepare_statement`, `regions.py` | They call `mir.read_rewrite` | Same rule. There is no second decoder |
| `diff`, `pass`, `offline`, `review`, `verify --pr`: functions and chunks | `region_choice.py` | `ChoiceProgram` |
| The same commands: regions of a function | A choice is a coin of `planRule`, and a region without a plan has no statement with a choice | `ChoiceProgram`; no local statement has a `G_FREEZE` |
| `slices.py` | Each definition is a value of its own. `G_FREEZE` is refused | The text goes to `mir.read_rewrite` |
| `gisel.computation` | An `undef` operand is refused | The text goes to `mir.read_rewrite` |
| `live_slices.lane_arguments` | A freeze of a physical live-in is a copy under the guard `defined` | No undefined value |
| `live_slices.lane_zero` | A lane of `G_IMPLICIT_DEF` is unknown | A read of it is refused |
| `ir.fold_insert_extract` | The other lanes of an undefined vector | Never read. The vector must have no other use |
| `models.half_pack` | The high 64 bits of a merge | Never read. `HalfPack.five` holds for each value |
| `models.scalable` (`slideInsert`, `slideZero`) | The tail of a temporary | Never read. `slideRV32` holds for each tail, with another value in each lane |
| `models.interleaved_store` | The fourth part of a three-part store | Never read. The final mask names only the inputs |
| `models.mips` | The old bytes of the first partial load | Overwritten. `Mips.word` holds for each byte |
| `selection.widen`, `selection.transfer` | The padding of a Q register | Never read. `Selection.unmerge` holds for each padding of each copy |
| `selection.build_bytes`, `policies.shuffle` | An `undef` lane of a constant vector or of a mask. The text names no register, so no two lanes share a definition | The theorem makes no claim about such a source lane, and a target lane without a value is refused for a source lane with a value |
| `vectors.py`, `egraph.py`, `joint_check.py`, `applications.py` and the other files of the rule library | A fallback for an index that cannot occur, or a freeze of an input | They read no MIR function and are in no command of `gmir` |

### Changed regions with sites

[ChoiceRegion.lean](../../GMIR/ChoiceRegion.lean) has the rule `ChoicesSim.planned`.
It reduces the claim to one ordinary local statement without choices, `planRule`:

- Each choice of the new side is a defined input, a *coin*. The statement holds for
  every coin, so the proof does not depend on a choice of the verifier.
- The proof gives each choice of the old side as an expression over the registers
  and the coins. The statement has one more output for each condition of this plan,
  for example that the expression keeps the low bits of a `G_ANYEXT`.
- All outputs of the region are in one statement, so they share the coins.

[region_plan.py](../../integration/region_plan.py) is the untrusted search. It finds
the regions, the plans and the statement text. The step names the certificate by the
digest of the statement. The renderer makes `planRule` again from the two programs,
and Lean compares it with the rewrite of the certificate (`rfl`). Strict replay does
the same from the snapshots, and it checks each certificate again.

The statement of a region has no assumption about its inputs, so it can be wrong when
the function is correct. An example is `G_XOR %f, %f` for `0`, where `%f` is the
result of a `G_FREEZE`: only a poison `%f` is a counterexample. `instances.json`
keeps this counterexample. It is no premise of the theorem. `proof-plan.json` thus has
two parts if the composition has steps `planned`:

- The nodes `planned`, `composition`, `loop` and `root` are `checked`. The root rests
  on them only. A node `planned` names its certificate and the places of its steps.
- The nodes of the regions (`local`, `apply`, `context`, `source`, `boundary`, `gap`)
  have the status that they have without a theorem. A refuted statement is
  `unresolved`.

A composition without such a step uses the certificates of the regions, and its proof
plan is as before. Strict replay makes the plan again from the composition.

The rule needs the same blocks on both sides. A function with fewer blocks, or a
freeze that moves out of a loop, has no proof.

A changed region can end directly at the copies to several output registers. The class
`PhysicalOutputs` of [test_phase26_fixes.py](../../tests/test_phase26_fixes.py) proves
such pairs, and the pair `d03_choice_merged` has an unchanged instruction before the
copies. The gap `kill-set-id` is left for a physical register that has no number of its
class in `region_program.location`, for example `$vgpr2_lo16`: the kill set cannot hold
it, so the function has no verdict.

[choice_flows.py](../../tests/choice_flows.py) has 32-bit pairs with several blocks,
a loop and several changed regions. [test_choice_production.py](../../tests/test_choice_production.py)
runs all pairs with `gmir diff` and strict replay. Its set `OPEN` lists each correct
pair that has no verdict. The class `Forgery` changes the evidence of a refutation, a
composition, a plan and a proof plan, and strict replay must reject each change. The
class `Verifier` gives the snapshots of choice_flows.py to the machine verifier of
LLVM. It needs `llc` on `PATH` or in `LLC`.

```sh
LLC=/path/to/llc python3 -S -m unittest discover -s tests -p test_choice_production.py
```

## Acceptance cases

[choice_cases.py](../../tests/choice_cases.py) has a MIR pair for each of the
cases C01 to C16. [test_region_choice.py](../../tests/test_region_choice.py)
does these checks:

- For every entry state, the executor gives the same set of behaviors as a
  reference that interprets the MIR text and shares no code with the pipeline.
- Each pair has the expected result with both.
- The inputs of the pairs are narrow, so each choice can be examined. The
  MachineVerifier does not accept a narrow `COPY` from a 32-bit register. The
  same pairs with a 32-bit `COPY` and a `G_TRUNC` give the same behaviors.
- The Lean kernel proves `¬ old.Refines new` for each wrong pair.
- Lean prints the same programs and the same ends of sampled executions.

The cases C17, C18 and C19 need the function pipeline. Their pairs are in
[choice_flows.py](../../tests/choice_flows.py). The class `Production` of
[test_choice_production.py](../../tests/test_choice_production.py) runs all pairs
with `gmir diff` and strict replay. `Ledger` in this file compares this table with
the case files:

| Case | `PROVED` | `REFUTED` | No function verdict |
| --- | --- | --- | --- |
| C01 | `c01_defined`, `c01_defined_back`, `c01_constant`, `c01_constant_back` | None | None |
| C02 | `c02_poison`, `c02_copy_to_freeze`, `c02_poison_to_choice`, `c02_frozen_poison` | `c02_no_poison` | None |
| C03 | `c03_shared`, `c03_shared_back`, `c03_correlated`, `c03_correlated_back` | None | None |
| C04 | `c04_independent_back`, `c04_two_choices_back`, `c04_one_choice` | `c04_independent`, `c04_two_choices` | None |
| C05 | `c05_changed`, `c05_branches`, `c05_branches_back` | `c05_split` | `c05_taken`, `c05_other` |
| C06 | `c06_inside`, `c06_each_undefined`, `c06_each_iteration`, `c06_before_the_loop` | `c06_sunk`, `c06_use_sunk` | `c06_hoisted`, `c06_use_hoisted`, `c06_use_carried` (ambiguous), `c06_use_carried_back` (ambiguous) |
| C07 | `c07_low_bits`, `c07_sext` | None | None |
| C08 | `c08_truncated`, `c08_truncated_back`, `c08_round_trip`, `c08_round_trip_back` | None | None |
| C09 | `c09_zext`, `c09_zext_wide` | None | None |
| C10 | None | `c10_zext_to_anyext`, `c10_high_bits` | None |
| C11 | `c11_masked`, `c11_masked_back`, `c11_masked_wide`, `c11_masked_back_wide` | None | None |
| C12 | `c12_low_bits`, `c12_uses_back` | `c12_uses`, `c12_two_extensions` | None |
| C13 | `c13_narrow`, `c13_sign_extension`, `c13_narrow_wide`, `c13_undefined` | `c13_not_zero`, `c13_sign_extension_back`, `c13_not_zero_wide` | None |
| C14 | `c14_from_poison`, `c14_freeze`, `c14_flag_dropped`, `c14_divisor_back` | `c14_not_poison`, `c14_flag_added`, `c14_divisor` | None |
| C15 | `c15_operand_shared`, `c15_operand_copy`, `c15_undef_return`, `c15_undef_return_back`, `c15_undef_returns`, `c15_undef_returns_back`, `c15_merge`, `c15_use_twice_back`, `c15_use_frozen`, `c15_use_frozen_back`, `c15_use_one_instruction`, `c15_merge_wide`, `c15_each_use` | `c15_operand_apart`, `c15_operand_mixed_value`, `c15_undef_return_value`, `c15_undef_returns_apart`, `c15_split`, `c15_use_twice` | `c15_use_to_def` (ambiguous), `c15_def_to_use` (ambiguous), `c15_use_outputs` (ambiguous), `c15_use_outputs_back` (ambiguous), `c15_use_place` (ambiguous), `c15_use_place_back` (ambiguous), `c15_use_phi` (ambiguous), `c15_use_phi_back` (ambiguous), `c15_operand_mixed` (refused), `c15_operand_mixed_back` (refused), `c15_undef_phi` (refused), `c15_undef_phi_back` (refused), `c15_undef_phi_value` (refused) |
| C16 | `c16_defined` | `c16_joint` | None |
| C17 | `c17_changed`, `c17_multi_block` | None | None |
| C18 | `c18_changed`, `c18_changed_joint`, `c18_extended`, `c18_multi_region`, `c18_multi_region_back` | None | `c18_split` |
| C19 | None | `c19_frozen_input` | `c19_branch` |

Each pair without a verdict has one of these reasons:

- "Ambiguous": the pin does not say if one value or two values are read, so the
  pipeline makes no claim (see the open point above).
- "Refused": the importer reads the form, but the pin has no rule for it. It is an
  ordinary use and an `undef` use of one register without a value in one instruction
  (`implicit-def-undef-operand`), or a PHI that has no value on one path
  (`implicit-def-copy`). `test_region_choice.py` compares the model with the reference
  for these pairs, and the pipeline makes no claim.
- `c18_split` and `c19_branch` are wrong. They have a 32-bit source choice, so a
  refutation must exclude 2^32 source executions.
- `c05_taken`, `c05_other`, `c06_hoisted` and `c06_use_hoisted` are correct. In C05
  the target has fewer blocks, and the composition needs block `i` to face block
  `i`. In C06 a freeze leaves a loop, and a relation between two registers cannot
  say that the one before the loop has a value.

[RegionChoice.lean](../../tests/RegionChoice.lean) has universal proofs at 32
bits, with two joint outputs and with a loop.

```sh
lake build
lake env lean tests/RegionChoice.lean
python3 -S -m unittest discover -s tests -p test_region_choice.py
```
