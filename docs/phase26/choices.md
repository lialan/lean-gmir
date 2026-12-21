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
A function with such a definition gets no function verdict: the renderer calls
`ChoiceProgram.require_supported`, for a proof and for a refutation. Strict replay
uses the same renderer.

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

- `allDoneB` enumerates the source choices. Its cost is exponential in the
  number of choice bits, so it does not cover 32-bit sites.
- A refutation needs a source without divergence and UB for the entry state. It
  does not cover a target that diverges.
- The simulation has one source block for each target block. It does not prove a
  freeze that moves from one block to a later block.
- Vector, pointer and floating-point sites are not modeled.

## Production

`region_program.programs` selects `ChoiceProgram` for both sides if one side has a
choice site. Other functions use `Program` as before.

- **Proof.** The composition has a step `site` for one site on each side. A step
  without a site has the same theorem as before, and `ChoicesSim.det` carries it
  over. A step `planned` proves a changed region that contains sites. The theorem
  is `ChoiceProgram.Refines Composition.old Composition.new`.
- **Refutation.** `refutation.json` has the choices of one target execution, and a
  bound for every source execution. The kernel examines each source execution from
  the same entry state. It also checks the recorded kind of the target end.
- **Strict replay** builds both programs again from the snapshots, renders the
  theorem again and gives it to the kernel.

A correct pair without a verdict has one of these reasons:

| Reason | Meaning |
| --- | --- |
| `nondeterministic-value` | the search found no composition and no refutation |
| `ambiguous-undefined-value` | the pin permits two readings of an undefined value |
| `implicit-def-copy` | the pinned pass does not change this `COPY` or PHI to `IMPLICIT_DEF` |
| `implicit-def-undef-operand` | the graph does not say if an `undef` operand names the register of another operand |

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

A changed region cannot contain a write of a physical register. If the changed code
ends at the copies to several output registers, the function can have the gap
`kill-set-id`. The pair `d03_choice_merged` has an unchanged instruction before the
copies for this reason.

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

[RegionChoice.lean](../../tests/RegionChoice.lean) has universal proofs at 32
bits, with two joint outputs and with a loop.

```sh
lake build
lake env lean tests/RegionChoice.lean
python3 -S -m unittest discover -s tests -p test_region_choice.py
```
