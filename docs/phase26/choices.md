# Nondeterministic values

This document gives the semantics of undefined values, `G_FREEZE` and `G_ANYEXT`
in the GMIR program model. The definitions are in
[Choice.lean](../../GMIR/Choice.lean). The import and the executor are in
[region_choice.py](../../integration/region_choice.py).

**Status.** This is the model, the import, the executor and the proof rules.
The production pipeline does not use them yet: it still reports
`nondeterministic-value` and gives no function verdict. Stage C2 connects them
and adds the end-to-end cases C17, C18 and C19.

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
- All operands of one instruction with the same register share the choice.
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

`ProcessImplicitDefs.cpp` was read in an LLVM work tree that is not at the pin.
Compare it with the pin before C2 uses the `COPY` and PHI rule for a verdict.

**Open point.** The pin does not state that two uses of one `G_IMPLICIT_DEF`
read the same value. LLVM IR `undef` permits a new value for each use. The model
gives one value to each execution of a `G_IMPLICIT_DEF`. `region_choice.sharing`
lists the definitions for which the two readings can give different behaviors.
A function with such a definition must not get a function verdict. C2 must apply
this test before it composes a proof or a refutation.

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

## Acceptance cases

[choice_cases.py](../../tests/choice_cases.py) has a MIR pair for each of the
cases C01 to C16. [test_region_choice.py](../../tests/test_region_choice.py)
does these checks:

- For every entry state, the executor gives the same set of behaviors as a
  reference that interprets the MIR text and shares no code with the pipeline.
- Each pair has the expected result with both.
- The Lean kernel proves `¬ old.Refines new` for each wrong pair.
- Lean prints the same programs and the same ends of sampled executions.

[RegionChoice.lean](../../tests/RegionChoice.lean) has universal proofs at 32
bits, with two joint outputs and with a loop.

```sh
lake build
lake env lean tests/RegionChoice.lean
python3 -S -m unittest discover -s tests -p test_region_choice.py
```
