# region-core

This directory holds the Lean library `RegionCore`: the theorems about
equality and refinement of complete programs. It has no knowledge of LLVM.
The `gmir` product uses it through the compiled library.

| Directory | Contents |
| --- | --- |
| `lean` | The library. |
| `scripts/isolated_core_build.py` | Builds the library alone and checks its axioms. |

An earlier Python package compared two functions and proposed the proofs. It is
retired. The revision [029a2012](https://github.com/lialan/lean-gmir/tree/029a2012/region-core)
is the last one that has it, and its page describes the package.

## Commands

Run these commands at the repository root with the pinned Lean toolchain.

```sh
lake build
lake env leanchecker RegionCore
```

## The theorem about a whole function

```lean
theorem composed : GMIR.Program.Refines Composition.old Composition.new
```

`Program.Refines` is the [behavioral contract](lean/RegionCore/Behavior.lean):
from each shared entry state, the old function allows each behavior of the new
one. If the old function returns, the new function returns and each observed
value refines the old one. If the old function does not end, the new function
does not end. An old run that branches on poison or traps is undefined and
allows each new run.
The theorem is about the captured GMIR. It says nothing about later passes.

The Lean side has three layers.

| File | Content |
|---|---|
| `region-core/lean/RegionCore/Simulation.lean` | Deterministic machines with different state types, `returns_of_cuts` and `returns_of_lockstep`, `FunctionRefines`, `FunctionTotal` |
| `RegionCore/Behavior.lean` | The contract `BehaviorRefines` on behavior sets, nondeterministic machines, composition, refutation and the exact relation to `FunctionRefines` |
| `RegionCore/Loop.lean`, `Alignment.lean`, `Relation.lean` | The loop rule with its seven obligations, progress on a phased arc graph, a typed relation language. None imports GMIR |
| `GMIR/Program.lean`, `GMIR/Mono.lean`, `GMIR/Simulation.lean` | Program semantics, monotonicity of each supported operation, and the block lemmas that the generated proof uses |

Commands, in addition to the list above:

```sh
lake env lean tests/RegionComposition.lean
lake env lean tests/RegionLoop.lean
lake env lean tests/RegionRelation.lean
lake env lean tests/RegionMutableSlots.lean
lake env lean tests/RegionBehavior.lean
```
