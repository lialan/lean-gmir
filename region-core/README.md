# region-core

This directory holds the Lean library `RegionCore`: the theorems about
equality and refinement of complete programs. It has no knowledge of LLVM.
The `gmir` product uses it through the compiled library.

| Directory | Contents |
| --- | --- |
| `lean` | The library. |
| `scripts/isolated_core_build.py` | Builds the library alone and checks its axioms. |
| `scripts/transport.py`, `scripts/bench_phase1.py` | The measurement below. |

An earlier Python package compared two functions and proposed the proofs. It is
retired. The revision [029a2012](https://github.com/lialan/lean-gmir/tree/029a2012/region-core)
is the last one that has it, and its page describes the package.

## How Lean receives a complete program

`scripts/transport.py` compares two ways to give Lean two complete programs. One writes both programs as literals and checks them in the kernel
in chunks of 1,000 instructions. The other runs a compiled comparison, which
also makes the Lean compiler trusted.

| Instructions | Kernel chunks: CPU, peak memory | Compiled: CPU, peak memory |
| --- | --- | --- |
| 29 | 0.23 s, 321 MB | 0.00 s, 13 MB |
| 209 | 0.48 s, 355 MB | 0.00 s, 13 MB |
| 10,009 | 21.35 s, 1,095 MB | 0.01 s, 13 MB |
| 100,009 | 201.70 s, 7,657 MB | 0.12 s, 34 MB |

The host was x86_64 with a load average of 5 to 7. `LEAN_NUM_THREADS` was 4.

## Commands

Run these commands at the repository root with the pinned Lean toolchain and
Python 3.13.

```sh
lake build
lake env leanchecker RegionCore
python3 -B -S region-core/scripts/bench_phase1.py > transport-bench.jsonl
```

The benchmark takes optional sizes 29, 209, 10009 and 100009. Use
`--warm 0` for a smoke run. The default runs one cold trial and five warm
trials. Cold means a fresh chunk directory. OS caches are left alone.

Synthetic runs measure kernel chunks, imported chunk lemmas and a compiled
comparator. The latter reports a mismatch for a one-sided edit or reorder.
Shared builds use the current ordered list of identical chunks on both sides
and re-elaborate the composition on every run. Their cache is temporary.
They measure reuse cost and do not validate original GMIR or certify the
compiled comparator. None of these benchmark modules participate in replay.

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
