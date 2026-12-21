# region-core

This package compares two versions of one function and splits the change into
regions. It has no knowledge of LLVM or of a machine. An adapter turns each
function into a `FlowGraph/v1` document. `integration/region_graph.py` is the
adapter for GMIR.

| Directory | Contents |
| --- | --- |
| `python/region_core` | The Python package. Put `region-core/python` on `sys.path` to import it. |
| `schema` | A versioned schema for each document. |
| `conformance` | Abstract graph pairs B01 to B08 and SA01 to SA06 with their expected properties. |
| `lean` | Equality of complete programs. Phase 1 certificates do not use it. |
| `scripts/transport.py` | The measurement below. |

`graph/gate.py` decides whether an alignment plan is valid. Closure, the
checker and strict replay all call it. `binding/audit.py` then lists every
place in both programs where a value, an edge or an effect matters, and
demands unchanged context, a region port, a justified deletion or a named gap
for each. Neither file imports the search. [The Phase 01.1
audit](../docs/phase01-hardening.md) explains what stays trusted.

`alignment`, `discovery` and `planner` do not import each other. The caller passes
the first two to the planner. `binding`, `graph`,
`statement` and `effects` belong to the checker. The other modules only
search. `integration/dependencies.py` has the exact lists. A change to a
checker file invalidates each certificate. A change to a search file does not.

Run the tests from the repository root.

```sh
python3 -S -m unittest discover -s region-core/tests -p 'test_*.py'
```

## How Lean receives a complete program

Phase 2 must show Lean both complete programs. `scripts/transport.py` compares
two ways. One writes both programs as literals and checks them in the kernel
in chunks of 1,000 instructions. The other runs a compiled comparison, which
also makes the Lean compiler trusted.

| Instructions | Kernel chunks: CPU, peak memory | Compiled: CPU, peak memory |
| --- | --- | --- |
| 29 | 0.23 s, 321 MB | 0.00 s, 13 MB |
| 209 | 0.48 s, 355 MB | 0.00 s, 13 MB |
| 10,009 | 21.35 s, 1,095 MB | 0.01 s, 13 MB |
| 100,009 | 201.70 s, 7,657 MB | 0.12 s, 34 MB |

The host was x86_64 with a load average of 5 to 7. `LEAN_NUM_THREADS` was 4.
Phase 1 records `trust.transport` as `kernel-chunks` because this choice adds
nothing to the trusted code. No Phase 1 result depends on the choice. The
owner must confirm it before Phase 2.

## Phase 1 evidence and development checks

Regenerate evidence after updating the checker. Strict replay rejects older
schema revisions. Phase 01.1 raised the revision of AlignmentPlan,
ComparisonContract, Coverage, ProofPlan, RegionPair, RegionSet, RelationSet
and TargetProfile.
A port has a use of the kind `region` if another region reads the pair of values.
One region proves the pair and the other one takes it as an input. The checker
demands both, the aligned block of the two definitions, and that no region relies
on itself.
A plan lists in guardRefs each branch that both sides take in one step, and
in excludedPairs each pair of outcomes that cannot occur together. A phased
arc leaves guardRefs empty, because its phaseSteps hold the guards.
Two outcomes of one branch can reach the same block. Each keeps its own edge.
A write is paired only with a write of the same place, bits, lanes, policy
for unselected lanes and presence of a guard.
A checked local node represents a shared statement. Each application carries
its instance and its own input and output ports. Context interfaces are
recovered after closure. The users map is the reverse index of the proof DAG.
A source with a one-sided, merge or unresolved origin and any cyclic-context
gap remain open. The root stays unresolved, including when all local proofs pass.

An unsupported revision or an oversized rendered statement has an instance
with a failure record and no certificate or rewrite file. Strict replay
rebuilds the decision from the snapshots, compiler identity and recorded budget.
A successful replay can contain such instances. Inspect skipped and gaps in
each manifest. Offline captureSource distinguishes supplied snapshots from
paired-replay separately for each comparison. Pipeline captures now need an
ordered Before and After pair for every requested pass. A repeated pipeline
uses a zero-based occurrence number for the whole sequence.

Hand-authored phased loop plans keep actual visits, guards, transfers and
events under phaseSteps. A stationary side has no visits. A phase-relation
gap records the open composition obligation. The two-to-one test checks
remainder paths and six small inputs. It does not establish induction.
The online PR entry remains separate work. For abstract programs
`discovery/autoalign.py` searches the alignment without hints (1:1, then a
stop rule, then phased cuts) and Lean checks the result. For real GMIR an
unrolled loop stays unsupported. No Phase 1 path claims whole-function refinement from the DAG.

Run these commands at the repository root with the pinned Lean toolchain,
Python 3.13 and an AMDGPU-enabled llc on PATH.

```sh
lake build
lake env leanchecker RegionCore
python3 -B -S -m unittest discover -s region-core/tests -p 'test_*.py'
GMIR_LONG=1 python3 -B -S -m unittest discover -s tests -p 'test_region*.py' -v
python3 -B -S region-core/scripts/bench_phase1.py gmir > gmir-bench.jsonl
python3 -B -S region-core/scripts/bench_phase1.py synthetic > transport-bench.jsonl
python3 -B -S tests/bench_regions.py > region-count-bench.jsonl
REGION_FUZZ=20000 python3 -B -S -m unittest discover -s region-core/tests -p test_fuzz.py
```

Both benchmark modes take optional sizes 29, 209, 10009 and 100009. Use
`--warm 0` for a smoke run. The default runs one cold trial and five warm
trials. Cold means a fresh application cache or chunk directory. OS caches
are left alone. Real runs time compilation of the two snapshots once and
measure diff and strict replay separately. Stage CPU includes completed child
processes. Retry time is part of closure time. In `rewrites`, the local row
counts requests including duplicates and the distinct row counts them once.
`submitted` counts the fresh requests given to proof search.

Synthetic runs measure kernel chunks, imported chunk lemmas and a compiled
comparator. The latter reports a mismatch for a one-sided edit or reorder.
Shared builds use the current ordered list of identical chunks on both sides
and re-elaborate the composition on every run. Their cache is temporary.
They measure reuse cost and do not validate original GMIR or certify the
compiled comparator. None of these benchmark modules participate in replay.

## Phase 2: the theorem about a whole function

Phase 1 proves each changed region. Phase 2 composes those proofs into one
Lean theorem about both complete functions:

```lean
theorem composed : GMIR.Program.Refines Composition.old Composition.new
```

`Program.Refines` is the [behavioral contract](../docs/phase26/refinement.md):
from each shared entry state, the old function allows each behavior of the new
one. If the old function returns, the new function returns and each observed
value refines the old one. If the old function does not end, the new function
does not end. An old run that branches on poison or traps is undefined and
allows each new run. Evidence names this conclusion `behavioral_refinement`.
The theorem is about the captured GMIR. It says nothing about later passes.

The Lean side has three layers.

| File | Content |
|---|---|
| `region-core/lean/RegionCore/Simulation.lean` | Deterministic machines with different state types, `returns_of_cuts` and `returns_of_lockstep`, `FunctionRefines`, `FunctionTotal` |
| `RegionCore/Behavior.lean` | The contract `BehaviorRefines` on behavior sets, nondeterministic machines, composition, refutation and the exact relation to `FunctionRefines` |
| `RegionCore/Loop.lean`, `Alignment.lean`, `Relation.lean` | The loop rule with its seven obligations, progress on a phased arc graph, a typed relation language. None imports GMIR |
| `GMIR/Program.lean`, `GMIR/Mono.lean`, `GMIR/Simulation.lean` | Program semantics, monotonicity of each supported operation, and the block lemmas that the generated proof uses |

The pipeline has an untrusted and a trusted half.

1. `integration/region_compose.py` proposes `composition.json`: one relation
   for each program point and one lemma for each step. A forward data-flow
   pass finds the relations. Its fixed point at a loop header is the loop
   invariant, so a loop needs no separate search. This file is in `SEARCH`.
2. `integration/region_program.py` renders both graphs, the Phase 1
   certificates and the proposal as Lean. Lean prints both programs back and
   the renderer compares them with the graphs. The kernel checks the proof.
   The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`.
   This file is in `CHECKER`. The two programs of a claim depend only on the two
   graphs: each side numbers its registers by instruction position. A proposal
   can use other numbers for its steps, and `GMIR/Rename.lean` carries the result
   back. Thus a proof and a refutation of one pair are about the same programs.

If this gives no theorem, `integration/region_facts.py` proposes a composition that
uses facts of the old side: definitions before a region and branch conditions.
`integration/region_context.py` renders them. [Contextual facts](../docs/phase27/facts.md)
has the rules.

A relation has a kill set, pairs `old ⊑ new` and constants. The kill set is a
bit set held in one number, so a check does not grow with the function. Each
side condition is a Boolean that the kernel evaluates. No path is listed: the
proof has one step for each instruction and one relation for each block.
The composer keeps a claim only while a later instruction reads its register,
so a relation does not grow with the number of regions before it.

On success the function row has `status` `PROVED`, `scope` `Function` and a
`function` field with the theorem and its axioms. The evidence directory gains
`composition.json` and `function.json`. Both are in the manifest hash chain,
and `trust.binding` is `lean-checked`. Strict replay renders the theorem again
from the rebuilt graphs and the bound certificates and runs Lean again. It
rejects a manifest whose trust note and files disagree. On failure the row
keeps its region-level status and `function.reason` names the cause. A loop
keeps its Phase 1 gap `loop-induction` in `coverage.json`; `function.closes`
lists the gaps that the theorem covers.

Measured on the frozen fixtures and on generated code (x86_64, 4 Lean threads):

| Input | Regions | Lean time of the composed theorem |
|---|---|---|
| `count-mask`, one natural loop | 3 | 1.0 s |
| 20 diamonds in a row | 20 | 2.3 s |
| 50 diamonds | 50 | 5.5 s |
| 100 diamonds | 100 | 11.6 s |
| 256 regions in one block | 256 | 11.8 s |
| chain of 50,000 operations on each side | 1 | 158 s |

On the AMDGPU combiner `.mir` tests of LLVM (`llc` 24.0.0git, 81 files, 771
functions) the pipeline tries the function theorem for 90 functions. Lean
proves 80. The kernel confirms a counterexample for the other 10 (the `llc`
binary is older than the test source). 3 of the 80 carry a shift flag (`exact`,
`nuw`, `nsw`); they were proved in a run of their file after the full run.
`tests/gmir/corpus_functions.py` repeats this run.

Known limits of this phase:

* Both functions need the same number of blocks in the same order.
* `G_UBFX`, `G_SBFX` and instruction flags such as `exact` have local proofs
  but no program rendering yet. Such a function keeps its region-level status
  with the reason `unmodeled-opcode` or `instruction-flags`.
* A region whose new side can trap is rejected, and so is a new-only division.
  An old-only division without a reader is dead code: source UB allows each target.
* The pipeline proves the default conclusion only. `FunctionTotal` and the
  phased alignments are proved in the Lean tests on abstract machines.
* A difference found by sampling is `unconfirmed-witness` until the kernel confirms
  it. `region_cycle.py` proposes the cycle for a side that diverges.

Commands, in addition to the Phase 1 list:

```sh
lake env lean tests/RegionComposition.lean
lake env lean tests/RegionLoop.lean
lake env lean tests/RegionRelation.lean
lake env lean tests/RegionMutableSlots.lean
lake env lean tests/RegionBehavior.lean
GMIR_LONG=1 python3 -B -S -m unittest discover -s tests -p 'test_region_compose.py' -v
python3 -B -S tests/gmir/corpus_functions.py LLVM_SOURCE LLC OUTPUT_DIR
```
