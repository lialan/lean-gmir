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
The online PR entry and automatic discovery of phased alignments remain
separate work. No Phase 1 path claims whole-function refinement from the DAG.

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
processes. Retry time is part of closure time. The local and legacy rows
count requests including duplicates, while submitted counts distinct fresh
requests given to proof search. The distinct row counts their union.

Synthetic runs measure kernel chunks, imported chunk lemmas and a compiled
comparator. The latter reports a mismatch for a one-sided edit or reorder.
Shared builds use the current ordered list of identical chunks on both sides
and re-elaborate the composition on every run. Their cache is temporary.
They measure reuse cost and do not validate original GMIR or certify the
compiled comparator. None of these benchmark modules participate in replay.
