# Phase 01.1: region extraction hardening

Baseline: `e4c30f13fa87b8c1994161bf5051b6ff5f0ce79a`. Lean 4.37.0. The branch
snapshots come from the official LLVM 23.1.4 release for GFX1250 wave32. The
other fixtures come from `24.0.0git`.

An audit found pairs of different programs that Phase 01 accepted with
complete coverage and no obligation. This document lists each defect, its
cause, its fix and its test. It also says what stays trusted.

Phase 01 still proves local statements only. It makes no claim about a whole
function. Every loop obligation and every proof DAG root stays `unresolved`.

## Defects

| ID | Class | Defect at the baseline | State |
| --- | --- | --- | --- |
| P0-1 | Unsound coverage | A removed write guard left no obligation | Fixed |
| P0-2 | Wrong graph | A branch with two equal destinations lost its false outcome | Fixed |
| P1-1 | Lost dependency | A change of one phi input was not linked to its loop | Fixed |
| P1-2 | Missing validation | Wrong alignment plans passed after a new digest | Fixed |
| P1-3 | Incomplete analysis | Backward demand stopped at an SSA definition | Fixed |
| P1-4 | Performance | VC generation and replay grew quadratically | Fixed |
| P1-5 | Property to keep | One small statement for a kernel of any length | Kept |
| 6.1 | Metrics | Peak memory was 1,024 times too large on macOS | Fixed |
| 6.2 | Robustness | Malformed operands raised `IndexError` and similar | Fixed |
| 6.3 | Robustness | Target differences were not recorded | Fixed |

Further defects found during this work:

| ID | Class | Defect | State |
| --- | --- | --- | --- |
| A1 | Unsound coverage | A division could run on a path that had none before. Two old blocks shared one new block, or a route ran through it. | Fixed |
| A2 | Wrong graph | On Arm, `$d0` and `$s1` counted as separate registers | Fixed |
| A3 | Robustness | Wrong list shapes and deep JSON raised `ValueError` or `RecursionError` in the checker | Fixed |
| A4 | Completeness | The matcher paired operations that differ in an immediate, and its own checker then rejected the result | Fixed |
| A5 | Completeness | A return that is not in the last block was an `unknown-control` gap | Fixed |
| A6 | Performance | Loop records compared each loop with every step of the function | Fixed |

## Reproduction, cause and fix

Copy the named test to a checkout of the baseline to see it fail. At the
baseline `region-core/tests/test_hardening.py` and
`tests/test_region_hardening.py` fail for every row above that they name.

### P0-1: conditional writes

`$A := 7 if $M lanes 3` against `$A := 7 lanes 3` gave `complete` with one
region for an unrelated `and`. The node check ignored `value` and `guard`, and
the port list skipped a component that was null on one side.

`model.write_form` now defines what two writes must share: place, bits, lanes,
policy for unselected lanes, value type, and presence and type of the guard.
Matching, closure and the checker all use it. Writes of different form stay
apart and give an `unpaired-write` gap. Two present guards with different
values give an ordinary obligation. With `else zero` the old destination is no
dependency unless bits or lanes keep it. With `else unknown` the write is a
gap.

### P0-2: two outcomes to one block

The graph builder kept a map from destination to condition, so the second
outcome overwrote the first. It now keeps a list of outcomes. Each has its own
edge identity, condition and phi transfer. A poison condition is still
undefined when both outcomes agree. A block that neither returns, nor goes on,
nor takes two opposite outcomes is an `ambiguous-control` gap, and the
interpreter refuses to run it.

`tests/gmir/fixtures/23.1.4/branches` holds eight functions before and after a
real combiner pass: jumps, fallthrough, equal and distinct destinations, an
inverted branch and phi joins. The tests compare each with its expected result.

### P1-1: loop dependencies

Loop membership looked only at owned instructions. `loopdoc.Membership` also
looks at each place that reads an output of the region: an operand, a guard, a
phi input or an observation. Each of the seven obligations now lists the
regions that it depends on. The DAG check derives the required loop edges
again, so replay rejects their removal. A region still owns no unchanged
instruction.

### P1-2: alignment plans

`graph/gate.py` checks every plan before closure, in the checker and in strict
replay. It checks the graph side, block, offset and phi group of each cut,
each step of each route, guards, events, phases, cycles without progress, all
outcomes of every block, and each pair of outcomes. It reads the graphs and
the plan. It calls no search code and trusts no digest. 15 wrong plans with
new digests are tests, both at the gate and through strict replay.

The gate needs more evidence than before. `guardRefs` and `excludedPairs` must
be present, so old evidence must be generated again. Three test helpers built
incomplete plans by hand (`test_conformance.py`, `test_forgery.py`,
`test_phases.py`). They now fill in the guards, exit arcs, pair coverage and
phase gaps. No assertion in these tests was removed. The `stopHit` case of
SA06 is stricter: a route that claims a second arrival must arrive twice.

### P1-3: backward demand

`effects.backward` follows both DefIds and places through copies, operations,
guards, phi transfers and branch conditions. The state of a block maps each
name to a mask of bits and a mask of lanes. Masks only grow, so the worklist
ends. A shared definition is expanded once for each visit of its block. A copy
keeps the masks. Any other operation widens them to all bits and lanes.
`Graph.depends` is now the one list of instruction operands for uses and
liveness.

### A1: traps on a new path

`trap_gaps` asked only whether the block of the old division maps to the block
of the new one. It now looks at every arrival at the new block. An independent
review found the first form. The second form, a route through the block, came
from its test.

### 6.2 and 6.3: input checks

`check_operands` checks the operand count and the types of each modeled
operation before any evaluation. The function gets `INVALID_INPUT` or
`UNSUPPORTED`, and the batch goes on. Any other exception is still an error of
the tool.

The contract has a `target` record. `different` adds a `target-mismatch` gap,
and contradictory features add `contradictory-target`. An incomplete profile,
such as an unknown architecture or a missing wave size, is `open`. That adds
no gap, because the local statements are target-independent. Read `target`
before you apply a result to a machine.

## Independent coverage audit

Extraction and checking share the code that lists ports. One omission there
was invisible to both, as P0-1 showed. `binding/audit.py` starts from the two
graphs instead. It visits each operand, guard, written value, old destination,
phi input, location merge, branch outcome, observation and effect. Each needs
one explanation:

- unchanged context, with all fields equal after references are removed,
- a region port that cites exactly this place,
- a justified deletion, or
- a named gap.

A field that the audit does not know counts as a difference. One test blinds
the shared code and shows that the audit alone rejects the pair.

## Random programs

`region-core/tests/test_fuzz.py` builds random programs with guarded and
partial writes, branches, equal destinations and loops, and changes one line.
When coverage is complete and all local samples pass, both programs must give
equal results. This is a test, not a proof.

| Checker | Pairs | Called complete | Of these different |
| --- | --- | --- | --- |
| Baseline | 3,000 | 1,911 | 7 |
| Now | 20,000 | 12,646 | 0 |

The default run uses 400 pairs. `REGION_FUZZ` sets another count.

## Performance

VC generation hashed the whole coverage document and scanned all boundaries
once for each region. Strict replay did similar work. Digests are now computed
once, and `relations.duties_of` and `relations.port_cuts` are lookup tables.
Loop records, loop checks and gap lists use indexes too. Statement sharing,
cache checks and collision checks did not change.

`test_linear_work` counts the bytes that the frontend and the checker hash.
Four times as many regions may cost at most five times as many bytes. The
count does not depend on the load of the host.

One spot check compared both versions on a loaded Linux x86_64 host with 512
repeated regions. VC generation fell from 548 ms to 9 ms and strict replay
preparation from 1,477 ms to 485 ms. From 512 to 1,024 regions, the new
frontend grew from 349 ms to 906 ms and replay preparation from 485 ms to
940 ms. These are best-of-three or single values, not a benchmark. The full
benchmark was not run. `tests/bench_regions.py` measures each stage, peak
memory and, with `--lean`, proof search for 32 to 1,024 regions.

Kernels of 29, 209, 10,009 and 100,009 instructions from LLVM 23.1.4 still
give one region and the same statement of 162 bytes. Changing the target mask
from 15 to 14 is still caught at `vgpr0=1`, `vgpr1=0` for all four sizes.
No limit was raised.

## Trusted computing base in Phase 01

Lean's kernel checks each local rewrite. These parts are trusted in addition:

- the MIR text parser and `region_graph.py`, with its return convention and
  register aliasing rules,
- `graph/model.py`, which resolves places, merges and dominance,
- `graph/gate.py`, `binding` and `proofplan.validate`,
- the projection of a region to a GMIR statement, and
- the Python interpreter and the host.

These parts are not trusted: alignment, closure, discovery, the planner,
samples, witnesses and the proof cache. Strict replay runs none of them.

The gate, the binding check and the audit share `graph/model.py`. A wrong
merge there would mislead all three. The trap rule in `relate.trap_gaps` has
no second implementation.

Phase 02 must establish in Lean:

- that the graph of each program equals the program that Lean sees,
- that the product of both control graphs covers all executions,
- that each context block preserves the relation between its ports,
- the seven obligations of each loop: `init`, `guard`, `body`, `backedge`,
  `progress`, `exit` and `frame`, and
- that the DAG composes to the root.

## Remaining limits

- Phased arcs, stationary sides, inverted guards, memory, calls, trapping
  operations in regions of branching functions, irreducible loops and
  nondeterministic values stay gaps.
- Writes of different form are not compared for equal meaning. Such a pair is
  `partial` even when the writes agree.
- `G_BRCOND` with equal destinations reads its condition. Removing such a
  branch is not extracted as an equivalence.
- The demand analysis widens at every operation that is not a copy.
- The operand rules follow the modeled opcode table. They were not generated
  from the LLVM verifier.

## Options for program transport in Phase 02

Kernel chunks need about 202 s and 7.7 GB for 100,009 instructions, see the
[README](../region-core/README.md). Phase 02 has these options. None is chosen
here, and none is in the production path.

| Option | Effect | Added trust |
| --- | --- | --- |
| Check chunks incrementally and reuse theorems of unchanged chunks | An unchanged prefix or suffix costs one import | None |
| Compose chunk theorems as a balanced tree | Proof depth grows with the logarithm of the chunk count | None |
| Share equal subproofs in the DAG | Repeated regions cost one proof and one application each | None |
| Use a compact program representation, such as a table of distinct instructions | Smaller terms and less memory | None, if Lean proves the decoder |
| Prove a checking procedure correct and run it in the kernel | One theorem for all programs | None with `decide +kernel` |
| Replay the certificate with a second kernel | Finds kernel and elaborator errors | None, it removes trust |
| Compile the checking procedure (`native_decide`) | 0.12 s at 100,009 instructions | The Lean compiler and runtime |

The last row changes the trusted base. It needs an explicit decision by the
owner and must never replace kernel checking silently.

## Phase 02 readiness

The reported defects are closed, and replay rejects each forged plan in the
tests. Phase 02 can start on this base under these conditions:

- It treats every named gap as an open obligation and never as a warning.
- It generates all evidence again, because the schema revisions changed.
- It replaces the trusted Python parts listed above step by step, and starts
  with the control product and the context blocks.
- The owner confirms the program transport before any full-program theorem.
