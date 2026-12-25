# Pre-ISel verification F

[Package record](results-F.json) · [Frozen inventory](coverage.json) · [Execution scope](../verification-scope.md)

**CI pending.** The named controls supplement the frozen comparisons. They
do not enter any coverage denominator. The claim is forward behavioral
refinement on admissible function entries. Every access assumes
`memory-interference:no-other-agent`. No other agent modifies memory or
observes intermediate states. Global and LDS addresses retain their
address spaces and visibility. No concurrent claim follows.

## Branches and predecessor facts

At the pinned LLVM revision, `applyOptBrCondByInvertingCond` in
`llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp` builds an i1 true constant
and an XOR and exchanges the conditional and unconditional destinations.
The sequential memory planner now recognizes this suffix when the
original guard and the XOR input are related. It consumes both target
instructions. Lean checks both writes, the complement including poison,
and the surviving register and memory facts. The flip expires at the
terminator. The original branch condition supplies the facts on each
edge even when the target takes the opposite slot. Each edge must
establish its successor relation after simultaneous PHI transfer.

The rule requires two distinct corresponding successors and this exact
target suffix. Other inversions, reordered blocks and changed loop
topologies can still lack a simulation. Failure to match supplies no
counterexample. The existing solver must reach a distinguishing outcome
from the same admissible entry and Lean must confirm it. A changed arm
guarded by both `x < 5` and `x > 10` cannot distinguish the functions.
Replacing the second bound with 3 makes exactly `x = 4` reach the arm.

## Functions and replay

The dependent mask folds preserve the low four bits, then the low three.
The negative case loses bit 3 at the first fold. The second fold hides
that change from one output, while a second user still observes it.
The diamond combines a mask on one predecessor with a comparison on the
other. Reassigning either justification to an unrelated edge is invalid.

The variable-trip loop exchanges two values on each latch. The fixed
one-trip counterpart makes a stale PHI distinguishable even with the
static loop witness path. The proof uses the header invariant and
synchronous steps for any trip count. The loop controls require separate
initialization, guard, body, backedge, progress, exit and frame evidence.
The mixed function uses an integer guard, `nnan G_FADD` with explicit
`preservesign` mode and a conditional global store. Forwarding the reload
must preserve the joined register and the observed bytes together.

Strict replay checks the complete proof or refutation against the two
snapshots and the reconstructed contract. The cache controls repeat the
dependent chain, remove each recorded premise in turn, change the
conclusion to totality and replay without the saved proof cache.
The Lean controls check arbitrary incoming values and edge facts.
Named controls and universal proofs replace sampling. The implementation
reuses GMIR bit operations, `Rel`, `MemRel` and the existing function
composition. It adds no target operation or package dependency. Reference
revisions are in the package record.

## CI reproduction

With the pinned AMDGPU `llc` on PATH, the matrix discovers both tests
through the logic family. The production test passes both snapshots of
each comparison to MachineVerifier before `gmir diff --forward` and
checks the results with strict replay.

```sh
lake build
lake env lean tests/PreISelComposition.lean
PYTHONPATH=tests:region-core/tests python3.13 -B -m unittest test_preisel_composition
```
