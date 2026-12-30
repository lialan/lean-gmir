# Verification scope: sequential and single-wave

This document sets the boundary of Phases 2.6 to 2.9. It is the authority for the
question "does this phase cover it?". The phase plans and the agent instructions refer to
it. It changes no verdict, no theorem and no acceptance identifier.

Phases 2.6 to 2.9 verify one execution context. Its upper limit is one AMDGPU wave. No
mandatory acceptance item of these phases needs a second wave, a scheduler or a
concurrent memory model.

## Layers

| Layer | Subject | Owner | Phases 2.6 to 2.9 |
| --- | --- | --- | --- |
| 1 | Target-independent GMIR semantics: integers, floating point, poison, `undef`, `freeze`, immediate UB, value choices, sequential memory, control flow, regions, alignment, relations, composition, function refinement, certificates and strict replay | lean-gmir and RegionCore | In scope |
| 2 | One AMDGPU wave: Wave32 and Wave64, VGPR, SGPR and AGPR, EXEC, VCC, SCC and MODE, divergence and reconvergence, cross-lane operations, MFMA and WMMA, register allocation, instruction scheduling in one wave, asynchronous memory requests, wait counters, local effects of synchronization instructions | Mainly lean-rj-isa, lean-rj-arith and the AMDGPU support that exists | Stay compatible. Do not implement the layer |
| 3 | Several waves: scheduling and interleavings, interference, shared LDS, workgroup and cluster synchronization, split and named barriers, memory visibility and consistency, order of concurrent atomics, buffering protocols, deadlock, fairness and liveness | A future independent phase | Out of scope |

RegionCore has no knowledge of a wave, of EXEC or of an address space. A rule that needs
one of them belongs to an adapter or to layer 2.

These three words are different things:

- An **LLVM vector lane** is an element of a fixed-length vector value. Layer 1 has its
  complete semantics: lane poison, choices that lanes share, and reductions.
- A **hardware lane** is one position in the EXEC mask of a wave. It belongs to layer 2.
- A **wavefront** is an execution agent. Relations between wavefronts belong to layer 3.

## An operation across lanes of one wave

Pre-ISel verification can describe an individual cross-lane read at one
dynamic instruction of one Wave32. The AMDGPU adapter needs the same
convergence event, the EXEC mask, the consuming hardware lane and a source
value map indexed by hardware lane. The source of `readfirstlane` is the
lowest active lane. For `readlane` all active lanes must agree on the
selector. Both the consumer and the selected source must participate. A
missing source, empty mask or unjustified selector supplies no result.
The adapter must establish this context separately for each execution.
Moving a read through a change in EXEC needs evidence for both events.

The scalar GMIR capture does not supply that context. Both reads retain a
blocking effect. An LLVM vector index, a workitem X coordinate or a
Wave32 feature alone cannot identify the source. This local operation
adds no scheduling, inter-wave or memory semantics to RegionCore.

## What a verdict states

The direction stays `Behaviors(Target) ⊆ Behaviors(Source)`, under the
[contract of Phase 2.6](phase26/refinement.md) with its rules for UB, poison, choices,
divergence and observations. The claim is about sequential execution of one context.

A verdict makes no claim about an arbitrary concurrent environment. Example:

```text
Source:  store A; store B
Target:  store B; store A
```

If `A` and `B` do not overlap, both programs leave the same final memory. The sequential
claim can be `PROVED`. Another wave can observe the state between the two stores, so
this proof is not a proof of concurrent correctness.

Rules for each claim with a memory access:

1. The contract names its interference assumption: no other agent changes the memory that
   the function reads, and no other agent observes an intermediate state. The assumption is
   a part of the evidence identity (28G06, 28D12).
2. The assumption is a condition of the claim. It is not a fact about the program. Do not
   infer from an address space that global or LDS memory is private.
3. No command, report or cache turns a sequential proof into a concurrent claim (28D13).
4. A valid sequential optimization is not refused because concurrent semantics do not
   exist yet.

Two kinds of nondeterminism are independent. A **value choice** (`undef`, `freeze`,
unspecified bits, NaN payload, permitted fusion) is a part of the behavior of one program and is in
scope. A **scheduling choice** selects the agent that takes the next step. It
belongs to layer 3, and no value choice models it.

## Phases

| Phase | Keeps | Clarified |
| --- | --- | --- |
| 2.6 Semantic foundation (released) | Behavioral refinement, poison, UB, `undef`, `freeze`, correlated choices, flags, division and shifts, branches and PHI, multi-result operations, bit composition, function composition, strict replay | Its choices are value choices. The accepted stages and records stay closed |
| 2.7 Integer GMIR | Contextual and path facts, PHI edges, supported loops, integer and fixed-point arithmetic, vectors and reductions, composition, coverage, performance with F26-058 | Vector lanes are in scope. EXEC and physical wave execution are layer 2, except for support that already has its own proof |
| 2.8 Sequential memory | Pointers, objects, address spaces, alignment, alias, loads and stores, extension and truncation, indexed access, forwarding, partial overlap, endianness, observable memory, fixed-length bulk operations, cross-region composition, supported loops, counterexamples, strict replay | The memory model is sequential memory in one execution context, with a named interference assumption |
| 2.9 Floating point | Formats, constants, NaN choices, signed zero, rounding, denormals, arithmetic, comparison, FMA and FMAD, extrema, conversions, fast-math flags, vectors, loads and stores, joint observations, strict replay | Floating-point memory uses the sequential model of 2.8. A theorem without production support does not complete an item |

## Effects that have no model

Volatile accesses, unknown calls and unknown memory effects keep their conservative result: a function claim that
depends on one of them gets no verdict, with the reason. An atomic access has a model with one thread: a load, an operation
and a store, without a write of another agent before, between or after them. A claim can prove a change of the calculation only
if both sides keep the same accesses, with equal orderings and synchronization scopes and in the same order. A load after an
atomic access sees the value that the same thread stored. That is correct for one thread, and it can be wrong with other
threads. The field `atomics` of the result shows each verdict that depends on this reading
(see [atomic accesses](supported.md#atomic-accesses)). A fence or a barrier has no synchronization semantics here: a
function claim can prove only that both sides keep the same fences and barriers, with equal attributes and in the same order
(see [the preservation tier](supported.md#operations-without-a-bit-exact-meaning)), and a function that also has a memory
access or a call gets no verdict. Never remove the operation, never treat it as a pure calculation, and never move an access
over it without a proof.

Some older statements about one instruction or one slice, for example the
[target tactics](reference.md), prove an exact event trace of a volatile
access or one opaque step. They keep their stated assumptions. They are not function claims
and they say nothing about another agent.

## Information that memory interfaces keep

Later work must be able to reuse the memory operations of Phase 2.8. Where it is
practical, keep for each access: the kind, address space, object identity, byte offset,
size, alignment, read or write footprint, execution guard, program order, identity of the
original instruction, and the memory attributes with their ordering.

An internal access is not automatically an observable event. Do not require the source and the
target to have equal lists of internal accesses: this would refuse correct
forwarding, elimination and combination of accesses. If a field is not
practical, record it as a gap. A complete wave contract is not a condition for the acceptance of Phase 2.8.

## Abstractions that must stay

`NMachine`, `Outcome`, `SetRefines`, `BehaviorRefines`, `TargetSim` and `Judgment` in
[Behavior.lean](../region-core/lean/RegionCore/Behavior.lean) are the base for later concurrency work. Keep the event logs,
the divergence behavior, the `progress` obligation and the general nondeterministic step, also where the present GMIR model does not use them.

## Deferred to multi-wave verification

| Requirement | Reason |
| --- | --- |
| Concurrent readers and writers, interference between waves | Needs a scheduler and more than one agent |
| Order, visibility and coherence between waves, memory consistency proofs | Needs a concurrent memory model |
| Atomics as communication, also floating-point atomics (`G_ATOMICRMW_F*`) and reductions across waves | The result depends on the order of the agents |
| Workgroup and cluster synchronization, split and named barriers, barrier completion | A protocol property |
| Double and triple buffering | A protocol property |
| Deadlock, fairness, liveness | Needs assumptions about the scheduler |

## Planned architecture for layer 3

```text
MIR
  → Region extraction
  → Verified region contracts
  → Extraction of interaction events
  → Quint specification
  → TLC / Veil
  → Lean refinement bridge
  → RegionCore.BehaviorRefines
```

Quint models the interactions between agents. Lean keeps the semantics of the
calculations, the local correctness and the final composition. The bridge must prove the relation between
the concrete Lean machine and the abstract Quint model. TLC checks finite state spaces, Veil and Lean prove invariants and refinement, and Apalache is an optional symbolic backend.
A successful finite model check is never a `PROVED` verdict.

Until that phase starts, Quint, Veil, TLC, Apalache and Manyanlib are not dependencies of the build or
of CI, and the Lean toolchain stays at 4.37.0.

## Status of dependency markers

The documents of [Phase 2.9](phase29/README.md) were written as drafts on an earlier base. Read their
`WAITS FOR` markers with this table.

| Marker | Status on 2026-12-22 |
| --- | --- |
| `WAITS FOR 2.6 C2` | Out of date. C2 is accepted and released with Phase 2.6. The formal stages of Phase 2.9 must connect these operations to the production entry points, with function verdicts and strict replay |
| `WAITS FOR 2.7 A`, `WAITS FOR 2.7` | A reviewed draft exists on `main`. It is satisfied when the formal stage A of Phase 2.7 is accepted |
| `WAITS FOR 2.9 A3` | Out of date. The formal stage A of Phase 2.9 closes it ([floats.md](families/floats.md)) |
| `WAITS FOR 2.9 D1`, `WAITS FOR 2.9 D2` | Correct. Vectors and sequential memory. D2 does not include atomics |
