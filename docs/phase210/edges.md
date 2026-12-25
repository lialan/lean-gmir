# Phase 2.10.4 · Contracts across control flow

Stage E starts at `25b332bb5176a5ec5e8e42c4382b2294b26664bf`.
The [function contract](entry-contract.md) is derived from both raw snapshots.
Under `gmir-entry-v2` an ordinary physical live-in supplies arbitrary defined
bits shared until redefinition. The predicate is inhabited by the zero file.
A register at a cut has only the facts that reach that cut. The checker
composes all-state simulations before applying the function entry predicate.
A local certificate cannot establish a function result on its own. Refutation
still requires a legal entry and a kernel check of both original programs.

## Edge evidence

[Composition](../../integration/region_compose.py) proposes register pairs,
constants, guard inversions and a relation at each block. The memory path
also proposes a memory relation. The [edge checker](../../integration/region_edges.py)
reconstructs every outgoing outcome in simulation order. Each row of
`edgeProofs` binds a predecessor, source and target branch slots, both guards,
the common successor and both parallel PHI assignments. A conditional has
two rows even when its targets coincide. Each incoming bundle is selected
by its actual predecessor. Relabeling and register renaming require their
own proofs back to the raw programs. Returns check the tag and observed
locations and, for memory, closure of the memory relation.
The [packed store](packing.md) has one return block. Its `edgeProofs` is
`[[]]`, reconstructed from the same programs during strict replay.

For a predecessor with final relation D and an edge to block t, Lean needs

```
D(old, new) ∧ guard(old) ⟹
  G(t)(transfer(oldPhi, old), transfer(newPhi, new))
```

The step chain supplies D. [edge_sound](../../GMIR/Simulation.lean) proves
the register implication even without the guard. The [terminator rules](../../GMIR/EdgeContract.lean)
require each edge separately and check guard refinement or its complement.
Contextual facts additionally use `Jump.Carries` and the checked PHI reasons
in `joins`. Each memory case uses its own final register and memory relations.
`memoryTerm_sound` uses the taken guard to transfer the memory relation.
A source path already proved undefined by an overlap has no outgoing obligation.
The [sequential scope](../verification-scope.md) requires no outside changes
to relevant memory or observation of intermediate effects. This includes
global and LDS addresses and implies no privacy. Effect refusals are unchanged.

For a loop, external entries and latches establish the same header relation.
Every exit establishes its own successor relation. The [loop record](../../region-core/python/region_core/graph/loopdoc.py)
binds these three duties to separate sets of edges. Synchronous progress and
the additional rank for total correctness retain their existing proofs.
Strict replay regenerates all transfers and checks the same function theorem.
Earlier Composition revision 5, MemoryComposition revision 11 and RelationSet
revision 9 records are refused. The corresponding revisions are now 6, 12
and 10. The function input policy and observations are unchanged.

## Reuse

The in-process universal local theorem is indexed by policy and exact rewrite,
including all hypotheses. Persistent region records also bind the checker,
the statement, the sorted contract domains and the rewrite digest. The
premise record names the given output count, division and partial-result
conditions. The rewrite itself identifies those outputs. Each contract
domain binds the semantic profiles, entry premises, observations and model.
A reused proof still needs its application to the current registers and
guards checked. Chunk records bind the domain, module source and exact
import keys. The top module is always rebuilt. Strict replay checks the
single-file derivation independently of both caches. Reuse requires equality.
There is no heuristic weakening of premises.

## Reproduction and expected results

The test matrix discovers both files below. Run from a built checkout with
the pinned LLVM `llc` on PATH and the normal CI environment.

```sh
lake build
lake env lean tests/RegionEdgeContract.lean
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest test_edge_contract
```

| Named regression | Required outcome |
| --- | --- |
| Single block, diamond with PHI, counting loop, sequential store loop | PROVED with strict replay |
| Swapped predecessor values | REFUTED |
| Introducing signed overflow, or replacing zero by XOR of a possibly poison value with itself | REFUTED at the defined input `0x7fffffff`. Adding 1 with nsw gives poison in bb.1 even after AND with 255. |
| Different masks on an unreachable arm | Function proof |
| Missing latch proof or another predecessor's PHI | Reject composition or replay even after resealing |
| Whole blocks and instruction cuts | Same program digests and same restricted function proposition |
| Different given count, contract domain, policy or module premises | Cache miss |
| Partial EXEC | Preserve the mask and inactive destination across the cut. Active lanes use the actual intermediate values. |

[addPair](../../GMIR/Bridge/Edge.lean) connects two instances of the existing
[Wave32 add](machine.md) by equality of live register mappings and the
predecessor's register, control and memory relation. It requires no new
definedness at the cut. Hardware lanes are independent of LLVM vector
elements. The two-add composition is a Lean theorem. The [selected SSA
adapter](machine.md) retains its single-block scope and its own strict replay.

The LLVM source pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.
The compatible Lean 4.37.0 references are lean-rj-arith
`30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` and lean-rj-isa
`df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`. E reuses the existing arithmetic,
memory and ISA semantics without a package dependency. No corpus counts or
inventory rows change. CI pending.

For an exit duty, `blocks` lists predecessors that leave the loop.
The successor and the true or false slot belong to the transfer. An inverted
guard can exchange slots even with one common destination. An unconnected
local certificate supplies no transfer. The chunk `.premises` file names the
domain, source and import keys already hashed into the cache key. It detects
missing or altered records. It adds no new premise to a theorem.
