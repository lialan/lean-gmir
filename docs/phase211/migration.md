# Phase 2.11 C · Migrating comparison evidence

## Regenerate from MIR

New function comparisons and strict replay use [ComparisonContract/v3](../../region-core/schema/ComparisonContract.v3.json).
This applies to GMIR comparisons, GMIR to selected MIR and selected MIR to selected MIR.
A v2 contract has no record of which original operations required a target model.
Strict replay refuses it before comparing checker identities or loading local proof records, with this diagnostic.

> ComparisonContract/v2 evidence is obsolete, regenerate from the original MIR for ComparisonContract/v3

The v2 schema remains available for inspecting historical documents under their original interpretation.
There is no upgrade by relabeling JSON, supplying empty dependencies or resealing hashes.
Keep the old evidence for its historical record. Recover the original pair including the embedded IR, machine properties and target attributes.
Regenerate each requested direction with the same inputs and capture conditions.
For a forward comparison of supplied files, use a fresh directory.

```sh
gmir diff before.mir after.mir --forward --semantic-profile auto --output result-v3
gmir replay --strict --evidence result-v3
```

Repeat the original `pass` or `offline` command for evidence that needs its capture provenance.
If the originals are missing, the old evidence cannot establish a v3 claim.
Standalone rewrite certificates keep their own statement protocol. A certificate for a generic expression cannot establish an application to an original target instruction by itself.

## Reading a v3 comparison

The four profile requests remain `auto`, `gmir-v1`, `gmir-to-machine` and `machine`.
A bank assignment and a target opcode both leave pre-selection GMIR in the GMIR representation.
Validated stage properties determine the representation. The base semantics and the models actually used determine target dependence.
Selected semantics still require their physical register mapping, frame and machine checks.

| Field | Meaning |
| --- | --- |
| `availableExtensions` | Installed models in the closed family registry and all operations they declare. Availability alone grants no permission to execute an instruction. |
| `source.semanticExtensions`, `target.semanticExtensions` | Requirements collected separately from each original function before family hooks. Each endpoint lists only the operations it uses. |
| `semanticExtensions` | The canonical union required for the function claim, including unchanged code. The contract digest binds both a proof and a refutation to that union and to the two endpoint lists. |
| `targetCompatibility.statements` | Target-specific when a required extension or selected semantics is involved. A purely generic comparison stays target-independent even with installed target models. |
| `targetCompatibility.status` | The independent machine comparison. Differences in target, features, wave size, ABI, layout, modes or model block a function claim. |

An extension record contains its ID, positive version, model digest, required capabilities and operation names.
Lists are sorted and duplicate-free. An ID has one identity and an opcode has one owner.
The schema checks the union and consistency with the declared inventory. Strict replay derives the inventory and both endpoint lists again from the reviewed registry and original snapshots.
The [AMDGPU registration](semantic-extensions.md) also checks CPU, features, Wave32, compiler pin and capabilities.

For the [combiner captures](../../tests/gmir/fixtures/phase211-smin3), the before side requires no extension.
The after side requires `amdgpu-gmir-v1` for `G_AMDGPU_SMIN3`.
Reversing the pair exchanges those lists. Both directions require the same model at function scope.
The raw reader retains `missing-semantic-justification` until the [checked expansion](checked-expansion.md) succeeds. See the [worked comparison](architecture.md) for the resulting function claim and strict replay.

## Binding through the pipeline

The adapter keeps the original instruction owner, opcode and single-operation model in `semanticOrigin` on each derived graph node.
Both lowering and projection reconstruct this field from the pre-hook owners.
The semantic digest retains it when printed origins are dropped. Structural matching compares model identities even for generic derived operations.
The graph schema adds this optional field. The region, coverage, instance and proof-plan schemas advance their revisions for mandatory dependency records.

Each region side records the dependencies of its covered and read-only nodes. A local instance binds their union.
A generic statement template can have no extension dependencies even when its application needs one.
The proof plan records the application dependencies, the models of unchanged context blocks and the whole-function union at the root.
Applications using contextual facts or independently planned steps conservatively bind the enclosing domain.
Replay rebuilds the graphs, checks ownership and local bindings and reconstructs the proof plan before accepting the claim.

`gmir-v1` still uses bits or poison, instruction-scoped undef choices, shared defined physical inputs under `gmir-entry-v2`, and the same register mapping.
The new program refines the old one with ordered exits and events in one execution context of at most one wave.
Memory accesses retain `sequential-memory-v3` and the explicit `no-other-agent` premise.
No address space becomes private by assumption. Volatile, atomic, fence, barrier and unknown effects remain unsupported.

## Revisions and checks

The implementation base is `2a9bd91c975d5d2a76cd3a60d68cdedf6fc8cf17`.
Its tree differs from the planning reference `e75b06c68ef09ecc7bbc88ac3f641b5fe5d5294d` at 140 paths.
The 118 additions include the gfx1250 freeze and Phase 2.11 A and B. The 22 edits include CI, family collection, import, graph construction, replay, symbolic verification, documentation and tests.
The [frozen cases](cases.json) and generic opcode inventory are unchanged.
The LLVM pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.
Read-only Lean 4.37.0 references are lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` and lean-rj-isa `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`.
This change introduces no new arithmetic or machine semantics and adds no package dependency.

CI pending for the stage base and [C01–C15](results-C.json).
The named tests use the fixed LLVM captures, selected-MIR controls, memory comparisons and evidence mutations.
The family declaration adds `test_contract_v3` to the CI matrix.
