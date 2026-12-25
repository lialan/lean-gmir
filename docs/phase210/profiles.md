# Semantic profiles · ComparisonContract/v3

In the [Phase 2.11 RegBankCombiner example](../phase211/architecture.md), both endpoints are bank-selected `gmir-v1`.
The source needs no extension. The target uses `amdgpu-gmir-v1` for signed MIN3, so the function claim requires its model digest and target conditions.
Installed models alone leave generic comparisons target-independent. Both selected profiles retain the [machine checks](machine.md).
Use [the migration instructions](../phase211/migration.md) for v2 evidence.

## Phase 2.10 provenance

The stage base is `4153147ce438120a1e90705fca010c16c93646a9`.
The [ledger](ledger.json) uses the line numbers of the 2026-12-24 assignment.
Each data row and checkbox has one owner. Checks for A cover the GMIR pair
below. See the [final acceptance procedure](acceptance.md). [Stage F](machine.md)
adds the directed `gmir-to-machine` and `machine` profiles for selected SSA MIR. The [packing cases](packing.md)
retain their expected verdicts for C.

## Comparing snapshots

```sh
gmir diff before.mir after.mir --semantic-profile auto --forward --output result
gmir replay --strict --evidence result
```

Omitting the option selects `auto`. The same option is available on `pass`
and `offline`. An explicit `gmir-v1` still requires the same checks on each
snapshot. The ordinary two-direction diff checks two directed claims.
Standalone rewrite commands retain their existing statement protocol.

[Target GMIR extensions](../phase211/semantic-extensions.md) are dependencies of the base semantics.
The four profile requests stay unchanged.
[ComparisonContract/v3](../phase211/migration.md) binds these dependencies separately for each endpoint.
Regenerate v2 evidence from the original MIR. Registration alone gives no function verdict.

| Record | How to read the evidence |
| --- | --- |
| Representation | Each endpoint records GMIR and the SSA, legalized, bank selection, instruction selection and failed selection flags. |
| TargetProfile | `profile.old.json` and `profile.new.json` describe the actual machines. The contract binds both digests and exposes the machine fields used in reports. The target profile's worker header identifies the decoder and model pin. |
| SemanticProfile | Each endpoint names the GMIR version, value domain, shared entry, undef choices, FP, memory and implicit state policies. |
| ComparisonContract | `contract.json` binds the entry mapping, admissibility, ordered observations, events, relation, conclusion, execution scope, model versions, graphs and any memory and placement premises. `targetCompatibility` carries the previous compatibility result. |
| Proof fragment | `fragment` describes expression, acyclic CFG or loop structure and the presence of a memory part. Partitioning, solver budget and loop strategy cannot select an entry policy or change the observation. |

The `gmir-v1` pair consists of two SSA GMIR snapshots before selection. Each
can be before legalization, legalized, or legalized with register banks.
Bank assignment does not change generic instruction semantics. Missing flags,
bank selection without legalization, non-SSA, selected and failed selection
states stop comparison with a reason. The separate machine checks still
apply. A profile request cannot authorize a different machine or an unknown
instruction. A failed proof leaves the resolved contract in force.

[Stage B](entry-contract.md) introduced `gmir-entry-v2`. The two functions
share arbitrary defined bits for ordinary physical live-ins. Total additionally
requires all other inputs to be defined and the source to terminate. The
all-zero register file satisfies both predicates. Strict replay refuses
`gmir-entry-v1`, which allowed poison in ordinary physical inputs.
Claims are sequential within one execution context. The memory part records
the interference assumption and the byte observation. Its identifier is
`sequential-memory-v3`, including for a pointer-only contract.

## Identity and replay

The function proof or refutation, manifest, alignment and each bound instance
carry the digest of the complete contract. Function semantic keys normalize
graph positions. A generic statement key identifies its universally checked
local proposition. The persistent proof lookup also binds the semantic
dependencies of every requesting contract, including premises, observations,
machine profiles, mapping and model versions. This applies to initial and
subsequent requests. Chunk keys include the same dependencies, module text,
imports and checker digest. Graph positions and proof fragments are excluded
from local reuse. Each application checks its own binding and composition.
Strict replay derives the profiles, graphs and contract again from the raw
pair, checks the files and replays the evidence independently of these caches.
It refuses a v1 comparison contract. Regenerate from the original snapshots.

## Entry and evidence binding

The AMDGPU adapter derives physical origins from the entry block live-ins
and checks register units for tuple views. The two programs share one
defined value until the next definition. A dependent claim names
`entry:gmir-entry-v2`. This rule adds no facts about virtual live-ins,
region inputs, implicit definitions, undef operands or overflow.
Lean prints the ordered width and location pairs of the entry predicate
alongside the programs. The checker compares them with the raw derivation.
Replay checks both bindings before reporting a function verdict.

In-memory answers separate the semantic versions and stage flags of both
sides, machines, direction, conclusion, entry, execution, observations,
register mapping and memory policy. A disk lookup also retains the precise
requesting domains. Selected claims use a dedicated theorem and no generic
local answer. The extra disk restrictions may cost hits across functions.
The paired cold and warm study records the cost.

## Focused reproduction

Use Lean 4.37.0 and set `GMIR_TEST_PROFILE_LLC` to the AMDGPU-enabled llc at
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The tests use `LLC` when the
override is absent. No new package is required.

```sh
lake build
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v test_semantic_profiles
python3.13 -B tests/no_fuzzing.py
```

The pass regression feeds both verified dumps to diff and offline verification
and compares the entire contract and the replayed fields. Changing the target
stage to another reviewed stage and rebuilding the digests must fail at the
raw contract check. The subtraction regression requires a replayable function
refutation and checks cache reuse within one stage and isolation across stages.
