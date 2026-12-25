# Phase 2.11 · Target-specific GMIR semantic extensions

The stage A baseline is `94e40790e6559ec59116a99195c927a2c3d48e32`.
The [inventory](inventory.md) records the comparison with the planning snapshot, the current behavior and the compiler captures.
The [case list](cases.json) freezes the expected outcomes **before any product change**.
Stage A leaves the verifier, schemas, proof library, caches and generic opcode universe unchanged.

## Contract and scope

Validate the representation of each original function from its properties.
Resolve the base semantics, machine environment and required extensions independently.
A bank-selected instruction can still be pre-ISel GMIR.
Only `G_AMDGPU_SMIN3` at scalar widths 16 and 32 on AMDGPU gfx1250 Wave32 is in scope for enablement.
Keep the four requests `auto`, `gmir-v1`, `gmir-to-machine` and `machine`.
Keep the [instruction families](../families.md) and a single generation and replay pipeline.
RegionCore stays independent of target rules.

The directed claim is behavioral inclusion of the new function in the old one under the same admissible physical inputs.
Keep poison, undef, freeze, progress, divergence, events and the [sequential scope](../verification-scope.md).
For a memory claim the contract must explicitly assume no outside changes to the memory read and no outside observation of intermediate states.
No address space implies privacy.
Volatile, atomic, fence, barrier and unknown memory effects remain blockers with reasons.
LLVM vector elements, EXEC lanes and waves remain distinct.
No new selected instructions, register allocation, assembly, approximate FP, concurrency or other opcode batch belongs here.

## Ordered deliverables

| Stage | Spec | Work and exit condition |
|---|---|---|
| A | §3 | Audit the actual trunk, identify all four assumptions and seven paths, record counts and failures separately, freeze §§4–9 and reproduce the function limit on two real compiler transformations. |
| B | §4 | Extend the closed family declarations with a reviewed, versioned `amdgpu-gmir-v1` model. Derive canonical requirements from original instructions. Reject duplicate owners, unavailable models, stages, shapes, capabilities and targets. Registration alone conveys no interpretation. |
| C | §5 | Bind endpoint requirements separately in ComparisonContract/v3. Keep generic and selected policies. Validate compatible environments across all four GMIR combinations. Reject v2 with a version diagnostic and request regeneration from original MIR. Document migration. |
| D | §6 | Prove the pure expansion and apply it to the actual operands. Preserve signedness, order, flags, effects, original identities, choice sharing and compiler requirements through projection. Document trusted import and model-specific refusals for categories 2 and 3. |
| E | §7 | Separate generic theorem reuse from application identity through all evidence and cache layers. Reconstruct requirements independently in replay. Rebuild ordinary hashes in each of the twelve mutation classes and reject inconsistent proof and refutation evidence. |
| F | §8 | Integrate signed MIN3 in the ordinary function path. Use both real captures, MachineVerifier on both sides, observable outputs and symbolic counterexamples. Require each frozen boundary refusal and strict replay for every claim. |
| G | §9 | Reconcile stage records, applicable light and heavy CI jobs, historical coverage and paired resource measurements. Explain every lost proof or refutation with a regression for each soundness correction. Keep the generic and selected contracts within scope. |

C and D may proceed together after B, then E and F together.
Each implementation stage records its own outcomes in `results-STAGE.json`.
Use `NOT RUN`, `PASS`, `FAIL` or `BLOCKED` and identify the CI run for each success.
G compiles `acceptance.md` from these records.
The phase also owes `architecture.md`, `semantic-extensions.md`, `migration.md`, `summary.zh-CN.md` and updates to the family and profile guides.
Show a worked path from generic GMIR through target GMIR, checked interpretation, region proof, function composition and replay, and how to add another pure operation.
Report both revisions, decisions, changed paths, trust boundaries, completed and open IDs, results, cache isolation, mutations and historical deltas.

## Reading the freeze

One stable ID names each obligation in [cases.json](cases.json).
The section identifies its owner, and the fields are expectations only.
A change requires a recorded reason from the pinned LLVM source or the contract.
Do not read this list as verifier input or use names to select semantics.
The 134 rows include cross-cutting checks as well as concrete comparisons.

| Section | IDs | Meaning |
|---|---|---|
| 4 | B01–B15 | Resolution, capabilities and rejection. |
| 5 | C01–C15 | Endpoint sets in source/target order, policies, schema, migration and selected controls. |
| 6 | D01-s16, D01-s32, D02–D16 | Lean justification, choice semantics, effects and missing models. BALLOT denotes the pinned intrinsic. |
| 7 | E01–E09, E-T01–E-T12 | Reuse and isolation, plus independent resealed mutations of both kinds of claim. Vary every field in `applicationDependencies` for isolation. |
| 8 | F01–F15 at each width, F-B01–F-B11, F16–F18 | Directed function comparisons, boundary negatives and acceptance checks. The two compiler identity negatives are separate. |
| 9 | G01–G22 | Build, source audit, family and profile tests, evaluator, dedicated suites, matrix and historical comparisons. |

`RESOLVED` specifies the exact representation or dependency result.
`IDENTICAL`, `REUSE` and `NO_REUSE` refer to the indicated comparison or application.
`LEAN_CHECKED` requires a kernel-checked general result.
`REQUIRED` and `COMPARE` require the named check and recorded evidence.
`REJECTED` is a validation refusal with a reason, `REPLAY_REJECTED` requires strict replay to fail, and `NO_FUNCTION_CLAIM` forbids either function verdict.
A product `UNSUPPORTED` row must retain the named reason category.
Use validation negatives for malformed inputs that cannot be legal production pairs.
Keep invalid input distinct from missing semantics and inconclusive search.

The F matrix expects ten proofs and five refutations per width.
In F06 the generic side uses unsigned minima, so the comparison needs no unsigned target operation.
In F08 two instructions choose independently.
In F11 and F12 one target instruction reads the same undefined register twice, including across its expansion.
Check the choice binding directly in D06 because two independently chosen minima can have the same range as one shared minimum.
F09 and F13 distinguish one frozen value from two.
F07 and F15 compare propagation and introduction of signed overflow poison.
A single result cannot be counted again for another profile request, a warm cache or replay.
The acceptance floor is four independent proofs and four independent refutations with both widths in each class.
It does not waive any matrix row.
Timeout, UNKNOWN, REGIONS_ONLY, NO_GMIR_CHANGE and local certificates supply no function credit.

The Stage A review of the notation corrected `u` to `IMPLICIT_DEF` before the freeze.
Pinned LLVM `llvm/include/llvm/Support/TargetOpcodes.def:56–59` permits a different value on each use.
The [choice contract](../phase26/choices.md#implicit_def) groups reads by original instruction and register.
The draft spelling `G_IMPLICIT_DEF` would choose at the definition and could trigger an ambiguous-use refusal, defeating F08 and F13.
No expected verdict changed.

Use only formal discovery under [the project rules](../zero-fuzzing.md).
No probing inputs, candidate pools, precomputed witnesses, actor runtime, new axioms or unchecked solver conclusions.
Check a candidate on the exact programs and contract in Lean and keep applicable strategies available after a rejected candidate.
Stage A adds named compiler fixtures and no discovery function.

GitHub CI owns test execution.
Keep every new test in the ordinary matrix and preserve the original records and dependency identities.
For §9, compare each function and direction, record every metric in the freeze for both builds and separate cold from warm cache results.
Require no new unsound claims, strict replay failures or material unexplained performance changes.
Record incomplete or unavailable checks explicitly.

See the [worked example](architecture.md), [extension procedure](semantic-extensions.md#adding-a-pure-operation), [migration](migration.md), [acceptance records](acceptance.md) and [Chinese summary](summary.zh-CN.md).
