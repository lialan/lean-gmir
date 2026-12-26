# Phase 2.11 D · Checked expansion of pure target values

The stage base is `93f7202bd86002482ff820fb35dd1721e402b06b`.
Relative to the planning snapshot `e75b06c68ef09ecc7bbc88ac3f641b5fe5d5294d`, the base adds 122 files and changes 60.
This includes the Phase 2.11 freeze, registry and [v3 contract](migration.md), gfx1250 corpus, workflow, profile, symbolic verification and test changes.
Counts and failures for the base are **CI pending**.
[Results](results-D.json) follow the [frozen cases](cases.json) without changing the 283 generic operations.

## From an instruction to a theorem

The [registry](../../integration/families/amdgpu_gmir.py) declares the value, ordered generic steps and expansion theorem together.
Each step reads numbered slots, first the original operands in MIR order and then prior results.
For `G_AMDGPU_SMIN3 a,b,c` the first `G_SMIN` reads slots 0 and 1. The second reads slots 3 and 2.
The final definition retains the original SSA identity. The intermediate name includes the original instruction, opcode and a digest of the model requirements, profile, compiler identity, reads and result types.
Both rows keep the original source line and belong to the same instruction.
Each carries the original opcode, instruction and model in `semanticOrigin`.
The v3 endpoint, region, instance, application and root record the extension dependency even when the local theorem uses only generic operations.
The registry refuses single-step expansions because they lack a temporary to carry this identity in the graph content digest.

The [application checker](../../integration/families/_expansion.py) renders the value from the original operands and the code independently from the actual generic rows using the ordinary program renderer.
The [PureExpansion](../../GMIR/PureExpansion.lean) proposition names the opcode, width, destination, private temporaries, value and code.
[The signed minimum proof](../../GMIR/AMDGPUGMIR.lean) checks s16 and s32, freshness, successful execution, the resulting value and preservation of all other registers.
A missing theorem, an unrelated opcode, unsigned steps or swapped inputs cannot discharge this application.
Lean checks every occurrence and its axiom dependencies before the generic planner sees the graph.
Replay reconstructs the same obligations from the snapshots. A generic rewrite certificate alone cannot authorize an expansion.
When the replay has no certificates, the adapter still checks the compiled library before accepting an expansion.

`smin3_signed` checks the bit operation against integer order through `smin_toInt`, and `smin3_poison` proves strict propagation.
`smin3_repeat` holds for every shared pick. For any larger signed bound, `smin3_wrong_bound` exhibits a target choice outside all source choices.
These general proofs replace sampled comparisons.
The [pin and arithmetic references](semantic-extensions.md#signed-minimum) are unchanged, including Lean 4.37.0, lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` and lean-rj-isa `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`.
The model uses existing GMIR primitives and adds no selected ISA semantics or package dependency.

## Trusted MIR-import boundary

* Trust the supplied snapshot or compiler capture, LLVM's printed MIR and the Python parser, including register identities, SSA, bank and stage properties, explicit operands, flags, implicit effects, control flow and observations. MachineVerifier checks the production fixtures. Lean does not validate LLVM's parser or the compiler's implementation.
* Trust the mapping from the pinned TableGen instruction and combiner to the reviewed Lean value. The closed resolver reads each original endpoint before projection and checks amdgcn GMIR, gfx1250, explicit Wave32, profile consistency, capabilities and the LLVM model pin `37a1706d0eac1774701a0a44d9fb4fa542f56fde`. Supplied text is interpreted at that pin. Compiler captures additionally require a matching recorded compiler commit, trusted capture and no failed pair check. The capture binds the compiler identity separately from the semantic model.
* Trust the graph builder, SSA numbering, choice placement and Lean renderer to associate these operands and effects with this instruction. `derived` checks ownership and contiguity. `ChoiceProgram.uses` allocates one pick per original instruction and undefined register on first read, and reuses it across steps. Separate instructions can choose independently. Each freeze has its own stable result. The theorem quantifies over all already chosen values, including aliases.
* Trust the Lean kernel, audited library and allowed axioms. The generated application checks the precise sequence of generic instructions. A successful application establishes the local value interpretation. Stage D stopped at local justification. [Stage F](smin3-functions.md) connects checked expansions to ordinary function composition, refutation and strict replay.

Category 1 accepts only the signed minimum above, with one integer result and three equally typed register reads.
The importer refuses flags, extra or implicit operands, writes and memory annotations on the operation.
Other memory and ordering effects stay in the graph under the existing [sequential scope](../verification-scope.md).
No memory or concurrency claim follows from this proof.
Category 2 refuses floating median, clamp and floating minima and maxima without a target floating-point mode model.
Category 3 refuses READANYLANE and the ballot intrinsic without wave execution state, and BUFFER_LOAD without execution and buffer memory semantics.
For each unsupported model the projected instruction keeps its original unknown effects and events and gains a specific blocking reason.
An identical pair under the same target conditions still reports `NO_GMIR_CHANGE` without a function claim.
A changed pair reports `UNSUPPORTED` with the missing model.

## Reproduction

The matrix discovers the [family checks](../../tests/test_smin3_expansion.py) in group 12.
D06 inspects both choice programs for F08 through F13 at both widths after strict replay of the graph evidence.
Generic controls exercise proved and refuted function claims and strict replay on a shared frozen pick. They receive no F credit.
The same module checks identical and changed inputs for D07–D13 and D16, including replay and the buffer memory event.
It also replays identical s32 target snapshots in isolation with no region certificate or function claim.

The [frozen D16 case](cases.json) requires a pure integer target operation with no enabled model.
Phase 2.11 used `G_AMDGPU_SMED3`, as recorded in the [baseline inventory](inventory.md).
The later [Med3 stage](../families/amdgpu_integer.md#integer-medians) added a checked signed median for s16 and s32 on gfx1250 Wave32.
The D16 and [region alignment](../../tests/test_region_alignment.py) controls now use `G_AMDGPU_SMAX3`, which still has no enabled model.
For D16, `changed_SMAX3` must report `UNSUPPORTED` with `target-model: G_AMDGPU_SMAX3: no enabled extension for this operation`.
The identical pair `same_SMAX3` must report `NO_GMIR_CHANGE`.
Strict replay must accept both results without a function claim.

In the CI environment with `LLC` set to the pinned compiler, run the Phase 2.11 checks

```sh
lake build
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v test_smin3 test_amdgpu_gmir test_smin3_expansion
```

For a focused regression covering D16, region alignment and the checked medians, run the following after the build.

```sh
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v \
  test_smin3_expansion.Boundaries.test_d16_reproduction \
  test_smin3_expansion.Boundaries.test_missing_models \
  test_smin3_expansion.Production.test_unsupported_changes_and_identical_programs \
  test_region_alignment.Projection.test_banks \
  test_amdgpu_med3.Production.test_functions
```
