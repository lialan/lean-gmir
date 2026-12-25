# Phase 2.11 B · Target semantic extensions

## Scope and provenance

Stage B starts at `7b4e3e34e86e1830777639bc9770ec030d608269`.
A recursive tree comparison against the planning snapshot `e75b06c68ef09ecc7bbc88ac3f641b5fe5d5294d` found 22 differing paths.
They cover the nine Stage A paths, the GMIR import order, CI workflow, zero-fuzzing inventory, resize document and cases, profile baseline and acceptance tests, region program, symbolic bits, float and program code, and the two symbolic test modules.
The implementation uses the accepted trunk throughout.
Baseline counts and failures for this commit are **CI pending**.

The [family](../../integration/families/amdgpu_gmir.py) declares `amdgpu-gmir-v1`, version 1, for `gmir-v1`.
The [generic inventory](../../integration/opcodes.txt) stays at 283.
No CLI setting selects an extension.
A declaration can describe a value before there is a checked way to apply it.

## Resolution and trust

1. The [collector](../../integration/families/__init__.py) loads the fixed family directory in sorted order.
   `Family.operations` contains either generic operations or target value declarations.
   They share ownership checks with choices.
   The extension index refers to the owning families.
   The generic decoder, proof strategies and evaluator see only the generic view of the operation table.
   A target prefix identifies a namespace, never a value rule.
2. Generation and strict replay use [project](../../integration/region_replay.py).
   The [reader](../../integration/region_graph.py) validates the SSA, legalization, bank, selection and failed selection properties.
   It builds a profile from the embedded IR and scans the original parsed instructions before any family hook.
   The requirements in `graph.extensions` are sorted by ID, with a sorted distinct operation set for each model.
   A generic endpoint has an empty list, even on gfx1250.
   A mixed endpoint stays GMIR.
3. The model digest is SHA-256 over canonical JSON of the model declaration, operation descriptions keyed by name, pinned LLVM revision and named Lean source hashes.
   The full checker additionally covers the family loader, MIR import, all family files and Lean library through `dependencies.CHECKER`.
   Budget and proof strategy are absent from resolution.
   The compiler that wrote a particular snapshot is a separate dependency from the LLVM pin of the model.
4. The raw importer retains a blocking effect until the [application checker](checked-expansion.md) proves the exact expansion.
   The capture comparison in the [inventory](inventory.md) preserves the original opcode even without a target profile.
   [Contract v3](migration.md) and strict replay bind the original inputs and the checked application independently of caches.
   Serialized extension lists and standalone rewrites cannot authorize a target operation.

## Signed minimum

LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`, under `llvm/lib/Target/AMDGPU/`, defines `G_AMDGPU_SMIN3` in `SIInstructions.td:4732–4734,4886–4890`.
It has three ordered register reads, one result of the same type and no implicit or memory effect.
`AMDGPURegBankCombiner.cpp:518–559` constructs it from two signed minima.
`GCNSubtarget.h` defines `hasMin3Max3_16` for GFX9 and later.
This model requires amdgcn, gfx1250, explicit Wave32, a consistent profile with parse, execute and local proof capabilities, and scalar s16 or s32 (also spelled i16 or i32).
A flagged instruction, extra operand, implicit effect or memory annotation is outside the model.

[GMIR.AMDGPUGMIR.smin3](../../GMIR/AMDGPUGMIR.lean) uses the existing strict signed minimum twice on already chosen values.
Its poison theorem covers every operand and width.
The corresponding defined-bit chains in lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` are `Int16Ternary.element_min3_max3` and `MinMax.lane_chains`.
The read-only lean-rj-isa reference is `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`.
All use Lean 4.37.0. This value model adds no selected-machine rule, ISA claim or package dependency.

The real [captures](../../tests/gmir/fixtures/phase211-smin3) require no extension before the fold and exactly this extension afterwards.
B09 protects the generic reader. It must refuse a bare target operation without justification.
The integrated [function pipeline](architecture.md) now checks both widths, including [counterexamples](smin3-functions.md).
Unknown names retain `unmodeled-target-opcode` (B06).

## Adding a pure operation

1. Inspect the pinned TableGen description and the producing combiner. Record legal widths, operand and result shapes, implicit uses, effects, flags and subtarget conditions. Freeze the expected claims and refusals before implementation. Use this interface only for a pure single-result value with equally typed scalar register inputs under the family's target requirements. Keep operations needing FP modes, EXEC, memory or other state refused with a specific missing-model reason.
2. Define the value on already chosen `Value w` operands in the family Lean module. Reuse generic primitives and prove the intended bit-level interpretation and poison behavior. Prove the exact `PureExpansion` proposition, including execution, result and preservation of unrelated registers. The application renderer passes width, original input register numbers in order, then all step destinations in order, followed by two decidable premises for width and freshness. Permit aliased input numbers. See `smin3_steps` for the signature.
3. In [amdgpu_gmir.py](../../integration/families/amdgpu_gmir.py) add a `TargetOperation` with the name, arity, sorted widths, qualified Lean value, `steps`, `theorem` and `counterexample=True`. Remove any old family refusal specific to that operation once justified. Number operands from zero. Each step appends one slot. For SMIN3 the recipe is `(("G_SMIN", (0, 1)), ("G_SMIN", (3, 2)))`. Use at least two stable, exact generic steps with existing Lean semantics. The current binding needs a private temporary. A copy, trapping division, extra output, literal or rounding parameter needs a different reviewed interface.
4. List the Lean sources in `lemmas`, import any new module in the library, declare tests in `Family.tests` and update the family document. Review the extension version for semantic changes. The registry derives the model digest. Keep the generic inventory and central dispatch unchanged. Never infer support from a prefix or a previous certificate.
5. Exercise the actual production entry and strict replay. Check both sides with pinned MachineVerifier, including live-ins and physical widths. Cover both directions, a wrong operand, poison, separate undef uses, shared freeze and the same undefined register read twice in a proof and a refutation. Inspect choice placement across all derived steps. Add signature, feature, stage and effect refusals, a wrong expansion theorem, cache isolation, and resealed tampering with model and original operation. Register every test in the matrix and require function scope for claims. If discovery changes, document its formal basis and checker in [the inventory](../zero-fuzzing.md).

GitHub CI discovers [the registry tests](../../tests/test_amdgpu_gmir.py) through the family and [the capture tests](../../tests/test_smin3.py) through the normal matrix.
With the CI environment, reproduce the focused checks from the root with

```sh
lake build
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v test_amdgpu_gmir test_smin3 test_families test_semantic_profiles
```
