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
4. The importer checks the signature and retains the original instruction with a blocking effect.
   The function composer refuses endpoints requiring an extension.
   The program reader used for replay rejects the effect.
   The [capture comparison](inventory.md) also retains the opcode when no target profile is available.
   Stage B leaves v2 unchanged. No serialized extension list, evidence field or standalone rewrite supplies a checked instruction binding.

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
Under B09 the reason in `test_smin3` changes from the Stage A unknown opcode diagnostic to `missing-semantic-justification` because an instruction binding is still missing.
Both widths remain UNSUPPORTED. Unknown names retain `unmodeled-target-opcode` (B06).
No frozen expectation changes.
No function counterexample is enabled.
A checked interpretation must bind one choice per undefined register per original instruction, preserve frozen values, retain effects and justify the original operand order and widths.
The contract, checked application, replay identities and enablement belong to C, D, E and F respectively.

## Adding a pure operation

Add its `TargetOperation` to the owning family with its arity, scalar widths and Lean value.
Include the value sources in `lemmas` and declare the family tests.
Review the pinned target prerequisites and effects, and revise the model version when its meaning changes.
A shape or effect outside the declared class needs a reviewed interface change.
Keep the blocker until a checked application, endpoint binding and strict replay exist for that operation.
Do not add it to the generic opcode inventory.

GitHub CI discovers [the registry tests](../../tests/test_amdgpu_gmir.py) through the family and [the capture tests](../../tests/test_smin3.py) through the normal matrix.
With the CI environment, reproduce the focused checks from the root with

```sh
lake build
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v test_amdgpu_gmir test_smin3 test_families test_semantic_profiles
```

## Stage D

[Checked expansion](checked-expansion.md) now discharges the instruction-level blocker for the registered signed minimum.
The raw reader still blocks it. The function contract and the generic opcode inventory are unchanged.
