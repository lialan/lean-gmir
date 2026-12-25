# Phase 2.11 · From GMIR to a checked function claim

## One representation, explicit dependencies

The [profile resolver](../../integration/region_replay.py) reads both original functions. The representation comes from the validated SSA, legalization, bank and selection properties. An AMDGPU opcode and a register bank can both occur before instruction selection. The four profile requests retain their scope. Selected SSA still goes through the machine model and its physical register checks.

The [family registry](../../integration/families/__init__.py) owns the extension index. Each endpoint resolves its original instructions, including unchanged ones, before any lowering hook. [ComparisonContract/v3](migration.md) binds the two actual requirements and their union, the target environment, the admissible entry and the observations. Installed models are reported separately. A generic expression theorem may be shared. Applying it requires the exact extension ID, version, model digest and graph binding.

The [application checker](../../integration/families/_expansion.py) connects a pure target value to the existing GMIR program semantics. RegionCore continues to check graph, coverage, control and event obligations without AMDGPU rules. [Stage E's audit](results-E.json) follows the dependencies through region and instance keys, in-memory requests, disk caches, chunks, alignment, relation discovery, composition, refutations and replay. Each application directory keeps its own rewrite and certificate. Local cache hits are replayed. The top-level function proof is rebuilt.

## Worked example · RegBankCombiner

Use the [pinned captures](../../tests/gmir/fixtures/phase211-smin3) from LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`, gfx1250 Wave32. The CI reproduction from the repository root uses a fresh output directory.

```sh
lake build
pair=tests/gmir/fixtures/phase211-smin3
gmir=.lake/build/bin/gmir
"$gmir" diff "$pair/before.mir" "$pair/after.mir" --semantic-profile auto --forward --output .build/min3-example
"$gmir" replay --strict --evidence .build/min3-example
```

1. **Generic GMIR.** In `min32`, copies of the three input VGPRs define `%0`, `%1` and `%2`. The old function computes `%11 = G_SMIN %0, %1` and `%12 = G_SMIN %11, %2`. The observable copy writes `%12` to `$vgpr0`. The source has no extension.
2. **AMDGPU GMIR.** The new definition is `%12:vgpr(i32) = G_AMDGPU_SMIN3 %0, %1, %2`. Both sides remain bank-selected, unselected `gmir-v1`. Only the target requires `amdgpu-gmir-v1`. In `contract.json` the comparison is target-specific. In `min16` the three i32 copies are truncated before the operation and the result is sign extended.
3. **Checked interpretation.** The actual emitted instructions read slots (0, 1) and (3, 2). Slot 3 holds a fresh temporary. [smin3_steps](../../GMIR/AMDGPUGMIR.lean) establishes the exact `PureExpansion` application for every initial state, preserving unrelated registers and poison. Both nodes in `graph.new.json` retain the original instruction and model. Repeated reads of an undefined register share one choice for the entire instruction. Distinct instructions can choose separately. A frozen result stays fixed.
4. **Region proof.** The ordinary planner aligns the two chains and checks the generic region obligation with the same input and output ports. Inspect `instances.json` for the original text hashes and model, and `proof-plan.json` for application and root dependencies. Neither syntactic equality of the expanded terms nor a local certificate settles the function claim.
5. **Composition.** The checker binds the regions, entry and ordered observations in the function theorem. The frozen expectation is `PROVED` with scope `Function` for each width in `report.json`. The direction is `new_refines_old`. Reversing the files is a separate claim. For the wrong operand in F05 the required result is a checked function refutation. [Choice cases](smin3-functions.md) require a target execution excluded by every allowed source choice.
6. **Strict replay.** The checker validates the run index, manifests, original bytes and compiler identity, rebuilds the contracts and expansion obligations, audits the library and rechecks the region and function evidence. Expect `ACCEPTED` and two manifests for the real pair. An altered model, missing requirement, stale v2 contract or mismatched witness must fail replay. See [acceptance](acceptance.md) for CI status.

## Limits and trust

Trust the input capture, LLVM printing, Python parser, mapping of TableGen to the reviewed model, translation to Lean terms, Lean kernel and audited library. The [import boundary](checked-expansion.md#trusted-mir-import-boundary) describes each binding. Search and caches cannot certify a result. The independent signed-order, poison and repeated-pick theorems replace sample comparisons. No package or new ISA primitive is required.

The [sequential scope](../verification-scope.md) permits at most one AMDGPU wave. For a memory claim the contract must state that outside agents do not modify the memory read or observe intermediate writes. Global and LDS storage carry no implicit privacy. Volatile, atomic, fence, barrier and unknown effects stay visible and refused. State-dependent target operations still need their mode, execution or memory models. LLVM vector elements and hardware EXEC lanes remain distinct.

For the next operation follow [the pure operation procedure](semantic-extensions.md#adding-a-pure-operation). For old evidence follow [migration](migration.md).
