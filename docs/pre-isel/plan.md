# Pre-ISel verification

Stage A fixes the workload before changes to semantics. The [baseline](baseline.md)
identifies the accepted product. [Scope](scope.md) defines the populations and
[coverage.json](coverage.json) binds every classification to the frozen artifacts.
[Acceptance](acceptance.md) tracks the duties and [limitations](limitations.md)
records blockers.

## Order and ownership

| Stage | Work and evidence |
| --- | --- |
| A | Capture the pinned passes twice, verify both sides, index whole functions, freeze expectations and run the measurement job. No change to the checker, semantics or dependencies. |
| Bint, Bvec | Reproduce historical gaps. Cover shifts and saturation, masks, rotates and funnels, bit counts, flags, carry and borrow, multi-result operations, arbitrary widths, fixed vectors, packing and cross-region uses. Preserve shared choices, poison and freeze. |
| 21-B, 21-C, 21-Ubyte, 21-Med3, C | Reuse the [opcode batch](../gfx1250/plan.md), starting with target checks, scans, unsigned bytes and medians. C accounts for the complete addendum, including ternary min/max, packed conversion, scalar multiplies and carry-producing MAD. |
| Dfp, Dround | Audit Phase 2.9. Separate format and environment failures from missing semantics, proof search and composition. Cover exact scalar and vector arithmetic, fused operations, conversions, comparisons, min/max families and rounding. |
| E | Audit Phases 2.8 and 2.10. Cover pointer casts and arithmetic, aliasing, permissions, bounds, alignment, overlapping accesses, extensions, packing, splitting and forwarding across regions. Keep resource descriptors separate. |
| F | Compose full functions across users, blocks, simultaneous PHIs, branches and loops. Check reachability of witnesses, predecessor facts, loop initialization, preservation and exits. |
| G | Check intrinsic IDs and their contracts, starting with workitem.id.x, groupstaticsize, readfirstlane and readlane. Account for EXEC and source lanes where required. |
| Close, H | Reconcile the separate records, close outstanding requirements and review all baseline deltas, replay, performance and limitations. |

B through E can proceed independently after A. F, G and the closing stages
follow in order. Each stage records its own `results-STAGE.json` and
`limitations-STAGE.md` here. Close and H integrate them. Preserve the A files.
Any correction to an expectation needs a recorded reason from pinned LLVM or
the comparison contract, with both the original and corrected requirement.

Use the existing family modules and the [Phase 2.11](../phase211/) registry.
The unified importer, proof search, Lean kernel and strict replay own every
decision. Audit the actual baseline before extending a family. Freeze positive,
negative and refusal controls before implementation. Validate with general
theorems, Lean-checked complete cases or named regressions in the CI matrix.
The [formal discovery inventory](../zero-fuzzing.md) applies to all stages.
An instruction that lacks semantics must remain visible with its blocker.
