# Phase 2.9 D acceptance index

Run from the root of the isolated lean-gmir checkout. The integration base is
`78fa1a8f9cbdf6036d05abd098d2de3dc2ff97d7`. The candidate is the working tree selected by
`.build/phase29/D.files` until the driver assigns a commit. The stage base in [forms.json](forms.json)
identifies the earlier freeze. See [the inventory](README.md) for the model pin, source blobs,
target features, capture compiler and compatibility checks. Lean and Lake use [lean-toolchain](../../lean-toolchain)
and [lake-manifest.json](../../lake-manifest.json). [targets.json](targets.json) fixes the executable
and input digests and the expected results for the pass captures and demonstrations.

## Reading the evidence

[ledger.json](ledger.json) retains the expectations and prior evidence. D is **NOT RUN** there.
Only a successful final run produces `.build/phase29/D-ledger.json` for this candidate.
The 58 IDs have 216 subcases. The final reader keeps G separate and joins A, B, C and D by
case ID. A passing negative test can have a refused function. A required refutation needs
a function theorem and an accepted strict replay with the same inputs.

- The [coverage registry](../phase26/coverage.json) links the frozen 866 forms and 7,470 capture
  records. The 822 mandatory forms keep their original denominator. Each typed program goes
  through the MachineVerifier, projection and Lean type checking in
  `test_float_inventory.Compiler.test_mandatory_programs`. The reader requires both proved
  and refuted functions involving each mandatory opcode. Each entry of `opcodeCoverage`
  separates the list of typed programs from indices into `observations`. An opcode occurring
  in a function does not imply a theorem for every shape or every use of the opcode.
- `observations` gives both input hashes, target, reason or function claim, strict result,
  checker dependencies and output location. Batch time covers generation and strict replay
  together. A shared batch contributes its time once. The test logs give the times for
  non-production checks. The process costs of the dedicated performance runs are separate.
- The [historical pair](vectors-memory.md) remains ambiguous in the original MIR in both
  directions. The previous refutation assumed that `s16` was f16 and that `0x7c01` had
  to become `0x7e01`. The conversion may retain that NaN. The typed f16 and bf16
  round trips refine to a copy. The reverse transformations admit extra results.
  The original F01 record remains available with the narrower disposition in 29D04.
- [Sequential scope](../verification-scope.md) governs every memory claim. Memory and
  registers are observed jointly under the explicit interference assumption. LLVM vector
  elements have no EXEC semantics. Volatile, atomic, barrier, fence and unknown effects
  prevent a verdict. [Memory](../phase28/memory.md) describes the extra witness checks.

## Reproduction

The review precedes the sole long run. The verifier invokes `bash .build/phase29/check-D.sh`
once. Its log is `.build/phase29/D.gate.log`. The first evidence line identifies the fresh
`D-gate.*` directory under `.build/phase29`. The script and `D-env` there in the phase
directory specify paths, arguments, thread settings and time limits. The matrix uses 16 jobs,
two Lean threads by default and separate main and heavy groups. The commands and outputs
are grouped as follows.

| Checks | Location relative to `.build/phase29` |
| --- | --- |
| Formal discovery, inventory, registered production requests | `D-gate.*/discovery.log`, gate log |
| Complete trunk build, trust, tests, forgeries, strict replay | `D-regression/build.txt`, `D-gate.*/trust.log`, `D-regression/jobs`, `D-regression/{main,heavy}/*.log`, `D-gate.*/claims` |
| Standalone arithmetic equivalence and resource use | `D-gate.*/arithmetic.log` |
| LLVM inputs, actual captures and commands | `inputs/*.{ll,mir}`, `inputs/compiler.json`, `inputs/commands.json` |
| Raw diff and strict replay output, including rejection diagnostics | `D-captured/NAME`, `D-captured/NAME.replay` |
| Workload denominators and per-function changes | `D-gate.*/comparison.txt` |
| Integer, cold, warm and partial-change runs and their strict replays | `D-gate.*/perf/runs.json`, `D-gate.*/perf/usage` |

For example, after input preparation these commands reproduce one comparison in a new directory.

```sh
source .build/phase29/D-env
d=$(mktemp -d .build/phase29/trip.XXXXXXXX)
.lake/build/bin/gmir diff .build/phase29/inputs/trip.before.mir .build/phase29/inputs/trip.after.mir --forward --output "$d/out"
.lake/build/bin/gmir replay --evidence "$d/out" --strict
```

[Capture preparation](capture.py) runs the AMDGPU prelegalizer combiner and legalizer
on gfx1100 and the AArch64 prelegalizer combiner on IR. The expected refinements are
extend/truncate elimination, separate multiply and add for `G_FMAD`, and extend/truncate
elimination respectively. Their mutants negate the result or subtract the addend. The
MachineVerifier checks the originals and mutants. The gfx1250 `reading` input records
a separate denormal observation. [Results](results.py) reads both streams and checks each
claim against the saved evidence and independent replay.

The 81 historical pairs come from `/home/nod/gmir/p2-work/corpus5`. Prior measurements are
in `prior/{corpus,perf,d28,release}`, with their own run identities. They predate the
integration base. Each function counts once per pair. The changed denominator excludes
unchanged and incomparable rows. The narrower denominator requires a mandatory opcode in
either body and includes unresolved types. Empty shares are N/A. Lost and contradictory
claims require investigation. [Performance](performance.py) reports wall time and peak RSS.
The arithmetic dependency is used only in the bridge check. Its [standalone clean build](arith-build.json)
took 23.7 seconds with Lean 4.37.0. Production has no added Lake dependency. A cumulative
checkout comparison cannot isolate the cost of that package. No percentile is inferred.

## Focused checks and demonstrations

`lake env lean tests/RegionFloatUnary.lean` enumerates exactly the members of
`List.finRange 65536`. Lean checks completeness and uniqueness. The executable audit
compares classification, negation and absolute value to a field decode. The focused run
found zero differences for each format. The counts follow LLVM FPClassTest bit order.

| Format | sNaN | qNaN | −inf | −normal | −subnormal | −0 | +0 | +subnormal | +normal | +inf |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| f16 | 1022 | 1024 | 1 | 30720 | 1023 | 1 | 1 | 1023 | 30720 | 1 |
| bf16 | 126 | 128 | 1 | 32512 | 127 | 1 | 1 | 127 | 32512 | 1 |

The retained `29D09.samples` key now refers to named regressions and checked rules under
[formal discovery](../zero-fuzzing.md). Binary and ternary coverage is finite and non-exhaustive.
[The independent oracle](../../tests/float_reference.py) uses exact rational arithmetic and
integer square-root comparisons, with ties to even at the destination precision.
`Reference.test_exact_finite_ledger` checks eight operation families by kernel reduction.
It excludes nonfinite operands and NaN results. Choice sets, NaN payloads, flags and
denormal modes have separate tests. No oracle result authorizes a production verdict.

| Pair and function | Expected function result and distinguishing observation |
| --- | --- |
| scalar, `fuse_witness` and `fuse_witness_without` | PROVED with contraction, REFUTED without. The product of `0x3f800001` and `0x3f7ffffe` plus −1 has fused residual `0xa8800000`. |
| scalar, `add_plus_zero_f32` | REFUTED. Adding +0 changes −0. |
| scalar, `trip_f16` | PROVED. A copy retains a permitted NaN encoding. |
| joined, `add_zero_lane_two` | REFUTED. Lane 2 differs between +0 and −0. |
| joined, `fuse_load_f32_f16` | PROVED. An extending load preserves the narrow access and the resulting register. |

## Findings and trust

Python remains responsible for parsing, profile and type selection, projection, binding
and reconstruction. Replay checks both program sides, the exact theorem and its dependencies.
The memory witness restrictions narrow admission before the Lean check. Solver models are
candidates only. The external root equivalence proof, LLVM pass runs and reference oracle
are independent checks. The product continues to use the same Lean arithmetic and sequential
memory implementations. The trust audit and content-identified library check run in the matrix.

The following numbers use the F29 prefix except where indicated. Earlier gate scripts
belong to their original stages. The corresponding checks run through the final matrix.

| Findings | Disposition and reproduction |
| --- | --- |
| 007, 009, 010, 011, 012 | Inventory comparison test, corrected BF16 rounding expression, specific compiler failure, CPU-qualified exclusion and complete flag control in `test_float_inventory` and `float_captures`. |
| 008, 039, 042, 043, 056, 060, 078, 083, 084, 106, 113 | The required shared regression runner selects the complete matrix once, including range facts. The three Lean files run through the owning test classes. Slow groups use the shared runner's limits. |
| 036, 038, 041, 045, 050, 051 | Quoted environment attributes, numeric format checks, immediate positions, actual conversion environment, scalable rejection and conversion graph identity. See `test_float_env`, `test_region_convert`, `test_region_arith` and `test_float_modes`. |
| 044 | [ArithmeticBridge.lean](ArithmeticBridge.lean) proves equality for every input with the read-only revision `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`. |
| 054, 059, 061, 066, 070, 079 | Preserve division guards under NaN observation. Check refusal reasons, lowering per function and entry-block live-ins in the production tests. |
| 077, 080, 081, 085, 087, 088 | Third operand in `RegionResize.lean`, compiler-bound joins, both widened-branch refutations at 16777217, capture compiler identity, chain limits and exact replay inputs. |
| F28-082, 095, 096, 097, 098 | Address dependency worklist, registered reader case, checked historical counts (38 split into 31/4/3 and 62 of 409), local prior evidence and an AFN-specific reason. |
| 099 | The earlier Chinese delivery summary is an archived response. The repository keeps the English [Phase 2.8 evidence](../phase28/acceptance.md). |
| 103, 104, 105, 107, 108, 109 | See [memory forms](vectors-memory.md) and `test_float_joined`. The f64 to f16 store has one conversion on this target. The combiner folds two minimum subnormals to bit pattern 2. Unresolved intermediate flushing remains open. Flag permission is checked with memory and per format. |
| 110, 111, 112, 114 | Updated the format and memory limits. Two stores can distinguish split NaN choices. A shared NaN is also checked against the reference state. |
| W1, W2, W3 | Regression cases in `test_memory` cover insufficient read extent, caller attributes and an unproved flat-to-local aperture. |
| 102 | The four `shared_fmad` observations require function refutations and strict replay. See the argument below. |
| 126, 129, 137, 138 | `AddressEnd` checks the declared frame extent, a short object, a path avoiding the short load, a resealed witness taking that load and the aperture check on used and unused casts. `Reader` distinguishes scalar and vector pointer access attributes from function attributes. |
| 127, 133 | The preflight hook exercises all comparison and ledger readers with retained outputs. Generation and replay times are both required for captures. |
| 128, 130, 131 | The unary audit states the scope of the theorems. Unresolved choices carry individual site reasons, including integer conversions. `AddressEnd` has a heavy group. |
| 134, 135, 139 | `test_float_joined` checks resealed changes to the shared FMAD witness and the general solver after rejection of the bound. The source test states the universal bound. |
| 136 | `test_choice_reasons_by_site` keeps the flag label when a rewrite expression contains a colon. The program decoder still checks the expression grammar. |

### Shared source choice

For F29-102 the old instruction reads the same undefined register three times.
The product and the sum use the same choice within each lane.
[The bound](../../GMIR/FPSquare.lean) compares rounding the square with the
representable magnitude of the input. Completing the square gives an upper
bound of one half on the deficit of the rounded square relative to that magnitude,
plus one minimum normal for a possible flush. Rounding the sum cannot reach
a finite f32 value at or below −1. The proof also covers nonfinite inputs.
The checker reduces both programs at the returned observation for every permitted
environment and source choice. Independent registers and separate MIR reads can
choose zero and −1 separately. The negative controls also cover the reachable
shared result −0.25.

### Shared runner

F29-132 and its duplicate F29-140 belong to the external verifykit runner, as do F29-056 and F29-084.
Its main list uses `--slots`. Its heavy list runs separately with the same job
limit but without that option. This checkout calls the prescribed runner unchanged.
