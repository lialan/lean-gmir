# Google code-verification reuse decision (task 2.0, row S07)

## 1. Decision

Do not add upstream code or an upstream Lake package to lean-gmir. Use the well-founded relational loop rule `relV4BlockSim_wf_loop` as a design reference only. Decomposition B re-states its shape and does not copy upstream code.

## 2. What was run

Copies in this repository: `docs/google-reuse/CountMaskB.lean` (decomposition B) and `docs/google-reuse/closure.py` (the import closure script). The commands below show the paths of the run.

All work is in `~/gmir/p2-work/task20/`. REPO is `/home/nod/workspace/lean-gmir/.claude/worktrees/phase02`. No file in REPO was created or changed. Lean is `leanprover/lean4:v4.37.0` (commit 8ace68f13a4e). The host has 32 cores.

```sh
. ~/gmir/bin/env.sh
W=~/gmir/p2-work/task20
REPO=/home/nod/workspace/lean-gmir/.claude/worktrees/phase02

# Step 1: clone (27.4 s wall)
cd $W && git clone https://github.com/google-deepmind/code-verification upstream
cd $W/upstream && git checkout d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979
cat arm64-semantics/lean-toolchain

# Step 2: import closure (script: $W/scripts/closure.py, reads `import` lines, resolves
# modules under arm64-semantics/ and third_party/iris-lean-675fa39d/)
cd $W/upstream/arm64-semantics
python3 -I $W/scripts/closure.py . Equivalence.Proofs.V4RelBridge x
python3 -I $W/scripts/closure.py . ProofLib.Core.V4.Core.IR,ProofLib.Core.V4.WP.Refinement,ProofLib.Core.V4.Shallow.Origins,ProofLib.Core.V4.WP.Algebra x

# Step 2: isolated compile under 4.37.0 ($W/iso, own lean-toolchain and lakefile.toml)
cd $W/iso
lake build ProofLib.Core.V4.Core.IR                     # smallest component
lake build ProofLib.Core.V4.WP.Refinement ProofLib.Core.V4.Shallow.Origins ProofLib.Core.V4.WP.Algebra
rm -rf .lake/build && /usr/bin/time -v lake build Extract.V4RelLoop   # clean, warningAsError = true
lake env lean src/Extract/Check.lean                    # #print axioms of the loop rules

# Step 3: decomposition A
cd $REPO
/usr/bin/time -v lake env lean tests/RegionLoop.lean    # 3 runs
/usr/bin/time -v lake env lean $W/CountMaskA.lean       # 3 runs, test (a) subset only
lake env lean region-core/lean/RegionCore/Simulation.lean   # library elaboration, 1 run each
lake env lean region-core/lean/RegionCore/Loop.lean

# Step 4: decomposition B
cd $W && /usr/bin/time -v lean CountMaskB.lean          # 3 runs; $W/lean-toolchain = v4.37.0
```

Logs are in `$W/logs-*.txt`. The full closure list is `$W/closure-V4RelBridge.txt`.

`CountMaskA.lean` is a copy of REPO `tests/RegionLoop.lean` lines 1–2, 20–184, 496–518 and 545–570 (section a, `mask14_fails`, `init1_fails`, `stuck_fails`), with `#print axioms` at the end. No proof text was changed.

## 3. Upstream facts

All items in this section were checked on the clone.

- Clone: worked. Commit `d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979`, commit date 2026-12-16. The checkout is 636 MB.
- `arm64-semantics/lean-toolchain`: `leanprover/lean4:v4.36.0`.
- Files: `RelV4BlockSim`, `RelV4Step`, `RelV4Sim`, `relV4BlockSim_seq`, `relV4BlockSim_wf_induction`, `relV4BlockSim_wf_loop` (line 697) and `relV4BlockSim_loop` (line 724) are all in `arm64-semantics/Equivalence/Proofs/V4RelBridge.lean` (1111 lines). No other file states the relational well-founded loop rule. `AsmCore` is a separate Lake package (`AsmCore/lakefile.toml`, zero dependencies). The V5 rule in `ProofLib/Core/V5/MidProg/Rules.lean` is one-sided WP; it was not used.
- The file uses the Lean module system (`module`, `public import`, `@[expose]`).
- Direct imports of `V4RelBridge.lean`: `ProofLib.Core.V4.Core.IR`, `ProofLib.Core.V4.WP.Refinement`, `ProofLib.Core.V4.Shallow.Origins`, `ProofLib.Core.V4.WP.Algebra` (ISA-agnostic), and `ProofLib.Arm64.V4.Arm64Abi`, `ProofLib.Arm64.V4.Arm64AtomBridge`, `Equivalence.Spec.Basic`, `Equivalence.Proofs.FnEquivAdequacy`.
- Transitive import closure of `V4RelBridge.lean`: 396 files, 403,366 lines (toolchain `Init`/`Std`/`Lean` not counted). By module name:
  - Arm64 ISA (`Arm64.*`, `ProofLib.Arm64.*`): 69 files, 115,369 lines.
  - Linux, process, syscall, ELF/object, VM (name match): 86 files, 77,730 lines.
  - Vendored Iris (`third_party/iris-lean-675fa39d`): 84 files, 38,483 lines.
  - Other: 157 files, 171,784 lines.
  The name match is a heuristic. The file counts per group are exact.
- Closure of the four ISA-agnostic direct imports only: 16 files, 9,294 lines. It still contains `AsmCore.Linux.State`, `AsmCore.Linux.Effects`, `AsmCore.Syscalls.Include.Abi` and `AsmCore.Process.Types`.
- Packages in `lake-manifest.json`: all are local `path` packages (`asm-core`, `arm64`, `prooflib-core`, `prooflib-arm64`, `arm64-testing`). There is no git package and no Mathlib. Iris is vendored source. `Equivalence` needs `prooflib-core` and `prooflib-arm64`, so it needs `arm64`.
- Compile attempt under 4.37.0 in `$W/iso` (own `lean-toolchain`, own minimal `lakefile.toml`, copies of the 16 files):
  - First try of `ProofLib.Core.V4.Core.IR` failed: `error: src/ProofLib/Core/V4/Core/IR.lean:10:0: unknown module prefix 'AsmCore'`. Cause: my lakefile did not list `AsmCore` as a root. After the fix it built (2 upstream files, 1,214 lines, 2.54 s wall).
  - The 16 ISA-agnostic files built with no change to upstream text: 3.74 s wall, 0 warnings.
  - `Extract/V4RelLoop.lean` = upstream `V4RelBridge.lean` lines 1–757 (sections 1–3) with 4 imports removed (`ProofLib.Arm64.*`, `Equivalence.*`), `ProofLib.Arm64.V4` and `AtomSep.ABI.V2` removed from one `open` line, and `end Equivalence.Proofs` added (754 lines). It built.
  - Clean build of all 17 modules with `warningAsError = true`: 4.64 s wall, peak RSS 488,352 KB, 0 warnings.
  - `#print axioms` for `relV4BlockSim_wf_loop`, `relV4BlockSim_loop`, `relV4BlockSim_seq`: `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `axiom`, no `native_decide` in the 17 files.
  - Time used on upstream compile work: less than 10 minutes.
- Arm64/Linux type leakage:
  - Sections 1–3 have no Arm64 type. Section 4 (lines 758–1111) uses `arm64V4Arch`, `Arm64EnvCtx`, `Arm64CallCfg`, `Arm64FnLowerSoundTerm`.
  - The loop rule statement has the parameter `onExitB : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop`. `V4Arch` (in `ProofLib/Core/V4/WP/Refinement.lean`) has the field `wpSyscall` ("whitelisted Linux syscall"). So Linux process types leak into the rule even without Arm64.
  - The state of the rule is fixed: V4 IR (`V4Fn`, `BlockId`, `List Val`) and byte memory `MemState` with 64-bit addresses, in separation logic (`IpmLogic`, `wpBlockTerm`). A GMIR state cannot be substituted without a new V4 front end.

## 4. Decomposition A against decomposition B

A = `RegionLoopTest.countMask_refines` / `countMask_total` (REPO `tests/RegionLoop.lean`, test a). B = `CountMaskB.countMask_refines` / `countMask_total` (`$W/CountMaskB.lean`). Times and RSS are measured with `/usr/bin/time -v`, 3 runs each, one host, no other load control.

| Item | A (ours) | B (Google style) |
|---|---|---|
| Dependent modules | `RegionCore.Simulation`, `RegionCore.Loop` (2 files, 509 lines). Full `RegionLoop.lean` also imports `RegionCore.Alignment` (3 files, 649 lines). | None. Prelude `Init` only. |
| Upstream lines ported | 0 | 0 copied. About 39 lines (`RelBlockSim`, `RelStep`, `relBlockSim_wf_loop`) written after the upstream shape. |
| Lines written for the proof | Test (a) + 3 negatives: 226 lines (`CountMaskA.lean`). | 464 lines: 120 copy of our own machine model, 39 rule, 40 summaries and composition, 141 `count_mask` instance, 91 negatives, 33 header. |
| Axioms of main theorems | `propext, Classical.choice, Quot.sound` | `propext, Classical.choice, Quot.sound` (rule alone: `propext, Classical.choice`) |
| Compile time (wall) | Subset: 0.39–0.41 s. Full `RegionLoop.lean`: 0.60–0.63 s. Library from source (1 run): Simulation 0.26 s, Loop 0.23 s. | 0.33–0.34 s (whole file, no library) |
| Peak RSS | Subset: 362–381 MB. Full file: 382–396 MB. | 376–384 MB |
| Same observation (`Eq` on `BitVec 32`) | yes | yes |
| Same invariant (`HdrEq`) | yes | yes |
| Same negatives (mask 14, init 1, stuck counter) | yes | yes. Also `mask14_summary_fails` (proved), a `#guard_msgs`-checked `decide` failure, `stuck_no_relBlockSim`, `stuck_rank_fails`. |
| Same termination requirement (`toNat k` at header) | yes, for `countMask_total` only. `countMask_refines` needs no measure. | yes for `countMask_total`. B also needs the rank for `countMask_refines`. |
| Same statements | yes | yes, against copied definitions of `Machine`, `FunctionRefines`, `FunctionTotal`. They are not the REPO constants. |

Facts from the table:

- B's relational simulation is total: the rule gives "both sides return" (upstream: big step on A and total-correctness WP on B). It cannot prove the default conclusion for an old side that does not return. A proves `spin_refines_vacuous` without a measure. B cannot.
- B's gain is the split into one summary per side plus value-only relational obligations. The loop rule itself is about 25 lines of well-founded induction. A already has the same induction (`returns_of_cuts`, `returns_of_measure`).
- No measured gain in time or memory. All differences are below 0.3 s and 35 MB. Most RSS is the Lean process base load (about 340 MB for a library file).

Plan rule check for each upstream component:

- `V4RelBridge` rule as code: adds no new axiom. Not maintainable as a dependency: it needs a modified extract of an upstream file (a fork), 16 support files with Linux process types, and V4 IR state types. No repeatable gain. Result: design reference only.
- `ProofLib/Core` V4 files: compile on 4.37.0 without change. They model V4 IR and byte memory, not GMIR. No use for P2. Not adopted.
- `Equivalence` package, `Arm64`, `ProofLib/Arm64`: not adopted. They need 69 Arm64 files and 86 Linux/process files in the closure.
- `AsmCore` layering: design reference only (unchanged from the plan).

## 5. Minimal reproduction

```sh
. ~/gmir/bin/env.sh
W=~/gmir/p2-work/task20
# B (no repository needed)
cd $W && lean CountMaskB.lean        # needs $W/lean-toolchain = leanprover/lean4:v4.37.0
# A
cd /home/nod/workspace/lean-gmir/.claude/worktrees/phase02 && lake env lean $W/CountMaskA.lean
# Upstream rule under 4.37.0
cd $W/iso && rm -rf .lake/build && lake build Extract.V4RelLoop && lake env lean src/Extract/Check.lean
```

Each command prints the `#print axioms` lines and no error. `iso/src` holds the 16 copied upstream files and the extract; it needs no network.

## 6. Limits

- The full `V4RelBridge.lean` was not compiled, on 4.36.0 or 4.37.0. Its closure needs about 400,000 lines, including the Arm64 packages. Only sections 1–3 with Arm64 imports removed were compiled.
- The upstream toolchain 4.36.0 was not used for any build.
- The import closure counts `import` lines with a script. It does not run Lake. Module groups "Linux/process" come from a name match.
- B is on the abstract machine of test (a) only. B was not done for GMIR programs, for the fused 2-to-1 loop (test b) or for the Phase 1 shape (test c).
- B uses copies of the REPO definitions. A REPO import was not allowed for B. The statements are textually the same, but not the same Lean constants.
- `tests/RegionComposition.lean`, `GMIR/Simulation.lean` and `GMIR/Total.lean` were read. They have no `count_mask` theorem. They were not timed.
- Time and RSS are from 3 runs (library files: 1 run) on one host. They are not a benchmark. Small differences are noise.
- The upstream license (Apache 2.0) and the vendored Iris license were not reviewed. A design reference does not need them.
