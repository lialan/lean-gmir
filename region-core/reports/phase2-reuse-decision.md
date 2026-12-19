# Phase 2 reuse decision: Tacit and `google-deepmind/code-verification` (row S07)

This file is the record for acceptance row S07 of `~/gmir/02-region-simulation.md` (section 8):
"the comparison with Google is reviewable; the GMIR default build does not download an Arm64 proof library or an AMDGPU dependency; if reuse is chosen, versions and an axiom audit are included".

Code state: commit `24af73b`, toolchain `leanprover/lean4:v4.37.0` (`lean-toolchain`).
All facts about Tacit and about the Google repository come from the plan, not from the external pages.
Each external claim names its plan section ("plan §2/…" means section 2 of `~/gmir/02-region-simulation.md`).
This report did not open the external pages.

## 1. Decision

| Source | Reused | Not reused | Plan section |
|---|---|---|---|
| Tacit write-up | The structure only: the target statement is fixed first, the relation can differ at each cut pair, and ordinary (unchanged) code also needs a proof. The default conclusion is the Tacit-style one: the guarantee holds when the old program returns (`source_returns_implies_target_returns`). | The read-set rule and the black-box call rule (decision G5: not adopted in this phase, because GMIR in this phase has no memory and no calls). No Tacit code: the plan names no Tacit code to reuse. | plan §2 "Tacit 的切点如何落到我们的场景"; §2 "两套结论要写在不同字段"; §1.2 G2, G5 |
| `google-deepmind/code-verification` (snapshot `d0650dd`, `arm64-semantics`) | Nothing as code. `V4RelBridge` (`RelV4Sim`, `relV4BlockSim_wf_loop`, `relV4BlockSim_loop`) is a design reference for the proof decomposition. `AsmCore` is a reference for the layer split (definitions, proof library, tests). | `Equivalence` is not a default Lake dependency (it depends on `prooflib-arm64`). `V4RelBridge` imports the Arm64 ABI, so it is not used directly. `ProofLib/Core` and the V5 loop rules: only in an optional experiment. `AsmCore`'s process model has ELF/Linux semantics, so it is not a wave state. | plan §2 "Google DeepMind 的框架值得用到哪一层" |

The plan states the rule (plan §2, "小任务 2.0"): adopt a component only if it adds no trust, is maintainable and gives a repeatable gain. If only the algorithm is borrowed, record it as a design reference, not as reused upstream code.

Small task 2.0 (the isolated 4.37.0 experiment on `count_mask`, output `docs/google-reuse.md`) was not run.
`docs/google-reuse.md` does not exist in this worktree (`ls docs/google-reuse.md`: "No such file or directory").
So the decision above is the plan's default decision, not a result of a measured experiment.
The plan says that a failed or missing experiment does not block the own implementation (plan §2, "小任务 2.0").

Labels that the plan puts on Tacit claims (plan §2 "Tacit 的切点如何落到我们的场景"):

- "covers the fallback path": **our inference**. The write-up only says that the fallback jumps back to the re-read in the original code. It does not show how the proof handles that path.
- "exact specification": **our inference**. The write-up only says that the two sides each prove the same pre- and postcondition description.
- Use of an algorithm instead of an agent that reads source: **our design choice**. The write-up only shows an agent that reads source (plan §2 "实现上的结论").
- The plan states that the public material does not show that the complete Tacit system equals a package of the Google repository (plan §2, Google subsection, first paragraph).

## 2. Layer-by-layer comparison

"External" is the method as the plan describes it. "lean-gmir" was checked against the code at `24af73b`. `RegionCore` sources are in `region-core/lean/` (`lakefile.toml:16-18`, `srcDir = "region-core/lean"`).

| Layer | External method (as the plan describes it) | lean-gmir Phase 2 | Where |
|---|---|---|---|
| Target statement | Fixed before the proof: what the caller can see. The guarantee holds for calls on which the original program returns (plan §2 Tacit subsections). | Default: `FunctionRefines`: for each admissible input, if the old machine returns `o`, the new machine returns `o'` with `ObsRel o o'`. For GMIR: `Program.Refines`, all inputs, including poison values. | `region-core/lean/RegionCore/Simulation.lean:170`; `GMIR/Program.lean:148` |
| Cut points | Function entry, call sites, loop headers and returns are paired (Tacit, ICU case, plan §2). The plan proposes that an algorithm or agent proposes cut points (plan §2 "实现上的结论"). | Abstract: `CutObligation` over an index type `ι` with relation `V i` and a rank; an alignment graph of arcs with a decidable `progressOK`. GMIR pipeline: one cut pair per block entry (block-aligned programs, same block count on both sides; see `phase2-acceptance.md` S05). | `RegionCore/Simulation.lean:214`; `RegionCore/Alignment.lean:24,32,117`; `GMIR/Simulation.lean:736,774` |
| Relations at cuts | A relation for each cut pair; can contain registers, memory, conditions and future observations; a register can correspond to memory (plan §2 table, rows 2–3). | Abstract: `Relation` is a conjunction of typed atoms over an old and a new reader. GMIR: `Rel` = kill set + refinement pairs `(w, old, new)` + old/new constants. Every listed pair is `old ⊑ new` (refinement, not equality). No memory in GMIR. The untrusted composer proposes `Rel` by a forward data-flow fixed point. | `RegionCore/Relation.lean:44,84`; `GMIR/Simulation.lean:30,41`; `integration/region_compose.py:8-16,505` |
| Loop handling | New loop: an invariant connects the pointer in a register to the pointer that the original re-reads from the stack, with a fast path and a fallback (plan §2). Google V4RelBridge: aligns k iterations with 1 iteration (plan §2 Google table). | Abstract: `LoopProof` (guard, body, progress, backedge, frame, exit) gives the default conclusion with no measure. 2-to-1 and fallback shapes are proved for abstract machines only. GMIR pipeline: the relation at the loop header block is the invariant (fixed point of the composer); `Program.refines_of_blocks` uses lock step (`returns_of_lockstep`). | `RegionCore/Loop.lean:64,149`; `RegionCore/Simulation.lean:263`; `GMIR/Simulation.lean:774-778`; `phase2-acceptance.md` S05, S10 |
| Termination / total conclusion | Tacit: guarantee only for calls on which the original returns; non-termination is not covered (plan §2 "两套结论要写在不同字段"). | Default conclusion needs no termination measure (`returns_of_cuts`, `LoopProof.refines`). Optional `total_on_admissible_inputs` = old side returns on all admissible inputs + default conclusion (`FunctionTotal`). For GMIR, old-side termination comes from a `TermFacts` rank `(stage, counter, pos)` that Lean decides (`Program.countdownOK`); `region_rank.py` proposes it and is not trusted. Note: plan §2 line 95 says "pure loops additionally require termination in this phase"; the code requires termination only for the optional conclusion, which matches plan §6.2 (line 574). | `RegionCore/Simulation.lean:179,224`; `RegionCore/Loop.lean:169,181`; `GMIR/Total.lean:29,437,671`; `integration/region_rank.py:1-8,189` |
| Proof transport | Acceptance binds the theorem to the real rewritten bytes, checks it in Lean and checks the patch separately (plan §2 table, row 1). | Kernel only (`decide +kernel`), decision G1. `region_program.render` writes one Lean file; Lean prints both programs back and Python compares them with the bound graphs. `--compiled` uses `native_decide` and never gives `PROVED`. | `integration/region_program.py:318,444,457,466,581-596`; `region-core/reports/phase2-transport.md` §Selection (line 109) |
| Trusted base | Lean check plus a separate patch check (plan §2). For Google: `Equivalence` depends on `prooflib-arm64` (plan §2 Google table). | Lean kernel; axioms limited to `propext`, `Classical.choice`, `Quot.sound` (pipeline rejects others). Trusted Python: MIR reader, capture, graph projection, `region_program.py`, strict replay. Not trusted: alignment, relation discovery, `region_compose.py`, `region_rank.py`, `relfind.py`. No external Lake package. | `integration/region_program.py:492,592-593`; `region-core/reports/phase2-acceptance.md` "Trust boundary"; `lake-manifest.json` |
| Counterexamples | Not described in the plan sections for Tacit or Google. Not verified for the external method. | Kernel-checked function-level refutation: `Program.refutes` runs both programs from one concrete entry state; `Program.not_refines_of_refutes` gives `¬ Program.Refines`. Rendered by `render_refutation`. | `GMIR/Refute.lean:54,60`; `integration/region_program.py:499,520` |

## 3. Checks

Setup for every command:

```
cd /home/nod/workspace/lean-gmir/.claude/worktrees/phase02
. ~/gmir/bin/env.sh
```

All commands are read-only. They were run on 2026-12-19 at `24af73b`. Full output is in `~/gmir/p2-logs/s07-*.log`.
`lake build --no-build RegionCore GMIR` printed "All targets up-to-date (171 jobs)" (exit 0), so the checks read current `.olean` files (`~/gmir/p2-logs/s07-nobuild.log`).

### 3.1 `RegionCore` imports no `GMIR` module and no hardware model

`tests/Imports.lean` loads only the given roots and prints `env.header.moduleNames`.

```
lake env lean --run tests/Imports.lean RegionCore > ~/gmir/p2-logs/s07-imports-regioncore.log   # exit 0
grep -v -E '^(Init|Std|Lean)(\.|$)' ~/gmir/p2-logs/s07-imports-regioncore.log
grep -c -E '^(GMIR|AMDGCN)' ~/gmir/p2-logs/s07-imports-regioncore.log
```

Observed: 684 modules. 678 are `Init`, `Std` or `Lean`. The other 6 are:

```
RegionCore.Simulation
RegionCore.Alignment
RegionCore.Coverage
RegionCore.Loop
RegionCore.Relation
RegionCore
```

`GMIR`/`AMDGCN` count: `0`. The source imports agree: `region-core/lean/RegionCore.lean:1-5` and `RegionCore/{Alignment,Loop,Relation}.lean:1` import only `RegionCore.*`.

### 3.2 The default GMIR library imports no Arm64 proof library and no AMDGPU model

`lakefile.toml`: `defaultTargets = ["GMIR", "RegionCore", "gmir"]`; libraries `GMIR`, `AMDGCN`, `RegionCore`; executable `gmir` (root `Main`). No `[[require]]`.

```
lake env lean --run tests/Imports.lean GMIR > ~/gmir/p2-logs/s07-imports-gmir.log   # exit 0
grep -v -E '^(Init|Std|Lean)(\.|$)' ~/gmir/p2-logs/s07-imports-gmir.log | grep -v '^GMIR'
grep -c '^AMDGCN' ~/gmir/p2-logs/s07-imports-gmir.log
grep -i -E 'aarch64|arm|amdg|x86|mips|wave|prooflib|asmcore' ~/gmir/p2-logs/s07-imports-gmir.log
```

Observed: 2562 modules. The only module outside `Init`/`Std`/`Lean`/`GMIR.*` is `RegionCore.Simulation`. `AMDGCN` count: `0`. No `prooflib`/`asmcore` module. The target-named matches are in-tree modules of this repository:

```
GMIR.AArch64
GMIR.WaveExit
GMIR.X86
GMIR.Mips
GMIR.AMDGPUState
Lean.Meta.Tactic.Grind.Arith.Linear.LinearM   (false match on "arm")
```

What these are: `GMIR/AArch64.lean` (177 lines) has bf16 NaN-choice fold lemmas. `GMIR/AMDGPUState.lean` (116 lines) and `GMIR/WaveExit.lean` (230 lines) have small bit-vector lemmas for AMDGPU combiner folds (packed conversion, saved SP, wave exit masks). `GMIR/X86.lean` and `GMIR/Mips.lean` are similar. They are Phase 1 fold lemmas in the same Lake package. They are not an Arm64 instruction semantics, not a proof library from outside, and not a machine model with EXEC, memory or wave state. They are compiled from source; nothing is downloaded.

The Phase 2 path does not import them:

```
lake env lean --run tests/Imports.lean GMIR.Total GMIR.Refute > ~/gmir/p2-logs/s07-imports-phase2.log   # exit 0
grep -v -E '^(Init|Std|Lean)(\.|$)' ~/gmir/p2-logs/s07-imports-phase2.log
```

Observed: `GMIR.Scalar GMIR.Conversion GMIR.Overflow GMIR.FPBits GMIR.FloatingFold GMIR.BitOps GMIR.Region RegionCore.Simulation GMIR.Program GMIR.Mono GMIR.Simulation GMIR.Total GMIR.Refute`; 0 target-named modules.

`AMDGCN.lean`: a library in the same package ("Target-specific scalar adapter, separate from target-independent GMIR", `AMDGCN.lean:3`). It evaluates ten AMDGCN scalar intrinsics (`mul.u24`, `ubfe`, `class`, `frexp.*`, …). It imports `GMIR.Quote` (`AMDGCN.lean:1`). The `GMIR` library does not import it (count 0 above). The default executable `gmir` imports it (`Main.lean:2`), and so does `integration/Intrinsic.lean`. So the default build compiles `AMDGCN` from source for the executable. It is not an external dependency and not a hardware model.

### 3.3 External packages

```
cat lake-manifest.json
```

Observed: `"packages": []`. No external package, so no revision to list, and no Arm64 semantics package. `lakefile.toml` has no `[[require]]`.

### 3.4 `leanchecker` on `RegionCore`

```
lake env leanchecker RegionCore; echo $?
```

Observed: exit `0`, no output, 1.2 s wall (`~/gmir/p2-logs/s07-leanchecker.log`).
`grep -rn "axiom\|sorry" region-core/lean` finds no match.

## 4. If reuse is chosen later

The plan requires these records (plan §2 "小任务 2.0" and row S07):

| Record | Value to write |
|---|---|
| Upstream toolchain | The `lean-toolchain` of the upstream snapshot. The plan states 4.36.0 for snapshot `d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979` (plan §2); not verified here. |
| Our toolchain | `leanprover/lean4:v4.37.0` (verified, `lean --version`: 4.37.0, commit `8ace68f1`). |
| Package revision | Full commit of the upstream repository and the `lake-manifest.json` entry that pins it. |
| Dependency modules | The real import closure of each reused module (method of 3.1/3.2), checked for Arm64/Linux types that leak in. |
| Port size | Lines changed or written to port. |
| Axiom audit | `#print axioms` for each theorem that uses the reused code, plus the pipeline check (`integration/region_program.py:492`, allowed set `propext`, `Classical.choice`, `Quot.sound`), plus `lake env leanchecker` on the library that contains it. Any new axiom blocks adoption. |
| Cost | Compile time, replay time, peak memory, on the same `count_mask` pair, invariants, negative cases and termination requirement for decomposition A and B. |
| Decision file | `docs/google-reuse.md` with a minimal reproduction and the decision. |

## 5. Limits

- No experiment of small task 2.0 was run. No port cost, time, memory or axiom count for Google code exists.
- The external columns repeat the plan. This report did not read the Tacit write-up or the Google repository. Statements about them are as correct as plan §2.
- How the external method handles counterexamples: not verified (the plan does not say).
- The checks show the import closure and the manifest at `24af73b`. They do not show what a later commit imports.
- `leanchecker` exit 0 shows that the kernel accepts the `RegionCore` declarations. It does not show that the definitions state the intended property.
- Row S07 asks that the default build need no AMDGPU dependency. This report shows: no external package, and the `GMIR` library does not import `AMDGCN`. The default target `gmir` does import the in-tree `AMDGCN` library, and `GMIR` contains in-tree AMDGPU fold lemmas. Whether that counts as an "AMDGPU dependency" in the sense of S07 is for the owner to decide.
