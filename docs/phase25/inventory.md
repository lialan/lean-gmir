# Verification inventory at fa6ce1d

Recorded before conversion. The host audited origin/main and ran five baseline tests plus the workloads in the acceptance report. The historical AMDGPU corpus contains 81 pairs and 771 reported functions.

```text
Main / MainCore -> GMIR.Worker -> cli
  verify --pr -> live_pr / live_ir -> slices -> verify_batch
  verify files -> verify_batch -> prove_many -> checked_results
  validate / review / verify --pr with two builds / diff
      -> gisel.directions -> subprocess prove -> prove_many -> checked_results
  pass / offline / diff --forward -> Batch
      -> Case -> region goals + compare_pass -> verify_batch -> prove_batch
      -> binding / compose or refute -> Case.merge (also accepts a rewrite)
  replay -> proof.replay_many or region_replay.strict + legacy_jobs
```

| Component | Disposition | Boundary |
|---|---|---|
| Main, MainCore, Worker and target providers | KEEP | Data transport and model selection |
| live_pr, compilers, live_ir, gisel, offline, region_capture | MIGRATE | Acquire files, patch check, build, pair and preserve provenance |
| region_graph, RegionCore graph and contract | KEEP | Machine functions, CFG, inputs and observations |
| Alignment, planner, closure, discovery, region_semantics | KEEP | Select regions, propose relations, generate duties |
| mir, slices, ir, live_slices, model decoders | MIGRATE | Explicit local statements, no function claims |
| verify_batch, proof tactics, Lean registry and certificate checks | MERGE | Shared local proof search, kernel replay and axiom checks |
| region_compose, region_program, region_chunks | KEEP | Compose, refute and incrementally check exact function claims |
| gisel.verify subprocess, whole function fallback and Case.merge | DELETE | No independent authority for a function |
| Reports, counts and exit handling | MERGE | Single scope policy and run index |
| Standalone certificate replay | HISTORICAL COMPATIBILITY ONLY | Read a certificate with its exact rewrite and checker dependencies |
| region_replay and RegionCore.check | KEEP | Rebuild claims from stored inputs, rerun checks without search |
