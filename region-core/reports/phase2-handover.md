# Phase 2 hand-over package (rows S08 and S15)

## How to run

```
cd <worktree>
. ~/gmir/bin/env.sh; unset PYTHONPATH PYTHONHOME
python3 -S region-core/scripts/handover.py --output DIR [--log FILE]
```

`DIR` must not exist. The script uses the built binary `.lake/build/bin/gmir`. It does not build Lean. It
runs the pipeline five times, packages each run with its raw snapshots, and replays each bundle in strict
mode from its packaged place. Exit 0: every observed result is the expected result. Exit 1: at least one
result differs (see `mismatches` in that bundle's `CONCLUSION.json`). Exit 2: a command failed; the message
and the stderr of the command are printed and logged, and the run outputs stay on disk.

The package holds `MANIFEST.json`, `schema/`, `lean/` (the `RegionCore` sources and `ENTRY_POINTS.md`),
`adapters/`, `evidence/<bundle>/` and `B01-B08.md`. Its `README.md` gives the replay command for each bundle
and the trust boundary.

## One run

Commit `24af73b`, 2026-12-19, output `~/gmir/p2-work/handover`, log
`~/gmir/p2-logs/handover-20261219-003220.log`. Another job ran the test suites at the same time, so the
times are noisy.

- 204 files, 1.5 MB: 172 in `evidence/`, 21 schemas, 7 in `lean/`, 2 adapters, `B01-B08.md`, `README.md`
  (plus `MANIFEST.json`).
- Wall time 3 min 22 s. Peak resident memory 4.5 GB (`/usr/bin/time -v`).
- No entry point was missing. `lake-manifest.json` has no packages. 151 checker files are digested.

| Bundle | Pipeline result | Pipeline s | Strict replay | Replay s |
|---|---|---|---|---|
| `proved-default` | `PROVED`, `GMIR.Program.Refines Composition.old Composition.new` | 31.5 | ACCEPTED, function `PROVED` | 16.0 |
| `proved-total` | `PROVED`, `GMIR.Program.Total ... (GMIR.DefinedOn [(32, ...)])` | 30.5 | ACCEPTED, function `PROVED`, total | 15.5 |
| `refuted` | `REFUTED`, `¬ GMIR.Program.Refines ...`, inputs `$sgpr0 = 1` | 31.7 | ACCEPTED, function `REFUTED` | 15.3 |
| `regions-only` | `REGIONS_PROVED`, reason `missing-rank` | 30.4 | ACCEPTED, no function result | 14.6 |
| `forged-rejected` | the files claim `PROVED` | – | REJECTED `function.json: composition same step relation` | 15.8 |

All five match the expected result. The `gmir replay --strict --evidence` command in the package README was
also run on `refuted` (exit 0) and on `forged-rejected` (exit 1, `REPLAY_REJECTED`).

The forged bundle is rejected by the trusted renderer (`integration/region_program.py`) during strict replay,
before Lean runs. It is not rejected by Lean.

## Shared theorem

Both adapters get the return clause from `RegionCore.returns_of_lockstep`:
- GMIR: `Program.refines_of_blocks` (`GMIR/Simulation.lean`). Since Phase 2.6 it applies
  `RegionCore.behaviorRefines_of_lockstep`, which uses `returns_of_lockstep` for the return clause and
  `diverges_of_lockstep` for the divergence clause.
- The two-slot machine without PHI nodes: `slot_lockstep` (`tests/RegionMutableSlots.lean`). It applies
  `returns_of_lockstep` directly and proves only the return clause.

`tests/test_region_handover.py` checks the source anchors and the static documents of the package. It does
not run the pipeline.

## Limits

- What a consumer needs:
  - Lean package `RegionCore`: builds alone. `lake build`, `leanchecker` and the five
    `tests/Region*.lean` files that import only `RegionCore` pass in an empty directory with no other
    repository file and no Lake dependency. Record: `phase2-isolated-core.md`.
  - Python search and binding modules (`region-core/python/region_core/`, for example `alignment/`,
    `discovery/`, `binding/`): still need the repository. They were not run outside it.
  - Strict replay of an evidence bundle: still needs the repository at the same commit. The checker
    digest binds the evidence to the checker files.
- The `gmir` executable imports `AMDGCN` (`Main.lean`). The `gmir-core` executable (`MainCore.lean`) and the
  `GMIR` and `RegionCore` libraries do not. `phase2-no-hardware.md` shows the main flow in a tree without the
  hardware libraries (S15, last part). This package was built before that change.
- B01–B08 each have a positive and a negative Lean record now: see the table at the top of `tests/RegionGaps.lean`.
  This package was built before that file.
  See `B01-B08.md` in the package.
- The alignment and discovery modules are named in the README with pointers. They are not copied.
