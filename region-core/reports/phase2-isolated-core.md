# Phase 2: the Lean package `RegionCore` alone, in an empty directory

Date: 2026-12-19. Script: `region-core/scripts/isolated_core_build.py`.
Record: `region-core/reports/phase2-isolated-core.json` (one run, commit `8f92a9c`, verdict `pass`).
Test: `tests/test_region_isolated_core.py` (in `integration/check.sh`).

## Command

```
export PATH=$HOME/gmir/bin:$HOME/.elan/bin:$PATH
python3 -S region-core/scripts/isolated_core_build.py --work <new empty directory> \
    --out region-core/reports/phase2-isolated-core.json --log <log file>
```

`--work` must not exist or must be empty. Exit 0: verdict `pass`. Exit 1: a step failed; `failedStep` in
the record names it (`copy`, `import-scan`, `source-scan`, `build`, `leanchecker`, `tests`). Exit 2: wrong
argument. `--inject-import MODULE` adds `import MODULE` to the copied `RegionCore/Coverage.lean`
(negative check of the import scan).

## What was copied

Into the root of the empty directory, with the SHA-256 of each file in the record:

- `RegionCore.lean` and `RegionCore/{Alignment,Coverage,Loop,Relation,Simulation}.lean`
  (from `region-core/lean/`),
- `lean-toolchain` (`leanprover/lean4:v4.37.0`),
- a new `lakefile.toml`: package `region-core`, the single library `RegionCore`, no `require`,
- `tests/` with the five `tests/Region*.lean` files whose imports are all `RegionCore` modules.

Not copied: no file of `GMIR/`, `AMDGCN/`, `integration/`, no `Main*.lean`, no `.lake`, no
`lake-manifest.json` (the root package has no dependency; Lake creates an empty manifest in the copy).

## External dependencies

None. The root `lakefile.toml` has no `[[require]]` and the root `lake-manifest.json` has
`"packages": []`. The import scan found only `RegionCore.*` imports in the six copied library files
(allowed roots: `RegionCore`, `Init`, `Std`, `Lean`). The copied library files import no module of
`Init`, `Std` or `Lean` explicitly.

## Measured (the recorded run)

| Step | Result | Time |
|---|---|---|
| Import scan | no import outside `RegionCore` | – |
| Source scan (comments and strings removed) | no `sorry`, `native_decide`, `implemented_by`, `unsafe`, `axiom` in the 11 Lean files | – |
| `lake build` (empty `.lake`) | exit 0, 15 jobs, 6 modules built | 0.94 s |
| `LEAN_NUM_THREADS=4 lake env leanchecker RegionCore` | exit 0, no output | 1.19 s |

Each test file ran with `lake env lean tests/<file>` in the copy:

| File | Exit | `#print axioms` / results | Axioms seen | Time |
|---|---|---|---|---|
| `tests/RegionDiscovery.lean` | 0 | 11 / 11 | `propext`, `Classical.choice`, `Quot.sound` | 2.11 s |
| `tests/RegionDiscoveryGiven.lean` | 0 | 31 / 31 | same (1 theorem uses no axiom) | 0.91 s |
| `tests/RegionGaps.lean` | 0 | 10 / 10 | same | 0.31 s |
| `tests/RegionLoop.lean` | 0 | 21 / 21 | same (3 theorems use no axiom) | 0.61 s |
| `tests/RegionRelation.lean` | 0 | 7 / 7 | same | 0.52 s |

Not run in the copy, because they import GMIR: `tests/RegionComposition.lean` (`GMIR`),
`tests/RegionMutableSlots.lean` (`GMIR.Program`), `tests/RegionTotal.lean` (`GMIR`, `GMIR.Total`).

Negative checks:
- `--inject-import GMIR.Program`: exit 1, `failedStep` `import-scan`,
  `outside` = `RegionCore/Coverage.lean` imports `GMIR.Program`. No build ran.
- `lake env leanchecker RegionCore.Nope` in the copy (by hand): exit 1, "Could not find any oleans".
  `lake env leanchecker --verbose RegionCore` lists `replaying RegionCore.*` for each module.

`python3 -S -m unittest discover -s tests -p test_region_isolated_core.py`: 2 tests, OK, 6.7 s.
The positive test is not behind `GMIR_LONG`.

## Limits

- One run on one host. The times are single measurements.
- The text scans do not parse Lean. The comment remover knows `--`, nested `/- -/` and string
  literals. A character literal `'"'` would confuse it; the copied files have none.
- `leanchecker` re-checks the declarations of the `RegionCore` modules. The test files are checked
  by `lean` only, not by `leanchecker`.
- What a consumer still needs from the repository:
  - the Python modules of `region-core/python/region_core/` (for example `alignment/`, `discovery/`,
    `binding/`) and the schemas `region-core/schema/`. They were not copied and not run in the copy.
    `discovery/relfind.py` runs `lake env lean` in a Lake project root that it gets as an argument
    (`run_lean`, line 1897).
  - the GMIR adapter (`GMIR/Simulation.lean`, `Program.refines_of_blocks`), the `gmir` and `gmir-core`
    executables and the trusted renderer in `integration/`, for the pipeline and for strict replay of
    evidence (see `phase2-handover.md`).
  - the three GMIR test files listed above.
