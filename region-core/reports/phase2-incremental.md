# Phase 2 incremental function check (row S02)

Date: 2026-12-19. Code: commit bed1681 (`integration/region_chunks.py`).
Script: `region-core/scripts/bench_chunks.py`. Raw results:
`~/gmir/p2-work/chunks/s02.json`. Log: `~/gmir/p2-logs/chunks-bench.log`.

## What the mode does

`GMIR_CHUNK_CACHE=<directory>` switches `gmir diff` to the opt-in chunk mode.
Without the variable, nothing changes. `--compiled` never uses it.

- `region_chunks.check_cached` renders the same single file as
  `region_program.check`. It splits the file into modules: `FnBase` (tactics),
  one `FnCase_<hash>` for each certificate, `FnKill` (the kill set K), the
  `FnChunk_<hash>` modules with the step theorems, and `FnTop`.
- Each module is compiled to its own `.olean` file, up to 4 at a time.
- A cache entry is used only when its key matches and its stored `.lean`
  text is byte-equal to the module text and its `.olean` has the stored
  SHA-256. The key is the hash of the checker digest, the module name, the
  module text and the keys of its imports.
- `FnTop` is compiled every time. It states the theorem and audits the axioms.
- Before Lean runs, the code checks that the modules state the theorem of the
  single file: the trailer is byte-equal, and each declaration of the single
  file (without its proof) is in a module. After Lean runs, it compares the
  echo of both programs with the graphs (`region_program.accepted`, the same
  code as the default mode). The axioms must be exactly `Classical.choice`,
  `Quot.sound`, `propext`. `native_decide` is rejected.
- The evidence is the same as in the default mode. `function.json` names
  the single file. Strict replay does not read the cache. It checks the single
  file again with `region_program.check`.
- `report.json` gives `function.transport`: `scheme`, `modules`, `built`,
  `reused` and `invalidated` (each built module with its reason: `always`,
  `text-changed`, `import-changed` or `cache-mismatch`).
- Chunk cuts depend on the step names and the step sizes, not on the step
  text. The target size is 512 KiB of step text (`GMIR_CHUNK_BYTES`).

## Input

The 100,009-instruction chain: `tests/gmir/gen_chain.py 50000`, then `llc`
with the flags of `identity.json` (`-run-pass=none` and
`-run-pass=amdgpu-postlegalizer-combiner`), as in
`test_region_alignment.py::test_long_inputs`. One changed region in the middle.
The edit sets the mask of that region from 15 to 7 (as in
`transport_probe.py`). The rendered single file is 7.44 MB with 106 steps.
The chunk mode makes 19 modules: `FnBase`, one `FnCase`, `FnKill`, 15 chunks
(0.22 to 1.11 MB) and `FnTop`.

## Results

All 48 runs passed. Every `gmir diff` run gave `PROVED` with the three
standard axioms. Every replay gave `ACCEPTED` with the function `PROVED`.

Each case ran once cold and five times warm (all runs took less than 300 s).
"Cold" is trial 0: the region proof cache (`GMIR_CACHE`) was empty for
`first`, and did not hold the edited region for `edit`. Warm values are the
median, with the range in brackets. Wall and CPU are seconds for the whole
`gmir` command and all its child processes. RSS is the peak of the largest
single process, in MB. "Lean" is `function.leanMs` from `report.json`: the
time of the function check alone, in seconds.

| Mode | Case | Wall cold | Wall warm | CPU cold | CPU warm | RSS cold | RSS warm | Lean cold / warm |
|---|---|---|---|---|---|---|---|---|
| chunks | (1) first proof, empty cache | 124.9 | 104.4 (103.2–110.1) | 376.8 | 317.8 (312.0–332.9) | 4,383 | 4,438 | 50.3 / 47.9 |
| chunks | (2) repeat, full cache | 62.6 | 59.3 (59.3–65.7) | 93.0 | 89.4 (89.4–97.8) | 4,363 | 4,378 | 3.2 / 2.9 |
| chunks | (3) after the edit | 89.1 | 68.5 (67.9–78.1) | 154.5 | 101.7 (100.9–114.7) | 4,328 | 4,355 | 13.8 / 12.4 |
| chunks | (4) strict replay, no cache | 197.3 | 174.9 (170.8–197.7) | 296.3 | 266.4 (261.2–295.9) | 7,778 | 7,765 | – |
| single | (1) first proof | 184.1 | 182.8 (181.5–185.4) | 275.3 | 273.1 (272.7–276.4) | 7,765 | 7,749 | 128.0 / 127.3 |
| single | (2) repeat | 183.4 | 182.6 (181.5–185.0) | 274.2 | 274.1 (271.7–276.8) | 7,758 | 7,746 | 127.2 / 127.0 |
| single | (3) after the edit | 200.1 | 182.8 (181.6–185.5) | 293.5 | 274.3 (272.7–277.4) | 7,768 | 7,751 | 143.5 / 127.4 |
| single | (4) strict replay | 189.9 | 175.2 (171.7–179.6) | 287.6 | 266.7 (262.7–270.8) | 7,794 | 7,730 | – |

Cache hits and invalidations of the chunk mode. They were the same in all six
trials of each case:

| Case | Modules | Built | Reused | Invalidated |
|---|---|---|---|---|
| (1) first proof | 19 | 19 | 0 | 18 `text-changed` (no entry), `FnTop` `always` |
| (2) repeat | 19 | 1 | 18 | `FnTop` `always` |
| (3) after the edit | 19 | 3 | 16 | `FnCase_601935d6ef94` (new certificate) and one chunk `text-changed`, `FnTop` `always` |
| (4) replay | – | – | – | no cache; the single file is checked again |

The single mode has no cache. It checks the whole file in every case.

What the numbers show (measured):

- The function check alone: 47.9 s first, 2.9 s repeat, 12.4 s after the edit,
  against 127 s for the single file in each case.
- The whole command: 104 s, 59 s and 69 s, against 183 s for the single
  file. About 56 s of each run is outside the function check (parsing,
  alignment, the region proof, the binding checks, rendering). The chunk mode
  does not change that part.
- The first proof in the chunk mode uses more CPU than the single file
  (318 s against 273 s). Each of the 19 Lean processes imports `GMIR` again.
- Peak RSS: 7.7 GB in the single mode is the single Lean process. In the chunk
  mode the peak is 4.1 to 4.7 GB in every case, also in `repeat`, where only
  `FnTop` (7 KB) is compiled. So that process is not a chunk module.
  `timing.jsonl` shows `child_max_rss_kb` of 4.2 to 4.8 GB in the chunk mode.
  The probe measured 2.2 GB for a chunk of 6,000 to 7,000 instructions
  (`phase2-transport.md`). Which process has this peak was not measured
  (estimate: the Lean process of the region stage).
- Strict replay is the same in both modes (175 s warm, 7.7 GB): it checks the
  single file and reads no cache.

## Tests

`tests/test_region_chunks.py` (6 tests, all pass, about 330 s):

- a. The same program twice with one cache: the second run builds only
  `FnTop`; both runs are `PROVED` with the same axioms. `function.json` is the
  same as in the default mode.
- b. Other register numbers in the input: only `FnTop` is built. A longer
  function (40 more shared instructions): each built module has a new text or
  a built import, and the reason says which; `FnBase` and `FnCase` are reused.
- c. 32 diamonds, the region of diamond 16 replaced by the commuted form: only
  the new certificate module, the one chunk that holds the region and `FnTop`
  are built. All other modules are reused.
- d. Tampered cache: (i) the `.olean` of another chunk in place of a chunk
  entry: the entry is not used (`cache-mismatch`), the module is built again,
  and the result is `PROVED`. With the hash file replaced too, Lean rejects the
  build. (ii) A changed stored `.lean` text: the entry is not used. A wrong
  program (the region of diamond 0 masks with 255 on the new side) is rejected
  by Lean in its chunk module twice with the same cache; afterwards the cache
  still proves the right program with only `FnTop` built.
- e. Strict replay of evidence made with the cache passes with the cache
  directory unreadable (mode 000) and `GMIR_CHUNK_CACHE` set, and again after
  the cache is deleted.
- f. `--compiled` with `GMIR_CHUNK_CACHE` set: `REGIONS_PROVED`, no
  `transport`, and the cache directory is not created.

## Exact commands

```
cd /home/nod/workspace/lean-gmir/.claude/worktrees/agent-ae024e58dea718593   # commit bed1681
. ~/gmir/bin/env.sh; unset PYTHONPATH PYTHONHOME LEAN_NUM_THREADS GMIR_CHUNK_BYTES
export PYTHONDONTWRITEBYTECODE=1
lake build
python3.13 -S region-core/scripts/bench_chunks.py --n 50000 --warm 5 \
    --output ~/gmir/p2-work/chunks/s02.json > ~/gmir/p2-logs/chunks-bench.log 2>&1
```

Each run is measured as in `bench_phase1.py`: a fresh Python supervisor runs
the command and reads `RUSAGE_CHILDREN` (CPU of all descendants, `ru_maxrss` of
the largest one). The script runs, for each trial:
`gmir diff before.mir after.mir --forward --output <out>` (first and repeat),
the same on the edited pair (edit), and
`gmir replay --evidence <out of first> --strict` (replay). The chunk mode sets
`GMIR_CHUNK_CACHE`. Each trial of `first` starts with an empty cache. `edit`
uses a copy of the cache that `first` and `repeat` filled. Replay never gets
`GMIR_CHUNK_CACHE`. All runs share one region proof cache (`GMIR_CACHE`).
`LEAN_NUM_THREADS` was not set, so each Lean process used 4 threads.

## Machine

AMD Ryzen Threadripper PRO 7975WX, 32 CPUs, 251 GiB RAM (MemTotal 263,851,544
kB). Linux 6.8.0-149. Lean 4.37.0. Runs from 02:22 to 04:18 local time. The
load average was 1.2 to 4.3 at the start of the trials. Other sessions used the
machine at the same time.

## Limits

- Only the 100,009-instruction chain was measured. The four P1 chain sizes of
  S02 were not measured in this mode.
- The time limit of S02 is for the owner to set (plan 4.2 item 5).
- The `.olean` cache is trusted like any build output. Lean does not check an
  imported `.olean` again. The text and hash checks find a wrong or damaged
  entry, but a person who can write the cache can also write a matching hash.
  Only strict replay, which reads no cache, is independent of it.
- The composer numbers each register of the new side that has no partner after
  all old instructions (`region_compose.py`, `base + index`). A function of a
  different length therefore moves those numbers. K and the chunks with a
  region change, so a longer function rebuilds almost all chunks (test b).
  Edits that keep the length, like the edit above, reuse the other chunks.
- A cut moves only when the step names or sizes around it change. An edit that
  adds or removes a step renames the later steps of its block. For a
  one-block chain, all later chunks then change.
- `report.json` records the counts and the reasons, not the time of each
  module. `timing.jsonl` is unchanged (its schema is closed), so the
  transport object is only in `report.json` (`function.transport`).
- The first proof in the chunk mode compiles up to 4 modules at once, each
  with 4 Lean threads. The single mode uses one process with 4 threads.
  Compare CPU for cost and wall for latency.
- Not measured: which process has the 4.1 to 4.7 GB peak in the chunk mode, and the
  peak RSS of the chunk modules in the pipeline.
