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

`tests/test_region_incremental.py` (2 tests, both pass, 339 s with
`LEAN_NUM_THREADS=2`). The docstring of each test names the `report.json`
field of each number.

- g. 32 independent fragments with 32 distinct statements in one block. Fragment
  k is `((x & 255) & c_k) + 0` on the old side and `x & c_k` on the new side,
  with `c_k = 2k + 1`, then an unchanged XOR with `%y` that goes to `$vgpr<k>`.
  The test first checks the evidence: 32 regions, 32 distinct `statementKey`
  values, and no region reaches the output of another region through the
  operands in `graph.old.json` and `graph.new.json` (regions.json gives the
  entry inputs and exit outputs). Measured counts:

  | Run | `cache` hits / misses | `rewrites.local.submitted` | `transport` modules / built / reused |
  |---|---|---|---|
  | cold, empty caches | 0 / 32 | 32 | 57 / 57 / 0 |
  | the same input again | 32 / 0 | 0 | 57 / 1 (`FnTop`) / 56 |
  | `c_16` = 99 on both sides | 31 / 1 | 1 | 57 / 3 / 54 |

  57 modules: `FnBase`, 32 `FnCase`, `FnKill`, 22 chunks, `FnTop`
  (`GMIR_CHUNK_BYTES=1500`). After the edit the built modules are exactly
  `FnTop`, the new `FnCase` of fragment 16 and the one chunk that imports it.
  Each other module has the same text as before and is reused. Strict replay
  with both caches at mode 000 gives `ACCEPTED`, the function `PROVED`, and
  `regions`, `proved`, `bindingChecks` and `uniqueCertificates` all 32.
- h. One upstream fragment U, three consumers and two fragments that do not
  read U. U is `((x & 255) & 15) + 0` against `x & 15`. An unchanged XOR
  `%m = U ^ %y` feeds the three consumers (`((m & 255) & c) + 0` against
  `m & c`, c = 1, 3, 29). The test checks from the evidence: 6 regions, 6
  distinct statements, each consumer reaches only the output of U, and U and
  the two others reach no other region.
  - (a) U masks with 7 on both sides: `PROVED`. `cache` 5 hits, 1 miss;
    `rewrites.local.submitted` 1; `transport` 14 modules, 3 built (`FnTop`, the
    new `FnCase` of U, the chunk of U), 11 reused. U has a chunk of its own, so
    no module of a consumer is built. The consumers are not checked again:
    a local statement has no assumption about its inputs (`constraints` is
    empty in each region), so the new value range of U does not change the
    statement or the proof of a consumer. Only `FnTop` checks the composition
    again. The review expected the three consumers to be invalidated. That
    does not happen, and the test asserts the measured behavior.
  - (b) U masks with 31 on the new side only, so bit 4 reaches consumer 2
    (c = 29): `REFUTED`. The region of U is `REGION_REFUTED` with
    `failingOutputs` [0] and a counterexample. The consumers and the others are
    `REGION_PROVED` (5 cache hits). The report names U, not consumer 2: the
    local statement of U is false on its own.

  Constructions that did not give four separate regions (measured with
  `GMIR_CHUNK_CACHE`, not in the tests):
  - Consumers that read U directly (no XOR between): the first `AND m, 255`
    of each consumer joins the region of U (one region with 6 old
    instructions and 3 outputs). The row is `REGIONS_PROVED` with
    `composition: try-other-cut: region ... is interleaved with other code`
    (`integration/region_compose.py:365`).
  - Consumer masks 1, 3, 5 and U with 31 on the new side: no consumer sees
    bit 4. The pipeline puts U and the three consumers into one region (13 old
    and 5 new instructions), which is `REGION_PROVED`. The row is
    `REGIONS_PROVED` with `try-other-cut: region ... is interleaved with
    changed code` (`integration/region_compose.py:384`).

## Stage times of the warm rerun

Input: the 100,009-instruction chain, case (2) above: the chunk mode, the same
input again with full caches. One `first` run fills both caches, then 3 warm
runs. All values are measured, in ms, the median of the 3 runs (each column
on its own, so a sum of medians is not the median of the sums). "Wall" is the
whole `gmir diff` command from the supervisor of `bench_phase1.measure`.
"Remainder" is wall minus the sum of the stages of the same run.

| Field | before the change (commit 638d634) | after the change (commit c821eb3) |
|---|---|---|
| `parse_ms` | 13,792 | 14,523 |
| `graph_ms` | 933 | 934 |
| `seeds_ms` | 549 | 568 |
| `differential_ms` | 3,095 | 3,063 |
| `align_ms` | 2,542 | 2,553 |
| `closure_ms` | 732 | 757 |
| `discover_ms` | 28 | 30 |
| `vc_ms` | 0 | 0 |
| `cache_ms` | 0 | 0 |
| `prove_ms` | 14,611 | 14,292 |
| `binding_ms` | 2,528 | 2,463 |
| `capture_ms` | null (never set) | 470 |
| `compose_ms` | 17,276 | 16,534 |
| `records_ms` (new) | – | 1 |
| `evidence_ms` (new) | – | 1,408 |
| sum of the stages | 56,063 | 58,310 |
| `verify_wall_ms` | 58,216 | 58,599 |
| wall | 62,771 | 62,985 |
| remainder (wall − sum) | 6,708 | 4,630 |
| wall − `verify_wall_ms` | 4,555 | 4,347 |
| `function.leanMs` | 3,258 | 2,957 |

Other measured fields of the same runs (after the change): `library_check_ms`
13,439 to 13,791 with `library_check_count` 1 (part of `prove_ms`; no local
statement was submitted), `lean_processes` 2. `compose_ms` minus
`function.leanMs` is 13.6 s: that part of `compose_ms` is not the Lean function
check. Which steps of `compose` use it was not measured.

The remainder was more than 5 s, so the change adds three stage times and
nothing else:

- `capture_ms` (in `STAGES` before, never set): `gisel.forward_row` stores
  both texts and builds the capture document.
- `records_ms`: the end of `Case.settle` (regions.json, instances.json,
  proof-plan.json in memory).
- `evidence_ms`: `Case.write` of each function and `run.json`.

`Timing.v1.json` has the two new names. With them, 0.3 s of the run inside
`verify_wall_ms` has no stage. The rest of the remainder (4.3 s) is outside
the clock, which starts when the batch is made and stops when `timing.jsonl`
is written. A separate measurement ran `integration/cli.py` in the same
Python process behind a wrapper that prints the time when `main` returns
(3 runs, warm, without the `gmir` executable): `main` ended 0.82 to 0.87 s
after `verify_wall_ms`, and the process ended 3.75 to 3.98 s after `main`
returned. What the process does in those 3.8 s was not measured.

Load average at the start of the runs: 3.9 to 4.1 (before), 2.6 to 5.6
(after). The changed test suite `region-core/tests` passes (98 tests).

Commands (from the repository root):

```
. ~/gmir/bin/env.sh; unset PYTHONPATH PYTHONHOME LEAN_NUM_THREADS GMIR_CHUNK_BYTES
export PYTHONDONTWRITEBYTECODE=1
python3 -S region-core/scripts/bench_chunks.py --n 50000 --stages 3 \
    --work <dir> --output <dir>/stages.json
```

## Four chain lengths with forced success

`tests/test_region_alignment.py::FixedMachine` runs only with
`GMIR_FIXED_MACHINE=1` (and `llc` on `PATH`). Each of the four S02 lengths runs
once in the single-file mode and once in the chunk mode, each with an empty
`GMIR_CACHE` and an empty chunk cache. Each row must be `PROVED` with scope
`Function`. The rows go to the JSON file `GMIR_BENCH_OUT`.

Measured on 2026-12-19, 08:22 to 08:32 local time (run 2). Wall and CPU are
seconds for the whole `gmir diff` command and its child processes; RSS is the
peak of the largest single process, in MB (10^6 bytes); "Lean" is
`function.leanMs` in seconds; "Modules" is `function.transport.modules`. Both
caches were empty in each run, so each row is a cold first proof.

| Instructions | Mode | Status | Wall | CPU | RSS | Lean | Modules |
|---|---|---|---|---|---|---|---|
| 29 | single | PROVED | 30.9 | 92.4 | 4,457 | 0.8 | – |
| 29 | chunks | PROVED | 31.0 | 90.9 | 4,596 | 2.2 | 5 |
| 209 | single | PROVED | 30.4 | 91.4 | 4,537 | 0.9 | – |
| 209 | chunks | PROVED | 37.1 | 102.7 | 4,661 | 3.1 | 5 |
| 10,009 | single | PROVED | 57.4 | 130.2 | 4,577 | 18.3 | – |
| 10,009 | chunks | PROVED | 47.3 | 128.2 | 4,587 | 10.2 | 6 |
| 100,009 | single | PROVED | 219.4 | 347.5 | 8,129 | 145.1 | – |
| 100,009 | chunks | PROVED | 123.3 | 368.2 | 4,555 | 48.0 | 19 |

The test took 578 s. The load average was 4.4 at the start, up to 10 during
the run (other sessions) and 5.7 at the end. An earlier run of the same test
(run 1, 07:46 to 07:57, 627 s, while this task ran its other tests on the
machine) also gave `PROVED` in all eight rows; its 100,009-instruction rows
were 258.9 s (single, 8,080 MB) and 130.8 s (chunks, 4,749 MB). The wall times
depend on the load: the single mode took 182.8 s for the same input in the
table of "Results", 219.4 s here and 258.9 s in run 1. One run per row is not
enough to give a range.

Command (from the repository root; `<dir>` is outside the checkout):

```
. ~/gmir/bin/env.sh; unset PYTHONPATH PYTHONHOME LEAN_NUM_THREADS GMIR_CHUNK_BYTES
export PYTHONDONTWRITEBYTECODE=1 TMPDIR=<dir>/tmp
GMIR_FIXED_MACHINE=1 GMIR_LONG=1 GMIR_BENCH_OUT=<dir>/p4-bench.json \
    python3 -S -m unittest discover -v -s tests -p test_region_alignment.py -k FixedMachine
```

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

- The warm and edit cases were measured only for the 100,009-instruction
  chain. The four chain lengths of S02 were measured once each, cold (see
  "Four chain lengths with forced success").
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
  module. The transport object is only in `report.json`
  (`function.transport`). `timing.jsonl` got three stage times only (see
  "Stage times of the warm rerun").
- The first proof in the chunk mode compiles up to 4 modules at once, each
  with 4 Lean threads. The single mode uses one process with 4 threads.
  Compare CPU for cost and wall for latency.
- Not measured: which process has the 4.1 to 4.7 GB peak in the chunk mode, and the
  peak RSS of the chunk modules in the pipeline.
