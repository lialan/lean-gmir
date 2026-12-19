# Phase 2 proof transport (milestone P2.0, row S25)

Date: 2026-12-18. Script: `region-core/scripts/transport_probe.py`.
Raw results: `~/gmir/p2-work/transport/results.json` and `results-50k.json`.
Logs: `~/gmir/p2-logs/transport-main.log`, `transport-50k.log`.

## The three schemes

| Scheme | What Lean reads | Trust |
|---|---|---|
| A kernel-chunks | One file from `region_program.render`, as today. | Kernel only. |
| B olean-chunks | The same declarations in modules: `TPBase` (tactics), one `TPCase_<hash>` per certificate, `TPKill` (the kill set), about 8 `TPChunk<j>` modules with the instruction lists and step theorems, and `TPTop`. Each module is compiled to its own `.olean` file. | Kernel only. Same three axioms. |
| C compiled-checker | `render(..., compiled=True)`. Every `decide +kernel` becomes `native_decide`. | Compiled code. Not a proof. |

How B is built:

- Each chunk module holds a slice of consecutive steps. For each block in the
  slice it proves one theorem `g_<b>_<j>`. It chains the step theorems with
  `.append` and takes the rest of the block as a hypothesis. So the block body
  stays right nested as in A, and the top module needs no list associativity.
- `TPTop` proves each `blk_<b>` from the `g` theorems, then `top` and the same
  trailer as A. This is a linear chain of chunk theorems per block, not a
  balanced tree. The top module composes at most 8 pieces per block.
- A relation `R<k>` gets the name `R_<hash of its definition>`. Each module that
  uses it has a private copy. A certificate `Case<k>` gets the name
  `Case_<hash>`. Without this renaming every module text changes when the
  relation numbering changes.
- The cut points come from the base input. The edited input uses the same cut
  points, so each module keeps its name.
- Incremental build: an `.olean` file is reused when its module text and the
  keys of all its imports are the same (a content address). Replay builds every
  module again from the stored `.lean` files, with no cache.

How the script checks that B proves the same theorem as A:

- The trailer of `TPTop` is the trailer of A, byte for byte. It states
  `theorem composed : Program.Refines Composition.old Composition.new` and audits
  its axioms.
- Each declaration of A, without its proof, is in B. This includes the
  instruction lists and `def old`, `def new`, byte for byte. Relation names are
  compared through the hash of their definitions.
- Lean prints both programs back in every run. The script compares the result with
  the projection of the graphs, as `region_program.audited` does.
- Every run of A and of B reports exactly `Classical.choice`, `Quot.sound`,
  `propext`. Every run of C reports these three plus one `native_decide` axiom for
  each use (13, 28, 58 and 356 for the four inputs).

All four inputs passed all of these checks.

## Inputs

| Input | Instructions old / new | Blocks | Lean text of A | Edit for the incremental case |
|---|---|---|---|---|
| chain5k | 5,009 / 5,005 | 1 | 0.37 MB | Region in the middle: mask 15 becomes 7. New certificate. 7 lines of A change. |
| chain20k | 20,009 / 20,005 | 1 | 1.47 MB | Same. |
| chain50k | 50,009 / 50,005 | 1 | 3.71 MB | Same. |
| diamonds50 | 306 / 256 | 151 | 0.14 MB | Join of diamond 25: `G_ADD` becomes `G_SUB` on both sides. 1 line of A changes. |

The chains come from `tests/gmir/gen_chain.py N` (N = 2,500, 10,000, 25,000)
and `llc` with the flags of `identity.json`, as in `test_long_inputs`. The
diamonds come from `diamonds(50, new)` of `tests/test_region_compose.py`. Each
pair went through `gmir diff --forward`. The script rebuilds the document with
`region_compose.compose`. All regions of all inputs were `REGION_PROVED`.

## Results

Wall and CPU in seconds, peak RSS in MB of one process. "a / b" are two runs.
A measurement that took 60 s or more ran once. For B, wall is the parallel build
(4 modules at a time). CPU is the sum over all modules that were built. RSS is the
largest single module process.

| Input | Scheme | Full proof: wall, CPU, RSS | Incremental: wall, CPU, RSS | Replay: wall, CPU, RSS |
|---|---|---|---|---|
| chain5k | A | 7.2 / 7.7, 10.1 / 10.7, 2,106 | 7.2 / 7.5, 10.0 / 10.4, 2,120 | 7.2 / 7.6, 10.1 / 10.5, 2,124 |
| chain5k | B | 5.3 / 5.3, 14.2 / 14.4, 1,840 | 3.5 / 3.7, 4.2 / 4.5, 1,899 | 5.3 / 5.0, 14.1 / 13.4, 1,848 |
| chain5k | C | 3.6 / 3.7, 5.7 / 5.8, 1,831 | 3.8 / 3.9, 5.9 / 6.1, 1,823 | 3.4 / 3.4, 5.4 / 5.4, 1,819 |
| chain20k | A | 29.6 / 27.3, 42.4 / 39.8, 2,938 | 25.1 / 28.0, 36.6 / 40.2, 2,988 | 28.6 / 30.7, 41.0 / 43.7, 2,977 |
| chain20k | B | 14.3 / 14.2, 52.7 / 53.2, 1,974 | 7.5 / 7.0, 9.1 / 8.6, 1,992 | 13.0 / 12.7, 48.3 / 46.8, 1,984 |
| chain20k | C | 12.0 / 11.6, 19.6 / 19.1, 2,652 | 13.5 / 14.0, 22.9 / 24.1, 2,631 | 14.0 / 13.5, 23.3 / 22.5, 2,619 |
| chain50k | A | 77.2, 111.9, 4,728 | 72.8, 106.7, 4,731 | 72.9, 106.4, 4,739 |
| chain50k | B | 28.6 / 28.1, 123.2 / 120.6, 2,191 | 14.6 / 14.6, 18.6 / 18.8, 2,218 | 27.6 / 26.9, 120.2 / 117.8, 2,214 |
| chain50k | C | 31.0 / 31.7, 53.6 / 55.0, 4,317 | 31.6 / 32.5, 54.0 / 57.1, 4,276 | 31.5 / 32.4, 54.4 / 55.3, 4,282 |
| diamonds50 | A | 4.6 / 4.5, 16.9 / 16.2, 1,932 | 4.7 / 4.4, 16.7 / 15.6, 1,929 | 4.7 / 4.7, 16.7 / 17.0, 1,934 |
| diamonds50 | B | 5.2 / 5.1, 20.9 / 20.4, 1,687 | 2.7 / 2.8, 4.8 / 5.0, 1,690 | 5.1 / 5.1, 20.4 / 20.8, 1,689 |
| diamonds50 | C | 3.6 / 3.5, 12.0 / 11.4, 1,795 | 3.9 / 3.7, 13.0 / 12.0, 1,794 | 3.6 / 3.5, 11.6 / 10.9, 1,794 |

What B rebuilt in the incremental case. All other modules were reused from the
cache:

| Input | Modules | Rebuilt |
|---|---|---|
| chain5k | 9 (5 chunks) | `TPCase_601935d6ef94` (new certificate), `TPChunk2`, `TPTop` |
| chain20k | 11 (7 chunks) | `TPCase_601935d6ef94`, `TPChunk3`, `TPTop` |
| chain50k | 12 (8 chunks) | `TPCase_601935d6ef94`, `TPChunk3`, `TPTop` |
| diamonds50 | 12 (8 chunks) | `TPChunk4`, `TPTop` |

`TPTop` always rebuilds because one of its imports changed. A and C have no
reuse: the edited file is checked from the start.

Other measured facts:

- One Lean process that only imports `GMIR` takes about 1.5 GB (`TPBase`:
  1,519 to 1,525 MB). This is the lower limit of RSS for every module of B.
- chain50k in B: each chunk of about 6,000 to 7,000 instructions takes 12.4 to 13.2 s and
  2.1 to 2.2 GB. `TPTop` takes 1.7 s and 1.8 GB.
- B with 4 parallel modules: the sum of module wall times for chain50k is
  92 to 94 s.

## Selection

Formal results use the kernel only, as decision G1 says. The numbers support
G1. A proves a 50,009-instruction chain in 77 s and 4.7 GB. That is acceptable.
C is never a proof, and it is not much faster: 31 s at 50k, slower than B in
parallel.

Between the two kernel schemes the numbers favour B for long functions:

- Peak memory: B is bounded by the chunk size (2.2 GB at 50k), while A grows
  with the function (4.7 GB at 50k).
- Full proof: B is 2.7 times faster in wall time at 50k with 4 modules at a time.
  B uses about 10 % more CPU (121 s against 112 s), mostly for repeated imports.
- Incremental: B rechecks one chunk and the top. At 50k that is 14.6 s against
  73 s for A, and 18.7 s CPU against 107 s.
- Replay: B rebuilds every module. This costs the same as its full proof. Plan
  01 D5 needs this: replay does not trust a cache.

For small functions B does not help a full proof. diamonds50 takes 5.1 s in B
against 4.6 s in A, because B starts 12 Lean processes and each process loads
`GMIR`.

Recommendation for the P2.0 gate: keep A as the default today. Use B as the kernel
path for later milestones when a function has more than about 20,000
instructions, or when incremental rechecks matter. C has value only as a
screening pass for small or medium inputs. At 20k and 50k, B in parallel is about
as fast as C and is a real proof. The owner decides.

## Exact commands

```
cd /home/nod/workspace/lean-gmir/.claude/worktrees/phase02
. ~/gmir/bin/env.sh; unset PYTHONPATH PYTHONHOME
S=~/gmir/p2-work/transport/src
mkdir -p $S && git archive HEAD | tar -x -C $S && cp -a .lake $S/
git rev-parse HEAD > $S/.snapshot
cp region-core/scripts/transport_probe.py $S/region-core/scripts/
cd $S && lake build
python3 -S region-core/scripts/transport_probe.py --inputs chain20k,chain5k,diamonds50 \
    --repeat 2 --output ~/gmir/p2-work/transport/results.json
python3 -S region-core/scripts/transport_probe.py --inputs chain50k \
    --repeat 2 --output ~/gmir/p2-work/transport/results-50k.json
```

The script calls Lean as follows. `LEAN_PATH` is the output of
`lake env printenv LEAN_PATH`. `LEAN_NUM_THREADS=4`.

- A and C: `lean <file>.lean`.
- B: `lean <dir>/<M>.lean --root=<dir> -o <dir>/<M>.olean`, with `<dir>` added to
  `LEAN_PATH`. Lean 4.37.0 needs `--root`. Without it, `-o` fails with
  "input file ... must be contained in root directory".

Why a snapshot: during this work another session edited
`integration/region_program.py`, `region_compose.py`, `regions.py` and
`GMIR/Simulation.lean` in the worktree. Then `region_compose.compose` failed
(`KeyError: 'keep'`), and evidence made before the edits failed with
"inconsistent or stale evidence". All numbers above therefore come from a copy
of commit 707be19 (`git archive`), built with `lake build`. The script records
this state before and after each input. The state was the same in every run.

## Machine

AMD Ryzen Threadripper PRO 7975WX, 32 CPUs, 251 GiB RAM (MemTotal 263,851,544
kB). Linux 6.8.0. Lean 4.37.0. The load average was 4 to 9 during the runs.
Other Lean jobs ran on the machine at the same time, so all times are noisy.
The two runs of each measurement differ by up to 12 %.

## Limits

- Not measured: the 100,009-instruction chain, the four chain sizes of section
  6.1, and `count_mask`. P2.0 names these inputs.
- B is a linear chain of chunk theorems for each block, not a balanced tree.
  The top module still states both complete programs, so its cost grows
  linearly with the function (1.7 s at 50k).
- B wall time uses up to 4 modules at once, each with 4 threads. A and C use
  one process with 4 threads. Compare CPU for cost and wall for latency. The
  RSS of B is per process. With 4 processes at once the machine holds up to
  about 4 times as much.
- The module split, the renaming and the cache are in the probe script only.
  Nothing in the pipeline uses B yet. The split depends on the line format of
  `render` at commit 707be19. Commit 55414c5 later changed `render` (it adds
  `w_` theorems for region steps). The script was not run on 55414c5.
- B reuse depends on module texts that do not change. Relations carry the
  known constants, so an edit that changes a constant can change relations far
  from the edit. A first diamonds edit (the mask of diamond 25 set to 0) changed
  414 of the Composition lines of A for this reason. That was a text diff on the
  worktree before the snapshot. That edit was not built. The chain edit above
  also changes a constant, but only the relations near the region.
- Another diamonds edit (in diamond 25, old side masks with 15 and then 255)
  gave `REGIONS_REFUTED` with 54 regions. It ran on the worktree while the
  other session was editing it. The cause was not examined. It is not in the
  table.
- An earlier note gave 158 s for a 50,000-operation chain in A. Here A took
  77 s for 50,009 instructions. The load and the code differ. The cause of
  the difference was not measured.
