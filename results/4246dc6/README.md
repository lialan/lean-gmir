# WordSym scalar rewrite comparison

The 35 distinct example and generated inputs gained 16 proofs and 3
replayed counterexamples over the baseline. All 14 previously decided
cases retained their complete `body.proof` values. The six LLVM slices
below exercise a separate selection model.

| Build | Revision | Proved | Refuted | Unknown | Certificates replayed |
| --- | --- | ---: | ---: | ---: | ---: |
| base | `30c532e63ff81376d7da244f6ea92a30111e40a4` | 6 | 8 | 21 | 14 |
| m2 | `20b075041e46285dce76f66fa91939043dfffd26` | 14 | 8 | 13 | 22 |
| m3 | `4246dc6388ac552db0c6c27b4d24c9667d020313` | 22 | 11 | 2 | 33 |

[Coverage](coverage.csv) gives raw MIR SHA-256, status, proof kind,
replay, batch certificate bytes and unresolved reason. Compare by digest.
The 36 example and generated files include two identical rewrites,
`missing-defined` and `reverse`. They share one row. The batch returned
all rows in input order. No decision flipped or became unknown. No
proof changed path. No verification timed out or returned a tool error.

| From | To | Count | Inputs |
| --- | --- | ---: | --- |
| base unknown | m2 proved by `eq-v1` | 1 | wordsym-defined |
| base unknown | m2 proved by `refine-v1` | 7 | wordsym-refine, triple-32, triple-64, zero-and-left, zero-and-right, zero-mul-left, zero-mul-right |
| m2 unknown | m3 proved by `guard-v1` | 8 | wordsym-guard, guard-8, guard-32, guard-64, conjunction, two-guards, guard-defined, guard-known |
| m2 unknown | m3 refuted | 3 | missing-known, missing-second, wrong-input |
| base unknown | still unknown at m3 | 2 | inconclusive, unknown-defined |

The original `unknown` still uses `bitwise`. In `unknown-defined`, WordSym
cannot distribute multiplication over addition and the bitwise guard
filter does not accept a definedness constraint on the first of two
inputs. In `inconclusive`, a shift and extension fall outside WordSym.
The trial inputs miss `x = 8` and the bitwise proof stays open. Neither
unknown has a certificate. The unsupported syntax `pre disjoint(%x, %y)`
was tested separately and rejected with exit code 3 on all three builds.

## Evidence

The [M2 certificates](m2/) and [M3 certificates](m3/) include one
certificate per newly proved input at its first successful milestone.
Every refinement variant uses the same theorem, including i32 and i64
cases with an outer OR and three outputs. The guard cases cover i8,
i13, i32 and i64. The example corpus was frozen at `c8fc8d9` before
the checker changes. The guard-preserving equality change is `3bf3969`.

* [M2 forward](m2/wordsym-refine.gmir) uses `checkRefine_sound` for both
  results. The [reverse](m2/reverse.gmir) changes two ones to poison on
  `(poison, 1, 1, 0, 0)`. Reversing just the subtraction in the target
  [fails at index 1](m2/wrong-output.gmir) on `(1, 1, 1, 1, 0)`, changing
  `(1, 2)` to `(1, 0)`.
* [Independent poison dependencies](m2/different-poison.gmir) refutes
  `x xor x → y xor y` at `x = 1` and `y = poison`. The source produces
  zero while the target produces poison.
* [M3 guarded](m3/wordsym-guard.gmir) uses `checkGuard_sound`.
  [Removing the guard](m3/missing.gmir) changes `(2, 2)` to `(1, 1)` on
  `(1, 1, 1, 0, 0)`.

The four negative certificates use explicit assignments via `certify`
and independent replay. Automatic search can select different witnesses.
The CSV sizes refer to the automatic certificates.

For guarded refutations the batch verified the guard and the failed output
in Lean. The existing i8 control `weak` fails at output 0 on `x = y = 1`
with `zero = 0xfe` and `one = 1` for each input. It changes 0 to 1.
Each integer below has the exact 13-bit facts `zero = ~value`
and `one = value`. The poison binding in `missing-known` has
`zero = 0x000f`, `one = 0`. A mask fact alone cannot establish definedness.

| Input | x, y, z, u, v | First failed output | Source → target |
| --- | --- | ---: | --- |
| polarity | 1, 1, 1, 1, 1 | 0 | 2 → 1 |
| wrong-input | 1, 1, 0, 1, 1 | 0 | 2 → 1 |
| missing-second | 0, 1, 1, 1, 1 | 1 | 3 → 2 |
| missing-known | poison, 0, 0, 0, 0 | 0 | 0 → poison |

## LLVM controls

All three revisions proved and replayed 6 of 6 distinct AArch64 FPR
unmerge slices through `model: fprUnmerge`. These are regression controls.
They stop at ordered lane extraction, before any FP consumers. They
provide no evidence of additional WordSym coverage on real code.

The source is LLVM commit `201b1654de0aa323ac2b7ba255ffee9ceddc0298`
under `llvm/test/CodeGen/AArch64/GlobalISel/`. The function
`test_v4f16.rint` comes from `select-frint-nofp16.mir`. The five other
functions in the `real` rows come from `select-unmerge.mir`. The original
MIR and its FileCheck expectations determine each rewrite. Re-extraction
below must reproduce all six hashes.

## Measurements

The three clean worktrees used `lake build` on one Linux x86-64 host
with 32 logical CPUs (Threadripper PRO 7975WX), Python 3.13.15 and Lean
4.37.0-rc1 (`0b77e12952ad39077d80d8bd6b66d601f225c321`).
Each timing pool used four workers and a 300 s timeout per CLI call.
The checker retained its 15 s worker, 180 s leanchecker and 90 s Lean
limits. CLI tests and some measurement runs overlapped on the host.
In the initial run and the first set of four-example repeats, m2 used
CPUs 8–15 and m3 used 16–23. The remaining repeats ran sequentially
across builds without pinning. These are wall times under load. Do not
infer a speedup from comparisons between runs or between unknown and
decided cases.

[Latency](latency.csv) records seconds per CLI invocation. Round 0 is
the first process run per input, without flushing OS caches. Rounds
1–5 repeat the workload in fresh processes after warm-up. `prove`
includes its own independent replay for decided cases. `replay` measures
another standalone invocation against the saved certificate. Never add
the two. Empty replay values indicate an unknown. P95 uses the nearest
rank for groups of at least 20 observations.

The summaries count each MIR digest once per round. The raw data also
includes the duplicate file. All times are in seconds.

| Inputs | Build | Round | Prove n | P50 | P95 | Replay n | P50 | P95 |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| corpus | base | first | 35 | 2.82 | 59.70 | 14 | 19.51 | – |
| corpus | base | warm | 175 | 2.67 | 30.69 | 70 | 15.04 | 15.50 |
| corpus | m2 | first | 35 | 46.17 | 64.34 | 22 | 22.64 | 25.28 |
| corpus | m2 | warm | 175 | 30.73 | 40.73 | 110 | 15.66 | 20.29 |
| corpus | m3 | first | 35 | 49.85 | 55.27 | 33 | 24.23 | 26.54 |
| corpus | m3 | warm | 175 | 32.48 | 48.76 | 165 | 16.07 | 22.17 |
| real | base | first | 6 | 44.13 | – | 6 | 24.18 | – |
| real | base | warm | 30 | 29.62 | 30.97 | 30 | 14.88 | 15.64 |
| real | m2 | first | 6 | 48.41 | – | 6 | 24.35 | – |
| real | m2 | warm | 30 | 31.06 | 31.94 | 30 | 15.32 | 16.22 |
| real | m3 | first | 6 | 44.08 | – | 6 | 21.56 | – |
| real | m3 | warm | 30 | 31.75 | 32.87 | 30 | 15.38 | 16.58 |

Certificate sizes in bytes cover the distinct decided cases in each batch.

| Inputs | Build | Certificates | P50 | P95 |
| --- | --- | ---: | ---: | ---: |
| corpus | base | 14 | 9690 | – |
| corpus | m2 | 22 | 9933 | 10300 |
| corpus | m3 | 33 | 10148 | 10489 |
| real | base | 6 | 10115 | – |
| real | m2 | 6 | 10306 | – |
| real | m3 | 6 | 10495 | – |

A separate [four-example run](focus.csv) used the same four-worker
pool and unrestricted CPU affinity for each build in sequence after
the full corpus measurements. The end of the m3 acceptance run overlapped
the start of this comparison. The warm median uses five invocations per
example.

| Build | Example | Proof | Bytes | First prove | Warm prove | First replay | Warm replay |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| base | wordsym-pair | eq-v1 | 10109 | 26.05 | 26.46 | 12.57 | 12.69 |
| base | wordsym-defined | UNKNOWN | – | 1.31 | 1.32 | – | – |
| base | wordsym-refine | UNKNOWN | – | 0.75 | 0.79 | – | – |
| base | wordsym-guard | UNKNOWN | – | 1.33 | 1.34 | – | – |
| m2 | wordsym-pair | eq-v1 | 10300 | 27.63 | 28.12 | 13.43 | 13.62 |
| m2 | wordsym-defined | eq-v1 | 10324 | 27.61 | 28.45 | 13.54 | 13.60 |
| m2 | wordsym-refine | refine-v1 | 9924 | 27.81 | 27.80 | 13.17 | 13.73 |
| m2 | wordsym-guard | UNKNOWN | – | 1.28 | 1.30 | – | – |
| m3 | wordsym-pair | eq-v1 | 10489 | 29.66 | 29.36 | 14.61 | 14.53 |
| m3 | wordsym-defined | eq-v1 | 10513 | 30.00 | 29.91 | 14.27 | 14.32 |
| m3 | wordsym-refine | refine-v1 | 10113 | 29.73 | 29.69 | 14.53 | 14.44 |
| m3 | wordsym-guard | guard-v1 | 10148 | 30.05 | 29.75 | 14.45 | 14.45 |

For the original `wordsym-pair`, warm median prove time rose from
26.46 s to 29.36 s and standalone replay from 12.69 s to 14.53 s.
The corpus median also reflects a change in the number of kernel checks.
On the baseline, 21 of 35 inputs returned unknown without replay.
On m3 only two skipped replay.

[Stage timings](stages.csv) come from a separate cProfile pass over
`prove_many`, one input per call. Durations are inclusive and overlap.
Search includes specialization. Worker calls include evaluation and
candidate checks. `check_sources` includes leanchecker and Lean with
the axiom audit, excluding the subsequent independent replay. In the
four m3 examples, specialization took 0.78–1.53 s and checking took
17.09–17.46 s. Search priority remains unchanged.

## Reproduction

Start at the repository root with the [installed toolchain](../../docs/install.md).
Set `llvm` to a local LLVM Git repository containing the source commit.
Generate the same external corpus once for all three builds.

```sh
set -eu
export work=$(mktemp -d)
export llvm="${llvm:-$HOME/.cache/lean-gmir/llvm.git}"
root=$PWD
bench="$root/tests/bench_wordsym.py"
python3 -S "$bench" freeze "$work/corpus"
python3 -S - <<'PY'
import csv, hashlib, os, subprocess, sys
from pathlib import Path
sys.path.insert(0, "integration")
from live_pr import fpr_slice, gisel
out = Path(os.environ["work"]) / "real"
out.mkdir()
rev = "201b1654de0aa323ac2b7ba255ffee9ceddc0298"
with open("results/4246dc6/coverage.csv") as f:
    names = {r["name"]: r["sha256"] for r in csv.DictReader(f)
             if r["group"] == "real" and r["revision"] == "base"}
for case in ["select-unmerge", "select-frint-nofp16"]:
    path = f"llvm/test/CodeGen/AArch64/GlobalISel/{case}.mir"
    text = subprocess.check_output(["git", "-C", os.environ["llvm"], "show", f"{rev}:{path}"], text=True)
    for name, lines in gisel.functions(text, "dump", banked=True).items():
        if name in names:
            data = fpr_slice(name, lines, "CHECK")[0].encode()
            sha = hashlib.sha256(data).hexdigest()
            assert sha == names[name]
            (out / (sha + ".mir")).write_bytes(data)
assert len(list(out.glob("*.mir"))) == len(names) == 6
PY
git worktree add --detach "$work/base" 30c532e63ff81376d7da244f6ea92a30111e40a4
git worktree add --detach "$work/m2" 20b075041e46285dce76f66fa91939043dfffd26
git worktree add --detach "$work/m3" 4246dc6388ac552db0c6c27b4d24c9667d020313
for rev in base m2 m3; do (
  cd "$work/$rev"
  git rev-parse HEAD
  git status --short
  python3 --version
  lake env lean --version
  lake build
  export PATH="$PWD/.lake/build/bin:$PATH"
  sed 's/masks(%x, %y, false)/disjoint(%x, %y)/' "$work/corpus/wordsym-guard.mir" > "$work/reject.mir"
  rc=0
  gmir prove "$work/reject.mir" || rc=$?
  test "$rc" = 3
  for group in real corpus; do
    out="$work/$rev-$group"
    gmir verify "$work/$group"/*.mir --output "$out" > "$out.json"
    python3 -S "$bench" report "$out" > "$out-report.jsonl"
    python3 -S "$bench" measure "$work/$group" > "$out-times.jsonl"
  done
  python3 -S "$bench" profile "$work/corpus" > "$work/$rev-stages.jsonl"
); done
mkdir "$work/focus"
cp "$work"/corpus/wordsym-*.mir "$work/focus/"
for rev in base m2 m3; do (
  cd "$work/$rev"
  export PATH="$PWD/.lake/build/bin:$PATH"
  python3 -S "$bench" measure "$work/focus" > "$work/$rev-focus.jsonl"
); done
```

Check the baseline separately, including its known context failure.

```sh
(
  cd "$work/base"
  export PATH="$PWD/.lake/build/bin:$PATH"
  lake env leanchecker GMIR
  lake env lean tests/Trust.lean
  lake env lean tests/WordSym.lean
  lake env lean integration/Context.lean || echo "Baseline context check failed"
  python3 -S -m unittest discover -s tests -p 'test_cli.py'
)
```

Replay the saved certificates on their matching builds and run the
[acceptance script](../../tests/accept_wordsym.sh) from each worktree.
It checks Lean modules, CLI tests, exported theorems and axioms, negative
controls, duplicate ordering and certificate binding.

```sh
for rev in m2 m3; do (
  cd "$work/$rev"
  export PATH="$PWD/.lake/build/bin:$PATH"
  for cert in "$root/results/4246dc6/$rev"/*.gmir; do
    gmir replay "$cert" --rewrite "$work/corpus/$(basename "$cert" .gmir).mir"
  done
  WITH_GUARD=0
  if [ "$rev" = m3 ]; then WITH_GUARD=1; fi
  export WITH_GUARD
  sh "$root/tests/accept_wordsym.sh"
); done
```

## Acceptance

All three builds passed `lake build`, `lake env leanchecker GMIR`,
`tests/Trust.lean` and `tests/WordSym.lean`. On the baseline,
`lake env lean integration/Context.lean` failed at line 63 with nine
open goals for `requireBit`, `within`, `mulLow` and `maskedField`.
The old substitution statement had a counterexample. For addresses 1
and 2 and upper bound 3, refining a poison lower bound to 1 changes
`within` from false to true. M2 and M3 prove the remaining constructors
and require `Expr.noWithin` for contexts and definition bodies.
Both passed the context check. WordSym uses only strict binary operations
and does not rely on context substitution.

The CLI suite passed 98 tests on base, 99 on m2 and 101 on m3.
The default m2 acceptance run compiled three exported Lean theorems.
With `WITH_GUARD=1`, m3 compiled four. Each used only `propext`,
`Classical.choice` and `Quot.sound`. The final verify batches returned
five and six rows respectively, including the repeated first input in
last place. Both reported the wrong subtraction at output index 1.
The old Boolean `wordSym` request agreed with the `eq-v1` cases of
`wordSymKind` on both builds. All 20 saved certificates passed
`gmir replay --rewrite` against their matching builds and inputs.
