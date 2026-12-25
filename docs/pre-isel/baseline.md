# Pre-ISel verification baseline

The product is trunk `faded12fe4f2ccd8439f9463619d4c1fb6f3ca89`, Lean 4.37.0.
It already has the Phase 2.11 extension registry, ComparisonContract/v3 and
the formal discovery policy. The older opcode plan and its v2 records supply
fixture provenance only. [coverage.json](coverage.json) pins the assignment,
checker and search sources, LLVM tools, VCS headers and compatible read-only
lean-rj-arith and lean-rj-isa revisions. No new package or model is needed.
Measurements on this product are **CI pending**. A later run with different
checker or search digests is labeled separately.

## Capture

Use the repository root, Python 3.13, an LLVM Git tree containing commit
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`, GMIR_LLC pointing at its llc
and GMIR_IR_TOOLS pointing at the build containing bin/llvm-as and bin/llvm-dis.
The generator checks each VCSRevision.h. Use a fresh output directory.

```bash
out=.build/pre-isel-fixtures
python3.13 -B -S docs/pre-isel/preisel.py capture "$LLVM_SRC" "$out"
python3.13 -B -S docs/pre-isel/preisel.py index "$out"
cmp docs/pre-isel/captures.json.xz "$out/captures.json.xz"
cmp docs/pre-isel/functions.json.xz "$out/functions.json.xz"
```

The capture archive retains all 686 original .mir files below
`llvm/test/CodeGen/AMDGPU/GlobalISel`. The pinned pre-selection RUN pass lists
in `PASSES` give 470 distinct file and pass combinations from 463 files.
The combined `amdgpu-reg-bank-select,amdgpu-reg-bank-legalize` boundary
accounts for 160 files and 1,189 functions, all structurally changed.
Its 17 unquoted, 83 single-quoted and 60 double-quoted files count once
each, even when several RUN lines request that boundary. The matrix checks
the file and function lists directly against the original RUN and name lines.
Use the same source bytes on stdin, amdgcn-amd-amdhsa, gfx1250,
+wavefrontsize32 and -global-isel-abort=0 with -run-pass=none then the named
pass list. Preserve a list as a single boundary. Never execute a lit command
or inherit its CPU. Files with no matching pass remain in the source archive.

[kernels.ll](kernels.ll) supplies channel packing, byte conversion with an
affine FMA and a guarded histogram bin calculation. All write global results.
Use GlobalISel with fallback disabled and -stop-before and -stop-after at
each of the five boundaries in `PIPELINE`. Each capture was repeated with
identical output on the generating tools. Each side stores the argument vector,
module, repeat hash, exit and per-function MachineVerifier diagnostics.
The full archive digest includes binary identities. On another build of the
same LLVM revision the matrix compares function bodies and rechecks both
frozen inputs with -run-pass=none -verify-machineinstrs.

## Provenance and historical records

* `functions.json.xz` is a compressed JSON array. Each ID binds source path,
  source SHA-256, before/after input SHA-256 in that order, commands, stage,
  group, scope and reasons. Each endpoint indexes actual target attributes,
  representation flags, CFG successors and cycles, scalar and vector types,
  address spaces, observations and ordered instructions with opcode, input and
  output shapes, arguments, flags and memory text. Observations include trailing
  physical output copies at fixture exits, explicit returns and memory sites.
  The snapshots remain authoritative.
* The [historical archive](../../tests/gmir/fixtures/corpus5.tar.xz) provides
  81 unchanged pairs of files. Here the source hash covers the supplied whole
  before file. The origin path identifies its upstream test. The original
  771 measurements, RUN lines, summary digest and two capture failures live in
  `history.json.xz`. Recreate with `preisel.py history CORPUS5 OUTPUT` using
  the original corpus5 directory. The importer verifies both archived files
  byte for byte. Join old records by file stem and name, never by position.
* The [gfx1250 ledger](../gfx1250/cases.json) binds original and adapted input
  hashes, observations, commands, expected outcomes and blocked matches. Its
  [patch](../gfx1250/adaptations.patch) and [archive](../gfx1250/snapshots.tar.xz)
  reproduce all control cohorts. Each row identifies the source recipe by ID.
  The original 89 upstream functions remain separate from the directed cases.

## CI reproduction

The [workflow](../../.github/workflows/ci.yml) runs the following commands
after the existing compiler and Lean preparation. Each of the 16 runners uses
a fresh directory and its own PART from 0 through 15.

```bash
python3.13 -B -S docs/pre-isel/benchmark.py produce .build/pre-isel "$PART"
python3.13 -B -S docs/pre-isel/benchmark.py read .build/pre-isel "$PART"
# Download all part-*.json files into table/ on the collector.
python3.13 -B -S docs/pre-isel/benchmark.py merge table
```

The artifact `pre-isel-RUN-ATTEMPT` contains functions.jsonl and summary.json.
For row number K, download `pre-isel-raw-PART` with PART = K modulo 16
and unpack raw.tar.zst. Inputs, jobs, stdout, stderr, exit codes, evidence and
resource measurements are retained. To repeat the comparison in CI, use the
same prepared checkout, extracted files and a fresh output path.

```bash
.lake/build/bin/gmir diff inputs/$K.before.mir inputs/$K.after.mir --forward \
  --semantic-profile gmir-v1 --kernel-only --no-cache --output .build/one
.lake/build/bin/gmir replay --strict --evidence .build/one
```

GNU time measures elapsed milliseconds converted from seconds and peak RSS in
KiB separately for the two commands, including startup. Each process handles
one function. No module timing is divided among rows. The reader launches no
product command. It checks input digests, report copies, manifests, contracts,
certificates and replay with [verdicts.py](../../tests/verdicts.py).
A rejected input can have no report. A claimed result always needs evidence.
The collector requires disjoint complete parts with the same product and tools.
It writes the table before failing on a tool or evidence error or loss of
a retained decision. The `retainedRegressions` section in summary.json lists
each affected ID, expected and actual outcome and first blocker.
An independently replayed decision contrary to a frozen expectation keeps
its actual verdict and records a separate `expectationError`. It fails CI.
