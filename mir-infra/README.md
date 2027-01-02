# LLVM Machine IR capture and comparison

The tools in this directory work on LLVM MachineFunctions, including selected
target instructions. The Lean adapter supports a smaller set of programs.
Each `gmir` command uses these tools. [What lean-gmir supports](../docs/supported.md)
gives the meaning of each verdict and the limits of the adapter.

## Build in a worktree

Set `MIR_LLVM_REPO` to the path of a local
bare llvm-project repository containing commit
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The build needs Clang with C++17 support,
Git, patch, shasum, CMake and Ninja on Linux or macOS. LLVM's own build
uses Python. Run from the project root.

```sh
export MIR_LLVM_REPO="$PWD/.build/llvm.git"
git init --bare "$MIR_LLVM_REPO"
git --git-dir="$MIR_LLVM_REPO" fetch --depth=1 https://github.com/llvm/llvm-project.git \
  37a1706d0eac1774701a0a44d9fb4fa542f56fde
JOBS=2 sh mir-infra/bootstrap.sh
export PATH="$PWD/.build/mir:$PATH"
```

The bootstrap extracts upstream sources under `.build/llvm/src`, builds
static LLVM libraries, llc and FileCheck under `.build/llvm/out`, and runs
`build.sh`. For an existing matching static Ninja build in this layout,
use `LLVM_ROOT=/path/to/tree sh mir-infra/build.sh`. The driver uses the
Clang C++ compiler from LLVM's CMake cache. To select a specific Clang
version, set `CC` and `CXX` before the first bootstrap. The build checks the
six LLVM source files against the pin, patches private copies, and relinks the
driver. Use a clean build directory when changing compiler, LLVM tree, or
ABI. The relink recipe consumes the pinned Ninja link command. It has
not been ported to shared-library builds or Windows.

In a fresh linked Git worktree, bootstrap builds LLVM once under
`$GMIR_CACHE/local-builds` (default `~/.cache/lean-gmir/local-builds`).
Worktrees with the same LLVM pin, Clang, build options and compiler and linker
flags share this build through a `.build/llvm` symlink. Concurrent bootstraps
wait for the first build to finish. A standalone checkout keeps its local build.
To reuse an existing bootstrap build in a fresh tree, run
`LLVM_ROOT=/absolute/path/to/.build/llvm sh mir-infra/bootstrap.sh`.
Bootstrap checks the shared build and leaves it unchanged. Use a fresh
worktree to change the build settings.

Run `sh mir-infra/build.sh` again after editing the native sources.
Ninja tracks the capture objects, tool objects, links and separate debug file.
On Linux the build uses `ld.lld` when available and otherwise the system linker.
Install `ccache` to reuse Clang objects across worktrees automatically.
Keep the default relative build paths and share the same LLVM build for hits.

The last link of each tool is kept in `$GMIR_CACHE/native`.
Reuse requires matching objects, link inputs, toolchain and LLVM files.
The build checks the cached files against their digests and installs private
copies in `.build/mir`. Concurrent worktrees serialize each shared link.
Use only a trusted local cache. Removing its `native` directory between builds
leaves the installed tools intact.

`lake build` uses Lake's local artifact cache and restores the files in
`.lake/build`. Keep `LAKE_CACHE_DIR` and your checkouts on the same file system
to share unchanged files through hard links. Treat the restored files as
read-only. Rebuild after editing the sources.

For a foreground job on the current commit, run a temporary detached worktree
and save results at an absolute path outside it. For example, after building
LLVM in the current checkout, run

```sh
export LLVM_ROOT="$(cd .build/llvm && pwd -P)"
sh mir-infra/with-worktree.sh sh -ec '
  lake build
  sh mir-infra/bootstrap.sh
  sh mir-infra/tests/isolated.sh "$1" chain
' job "$PWD/.build/check-chain"
```

The wrapper removes its own worktree on success if the checkout and HEAD
are unchanged and only `.lake/build`, `.build/mir` and the LLVM symlink remain.
It prints the retained path on failure or when other files remain, including
ignored results. Never save evidence in the two disposable build directories.

The `tools` target uses the headers, generated combiner tables and static
libraries from that build, including LLVMAsmParser and LLVMTableGen.
The `capture` target rebuilds only `mir-llc`. The binaries in `.build/mir`
have separate roles.

| Tool | Inputs and responsibilities |
| --- | --- |
| `mir-llc` | Native legacy MachineFunctionPass and new PM callbacks, or file import using LLVM's MIR parser |
| `mir` | Decode, graph, structural diff, candidate alignment, ports, regions, coverage and diagnostics |
| `mir-check` | Check submitted correspondence, edits, ownership and obligations without linking the matcher |
| `gmir-native` | C++ workflow driver, evidence, semantic projection, generation of Lean claims and strict verification |

## Run the standalone tools

```sh
mkdir sample
MIR_CAPTURE=sample/run MIR_PASSES=legalizer mir-llc \
  -mtriple=aarch64 -global-isel -global-isel-abort=1 \
  tests/gmir/legalize-i8.ll -o - >sample/output.s
mir info sample/run
mir events sample/run >sample/events.json
mir analyze sample/run >sample/report.json
mir-check check sample/run sample/report.json
mir graph sample/run 1 old >sample/graph.json
mir side sample/run 1 old >sample/old.json
mir side sample/run 1 new >sample/new.json
mir diff sample/old.json sample/new.json >sample/diff.json
mir-check apply sample/old.json sample/diff.json >sample/rebuilt.json
cmp sample/new.json sample/rebuilt.json
```

`MIR_CAPTURE` requires a fresh path and a named input file. Use a
comma-separated pass selector. `@trace` records callback order without
the snapshot bodies. The trace describes the pass manager, with no
attribution to a particular internal combine. A missing callback is
reported explicitly. For legacy `-run-pass` module passes such as
`machine-outliner`, `mir module RUN INDEX old|new` extracts a complete
`MachineModule/v1` endpoint. It stores the printed IR, function order and
each named machine function's LLVM number, MIR and facts. Numbers can
repeat when the pass creates functions. `mir info` returns 7 when there
are no function pairs, module transitions or imports.

Module-only reports use `MachineReport/v2`. The `modules` array
contains a full delta for each invocation, including function insertion
and deletion. The checker reconstructs each endpoint independently.
`gmir pass --diff-only` reports the module change. Semantic checking of
changed modules returns `UNSUPPORTED` pending interprocedural semantics.
A strict replay checks that outcome and both captured endpoints.

```sh
dir=tests/gmir/fixtures/24.0.0git/chain-n10
MIR_CAPTURE=sample/a MIR_PASSES=@import mir-llc -run-pass=none "$dir/before.mir" -o - >/dev/null
MIR_CAPTURE=sample/b MIR_PASSES=@import mir-llc -run-pass=none "$dir/after.mir" -o - >/dev/null
mir compare sample/a sample/b >sample/comparison.json
mir-check check-compare sample/a sample/b sample/comparison.json
```

Imported inputs pair by unique function name. The public driver imports
the two files in different directories with the same basename to avoid
an artificial change to LLVM's default module ID and source filename. A direct comparison records
supplied provenance. For a single pair, `--joint=OLD_MI:NEW_MI` forces a
checked interface. MI indices start at zero and refer to one side only.
A joint pairs all explicit virtual results by definition ordinal. Each result
must have a consumer on both sides. Replay checks individual uses and rejects
cyclic dependencies across the combined old and new regions.
`--budget=N` admits structural matching when the total number of nodes
and resolved reads fits. Exhaustion leaves an explicit gap. Use
`mir explain RUN PAIR_INDEX old|new MI_INDEX` to follow downstream users,
then collect their prerequisites. This diagnostic does not determine a
proof boundary.

## Reconstruct llc MIR files byte for byte

For a file comparison, save the two MIR outputs from the same input and
target. For example, from the repository root with the tools on PATH, run

```sh
llvm=${LLVM_ROOT:-.build/llvm}
input="$llvm/src/llvm/test/CodeGen/Generic/GlobalISel/irtranslator-byte-type.ll"
for side in before after; do
  "$llvm/out/bin/llc" -mtriple=aarch64-linux-gnu -O0 -global-isel \
    -global-isel-abort=1 "-stop-$side=ir-translator" "$input" -o "$side.mir"
done
mir diff-mir before.mir after.mir >delta.json
mir-check apply-mir before.mir delta.json >rebuilt.mir
cmp after.mir rebuilt.mir
mir-check check-mir before.mir delta.json after.mir
```

`apply-mir` reads only the old file and the delta. It verifies the old
digest, edit paths and old values, the reconstructed digest and canonical
edit order. It renders the result and reads it back to check the layout.
`check-mir` then opens the independent new file and checks every byte.

The file reader uses LLVM's YAML scanner to locate the machine function
fields in UTF-8 MIR output. It preserves embedded IR, comments, document
markers, field order, line endings and the final newline if present.
`MachineDiff/v1` binds the two canonical `MIRFile/v1` layouts. Paths under
`prefix` refer to the leading lines, including the IR module. Paths under
`order` describe function order, field order and trailing separators.
For example, `["functions","foo","body",5]` identifies the sixth line of
the body field, counting the header as line zero. Unnamed functions use
`#0`, `#1` and so on. A literal leading `#` in a name is doubled.
Inserting a line can change many subsequent positions. This comparison
preserves instruction spelling without interpreting opcodes or checking
legality. Use the LLVM import path above for instruction diagnostics.

Errors exit with status 2 and include a `mir-diagnostic:` JSON record on
stderr. Look for `command`, `stage`, `code`, `file`, `side` and `reason`.
Unknown source locations, functions and fields are null. Source locations
use zero-based byte offsets and one-based lines and byte columns. For a
YAML error inside a field, `fieldOffset` and `fieldLine` locate its key
and `path` identifies the field when the function is known. For example,
an unclosed register list can trigger an error at the next key, `liveins`.
The record retains that token's location and points back to `registers`.
Edit failures include the zero-based edit index and the operation and path
when available.
For a noncanonical edit, `deltaPath` identifies the discrepancy in the
delta itself. When an edit belongs at that index, `expectedOp` and
`expectedPath` describe it. A reordered edit reports the first differing
part of the path before comparing its payload. An extra top-level key
also has a `deltaPath`.
For a missing key, an invalid index or an incompatible parent,
`pathIndex` identifies the first failing component, starting at zero.
If the parent is an array, `arraySize` gives its length at that edit.
For example, an insertion at index 3 into a two-line body leaves a gap
at index 2.
When a whole function or field is dropped, `path` still
identifies the edit and `valuePath` locates the first differing subitem
in canonical edit order, including missing or extra lines.
For a mismatched string, `valueOffset` indexes the first
differing byte in the decoded old value. `expectedByte` comes from the
delta and `actualByte` from the value at the edit path. Either can be
`null` at the end of the string.
When the value at this path still matches the old file, `oldOffset`,
`oldLine` and `oldColumn` locate the difference in `oldFile`. These
coordinates are omitted if a prior edit has already changed that value.
Digest failures report both digests. For an old file digest mismatch,
the checker compares recorded replacement and deletion values with
the supplied input before applying any edits. It identifies the first
conflict at an existing path.
If no value conflicts and a recorded old path is absent, `missingOldPath`
identifies the first missing key or array slot.
The checker leaves the edit index and file coordinates unset because
either the delta or the old file could be wrong.
If only unedited bytes changed, the delta
cannot locate them and the diagnostic omits the edit index.
If reconstruction fails its digest check, `check-mir` consults the
independent file for diagnostics only. When that file matches the expected
digest, the checker reports the first differing path in edit order and
the last edit that wrote it, if any. For a string mismatch, `expectedByte`
comes from the independent file and `actualByte` from the reconstruction.
`newOffset`, `newLine` and `newColumn` locate the difference in `newFile`
when the path represents file bytes. If the independent file has a
different digest or cannot be read, the record includes `newDigest` or
`newFileError` and leaves the edit unattributed.

After a successful reconstruction, a mismatch against the independent
file reports the first differing byte on each side,
with `null` for EOF. For a line in an llc machine function field, `path`
identifies the location in the independent file using the same function
key and field-relative line index as the delta. The separate `rebuiltPath`
locates the same byte offset in the reconstructed layout, even when the
independent file was truncated or its field name is corrupt. It covers IR
prefix lines and document separators and is null at reconstructed EOF.

Each input file and the emitted delta must fit the
512 MiB file limit. An oversized delta fails before any bytes are written
and reports the encoded size and the limit.

Run one of the following suites with the pinned LLVM build and `jq`.
The script runs up to 25 pairs at a time, reports failures in input order
and gives both standalone tools an empty executable search path.

```sh
sh mir-infra/tests/mir-files.sh             # 35 pairs across six targets
sh mir-infra/tests/mir-files.sh --generic   # all CodeGen/Generic .ll inputs
sh mir-infra/tests/mir-files.sh --passes    # combined post-translation suite
sh mir-infra/tests/mir-files.sh --legalizer # just the Legalizer subset
sh mir-infra/tests/mir-files.sh --regbank   # just the register bank subset
sh mir-infra/tests/mir-files.sh --opcodes   # inventory actual body edits
```

The default suite covers both GlobalISel optimization levels from
`Generic/allow-check.ll` and four additional GlobalISel inputs under
`DebugInfo`. It checks the X86 debug values with upstream FileCheck
directives at IRTranslator and the AArch64 formal parameter and fake
use in rebuilt MIR. These checks do not cover object file DWARF.

The default suite includes two AArch64 pairs where only `failedISel`
changes. It checks the flag edits for all three affected functions and
verifies the expected register constraint errors in AMDGPU's
`inline-asm-mismatched-size.ll` separately with FileCheck.

Run `sh mir-infra/tests/mir-files.sh --generic` to replay all 194 LLVM IR
files under `CodeGen/Generic` after the build above.
The suite checks the llc revision and compares the recursive file list
with `tests/mir-generic.txt` before running any pairs.
It regenerates both IRTranslator endpoints, applies each diff to the old
file with `mir-check apply-mir` and requires byte-for-byte equality with
the independent llc output using `cmp`.
It then checks the parsed input paths against the full list, accounting
separately for the expected invalid IR diagnostic in `fast-math-flags.ll`
verified with FileCheck.

The other 193 files produce 195 pairs because `irtranslator-byte-type.ll`
runs on AArch64, AMDGPU and X86.
The pairs include seven module-only outputs and four expected IRTranslator
failures with `failedISel` set.
The suite checks all 11 affected function names and prints LLVM's missed
translation remarks.

`--generic` writes progress and diagnostics to stderr and one JSON result
to stdout. A successful run prints

```json
{"allParsed":true,"parsedPairs":195,"expectedPairs":195,"replayPassed":true}
```

A pair counts as parsed when `mir diff-mir` reads both MIR layouts and
emits the delta. `allParsed` requires every expected pair and full input
coverage, including the verified IR rejection. It stays true if a later
reconstruction differs by even one byte. In that case `replayPassed` is
false and the command exits nonzero. Only a full replay passes with exit
status zero. To time a run after building the tools, use
`time sh mir-infra/tests/mir-files.sh --generic`.

The Legalizer suite runs one configuration per selected Generic input.
It checks 126 pairs across AArch64, X86, ARM and RISC-V. Each pair must
change at least one generic instruction in the body edits and switch
`legalized` from false to true for every machine function. Inputs with
only flag changes are excluded from this suite.

The register bank suite covers 39 more Generic inputs on AArch64 and ARM.
With `-simplify-mir`, it checks that each function gains a
`regBankSelected` field and each pair changes both a register class and
a generic instruction. A reverse delta for `ret42.ll` checks field removal
and the diagnostic for a damaged line in the removed field.

Use `--passes` to run both subsets together with the other 17 inputs
that produced machine functions without translation failures. It checks
182 distinct Generic files at one later boundary each. Of these, 173
pairs have generic instruction edits, two change COPY instructions
without generic instruction edits and seven change only the register
bank selection flag. Three of the 173 stop at a failed Legalizer.
The suite checks all 122 affected function names and reports LLVM's
missed legalization remarks before any fallback.

The opcode suite counts 282 of the
283 pinned generic opcodes in edits across 54 LLVM IR inputs. It checks
`G_INSERT` separately using
LLVM's AArch64 `select-insert-extract.mir` and FileCheck. These counts
measure file reconstruction coverage only.

### All Generic and GlobalISel IR files

The optional `--all` suite includes `--generic` and one IRTranslator
configuration per additional `CodeGen/*/GlobalISel/**/*.ll` file. It uses
the pinned LLVM lit Python package to read RUN directives for test setup.
It selects target options from the first positive llc invocation (or the
first llc invocation for negative tests), applies simple upstream
substitutions and uses the `ok.ll` part of the split pointer authentication
test. It does not execute arbitrary RUN commands or test every configuration.

The bootstrap builds six targets. Build the five additional targets in a
separate directory with the same compiler and pin, or set `MIR_EXTRA_LLC`
to an existing matching llc containing them.

```sh
llvm=$PWD/.build/llvm
pin=$(cat "$llvm/source-pin")
ninja -C "$llvm/out" split-file
CC=${CC:-clang} CXX=${CXX:-clang++} cmake -G Ninja -S "$llvm/src/llvm" -B "$llvm/extra" \
  -DCMAKE_BUILD_TYPE=Release '-DCMAKE_CXX_FLAGS_RELEASE=-O0 -DNDEBUG' \
  -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF \
  -DLLVM_ENABLE_ASSERTIONS=OFF -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_ZLIB=OFF \
  -DLLVM_TABLEGEN="$llvm/out/bin/llvm-tblgen" \
  '-DLLVM_TARGETS_TO_BUILD=BPF;PowerPC;SPIRV;WebAssembly' \
  -DLLVM_EXPERIMENTAL_TARGETS_TO_BUILD=M68k \
  -DLLVM_APPEND_VC_REV=OFF -DLLVM_FORCE_VC_REVISION="$pin" -DLLVM_VERSION_SUFFIX="-gmir-$pin"
ninja -C "$llvm/extra" -j "${JOBS:-2}" llc
MIR_EXTRA_LLC="$llvm/extra/bin/llc" sh mir-infra/tests/mir-files.sh --all
MIR_EXTRA_LLC="$llvm/extra/bin/llc" sh mir-infra/tests/mir-files.sh --outside
MIR_EXTRA_LLC="$llvm/extra/bin/llc" sh mir-infra/tests/mir-files.sh --stops
```

The pinned corpus produces 1,267 reconstructed pairs across 11 targets,
including seven module-only pairs and 24 pairs with expected translation
failures. The harness checks the names of all 68 affected functions and
requires exact flag edits in the four flag-only pairs. It stops at
IRTranslator, before fallback selection. The two inputs rejected without
usable MIR are checked separately with FileCheck.

### GlobalISel runs outside those directories

The separate `--outside` suite looks for explicit GlobalISel requests or
stops at IRTranslator, Legalizer, RegBankSelect or InstructionSelect in
other CodeGen IR tests. It takes one matching configuration per file,
enabling the experimental AArch64 SVE translator for scalable IR unless
the test specifies the option. It checks 1,217 IRTranslator pairs,
including one module-only pair and 21 with expected failures in 432
named functions. Another 16 inputs must exit with LLVM errors matching
their upstream FileCheck directives.

Four additional pairs cover two SPIR-V tests with target-specific or
print-only RUN lines. They check debug value ordering after type assignment
and follow an unsigned add with overflow through translation, prelegalization
and instruction selection. Together these make 1,221 reconstructed pairs.
This suite needs only SPIR-V from the extra build.

### Explicit IRTranslator stops

Run every explicit IRTranslator stop in the pinned LLVM IR tests with
the extra targets above and the matching LLVM utilities.

```sh
ninja -C "$llvm/out" opt not
MIR_EXTRA_LLC="$llvm/extra/bin/llc" sh mir-infra/tests/mir-files.sh --translator
```

The 300 RUN lines across 220 files produce 292 reconstructed pairs and
eight expected RISC-V failures checked with LLVM's `not` and FileCheck.
The suite preserves different target configurations, both AMDGPU `opt`
pipelines and the AArch64 MIR reimport.
It runs FileCheck on 291 successful configurations, including the
space-separated stop in `irtranslator-weird-alloca-size.ll` and both
AArch64 tests under `DebugInfo`.
For `irtranslator-dilocation.ll`, it checks the four debug locations in
the rebuilt body and leaves the assertion-only debug trace untested.

### Explicit stops after translation

The `--stops` suite groups 358 RUN lines from 166 LLVM IR files by
input, pass and llc options. It checks both sides of
Legalizer, RegBankSelect, InstructionSelect, Localizer, AMDGPU register
bank legalization, both AArch64 legalizer combiners and the RISC-V
prelegalizer combiner. Before checks read the original old file and
after checks read the reconstruction. Explicit GlobalISel runs abort
on failure. The suite needs M68k from the extra build.

For 46 explicit GlobalISel runs with later stops, the old file comes
from immediately before InstructionSelect. The new file comes from the
upstream stop, including 31 runs that stop before or after FinalizeISel.
The suite checks the transition to selected MIR for 581 function instances.
The X86 switch test checks the accompanying pass trace with FileCheck.
The AArch64 TLS test requests a verifier stop without a FileCheck command.
The ARM test `pr35375.ll` supplies a CHECK directive without invoking
FileCheck, so the suite runs that check on the reconstruction.

Of 357 pairs, 347 change a machine function body, five change only the
legalization flag and five require an empty delta. The latter include
one RISC-V combiner run and four default-selector configurations of
`AMDGPU/shift-select.ll`.

## Format and checks

* `NativeRun/v1` uses four-byte big-endian byte counts and canonical UTF-8
  JSON frames. A trailer commits the preceding bytes. The events carry
  sequence, parent, invocation, occurrence, PM, function and selector. Each
  `Side/v1` retains the printed module and MIR and a `MachineSnapshot/v22`
  with ordered instruction, register, memory and CFG facts. Memory operands
  include LLVM's LLT or null for an invalid type. The snapshot also records
  intrinsic IDs and base names, AMDGPU wave size, whole-wave mode, LDS context and the
  workitem X preload register, mask and maximum ID when available.
  Version 6 records LLVM's `wouldBeTriviallyDead()` for each instruction.
  Version 7 adds an `addressMode` entry for each memory instruction.
  AArch64 immediates carry both the byte unit and signed byte displacement.
  Register offsets preserve the index operand, sign and scaling bits.
  X86 supports a single base and immediate displacement with a precise
  memory descriptor. Other modes use null.
  Version 8 captures call frame opcodes from LLVM target instruction info.
  Inline assembly and calls retain external symbols and named globals as
  hex bytes with offsets, target flags and the address space for globals.
  Version 9 records each shuffle mask in LLVM operand order, including
  the negative sentinel for an undefined lane.
  Version 10 includes the scalar pointer address space, LLT width, data
  layout width and integral representation flag in register identity.
  Version 11 extends these facts to fixed pointer vectors and records
  the lane count. Version 12 records the LLVM data layout index width
  for each pointer address space, including inherited defaults.
  Version 13 records the AMDGPU IEEE flag and separate input and output
  denormal modes for FP32 and FP64/FP16 from SIMachineFunctionInfo.
  Version 14 records the LLVM type of floating immediates alongside
  their raw bits so that half and bfloat constants remain distinct.
  Version 15 records the AMDGPU DX10 clamp mode from SIMachineFunctionInfo.
  Version 19 records the data layout text of the input file, which `llc`
  replaces by the layout of the target triple.
  Version 16 records the attributes that MIR prints after the operands, and
  the name of each synchronization scope. Version 17 records alias and
  range metadata for more ordered effects and, in a function with an atomic
  access, for each access. Version 18 records the IR object of each access
  in such a function. Version 20 records the underlying object of the IR value
  of each access: an argument, an alloca, a global variable or an unknown value.
  Version 21 records the position of this IR value in its function, if it is an
  argument or an instruction, and the position of the IR block of each machine
  block.
  Structural tools still read v1 through v14 snapshots. Strict replay
  requires the original adapter. Unsupported operands refer to the raw MIR and
  block ordinary value matching.
* Reports with function pairs use `MachineReport/v4`. Each pair's
  `diff` is a `MachineDiff/v1` over the complete `Side/v1`, including
  facts, printed MIR and module text. Pass that object and the old side
  to `mir-check apply` to recover the new side without the original run.
  Apply checks the source, each old field, target digest and canonical edit
  order. Replay compares the entire reconstruction with the independently
  frozen target. Regenerate older reports and evidence before
  replay with the new checker. Import-only inventories remain v1.
* `src/Graph.cpp` checks MRI indices, dominance and PHI incoming edges.
  LLVM GraphTraits, dominators, postdominators, loops and SCCs operate on the
  frozen graph. Register units give conservative within-block physical
  dependencies. A regmask invalidates the local reaching-write map.
  Finalized bundles retain all MRI sites. A virtual definition repeated
  on the bundle header resolves to the member's actual result slot.
  Internal reads depend on earlier members. Header summaries do not
  overwrite incoming physical registers. Bundles remain opaque to matching.
* `src/Align.cpp` interns full ordered structural keys across the two
  graphs. A hash collision cannot establish identity. The matcher
  synchronizes consumers, admits mutually unique proposals, then rechecks
  residual pairs of repeated shapes with a matching nonliteral input. A context
  pair can still need an input relation. Position changes have separate
  drift, reorder and cross-block records. Movement keeps execution and
  ordering obligations.
* `src/Regions.cpp` follows unmatched definitions from paired use slots.
  Shared rewritten producers join outputs. Constants and matched inputs
  stop a slice. Explicit joints record cross-region interfaces. The builder
  uses IntEqClasses. Replay checks the supplied plan via connected components
  and a separate forward scan of use sites and live-outs in `src/Audit.cpp`.
  PHI ports record the predecessor and both original operand indices.
  Unpaired well-formed PHIs stay in the slice, including backedges.
  Each `phi-transfer` obligation lists the predecessor, operand, definition
  and result slot of each incoming value. A `branch-guard` port retains
  both register types when legalization changes a condition. A reversal of
  the explicit G_BRCOND and G_BR targets requires a complementary predicate.
  Its port keeps both destination orders even for an unchanged condition.
  At instruction selection, a direct branch to the same block records both
  opcodes and operand lists in a `branch-route` obligation. The guard port
  carries the selected operand index and register location, including
  implicit condition flags. A physical read still leaves a state gap.
  These obligations describe what a semantic consumer still needs to establish.
  An unbundled DBG_VALUE with only debug reads, literals and metadata
  has a separate `debug` owner. The opaque event and raw MIR are retained.
  Matching `INLINEASM` events can anchor consumers when their ordered
  operands agree after virtual register renaming. An `inline-assembly`
  obligation retains both operand lists, including ties and clobbers.
  Output-only assembly still requires a relation between executions.
  Legacy snapshots and asm-goto instructions cannot supply this anchor.
  When a region reaches the only call in a non-nested frame within one
  block, the region includes its setup and destroy instructions even if
  a register mask breaks the stack pointer dependency. The `call-frame`
  obligation records the three indices and the call operands. All three
  instructions retain their effect and order obligations.
  Loads and independent choices retain their own obligations.
  Ordinary loads and stores can anchor consumer slots in matching ordered
  event sequences. A `memory-access` obligation retains both memory
  descriptors, address types and value types across register bank selection
  or repacking of the same bytes. Snapshot-local object IDs do not establish
  aliasing or equality. A `memory-group` port roots a split or merged
  access at all its events, including stores without results. Each member
  retains its own descriptor, register constraints and ordering obligation.
  The checker requires contiguous byte ranges, compatible alignment and
  matching pointer displacements within the split side. Relating the two
  base pointers and proving the values and memory states remain separate
  obligations. Scalar projection cannot consume this port as a value.
  A change to a load's pointer type or byte count creates a one-to-one
  group with a `load-range` obligation for both pointer types and sizes.
  The original access does not establish that reading extra bytes is safe.
  A selected access can also form a one-to-one group. Both instructions
  stay in the region with all their operands, even when an address
  expression folds into a single instruction. A missing memory descriptor
  remains null. The access width does not establish an alias relation.
  Volatile, atomic and reordered accesses still need
  separate treatment. AMDGPU exits retain changes in bank or class in
  `exit-registers`. Returns with an undef SGPR address retain the address
  obligation on each side. The raw graph keeps its opaque nodes.
  An `unused` owner requires a removable SSA instruction with explicit
  virtual results and no remaining non-debug users of any result.
  An ordinary COPY may read a full physical register. Physical writes and
  implicit register operands remain ineligible.
  The checker verifies this closure against MRI, including unresolved uses.
  Older snapshots lack the removal predicate and retain gaps for these nodes.
  Unresolved effects, unclassified nodes and non-SSA transitions stay
  visible. A structural check alone establishes no semantic verdict.

## Public workflow

Build the Lean executable and libraries with the repository's pinned toolchain.
Put the corresponding `lake` and Python 3 on PATH. Use a new output directory.

```sh
lake build
gm=.lake/build/bin/gmir
"$gm" pass tests/gmir/legalize-i8.ll --pass legalizer --strict-ci --output sample/proof
"$gm" replay --strict --evidence sample/proof
"$gm" diff "$dir/before.mir" "$dir/after.mir" --forward --output sample/diff
```

`pass`, `diff`, `offline`, `analyze`, `check`, `eval`, `prove`, `export-lean`,
`verify` and both forms of `replay` dispatch to C++.
Missing binaries and unsupported options are errors. The variable
`GMIR_MIR_ENGINE` can be unset or `native`. Other values are errors.

### Check GISelValueTracking against the pinned compiler

```sh
gmir-native analyze examples/value-tracking.mir --llc .build/llvm/out/bin/llc \
  --mtriple aarch64 --function test --rewrite examples/ctlz-nonzero.mir
python3 mir-infra/tests/value-tracking.py
```

The public `gmir analyze FILE --llc TOOL` command uses the same C++ path.
It binds source register and block IDs while LLVM's MIR parser still has
the slot maps. It checks canonical MIR and the complete printer stream
against the requested tool. A mismatch, missing definition or printer
failure stops the request. Pass `--integer-only` explicitly to omit the FP
printer. Both invocations use the same target flags and optimization level.

Without `--rewrite`, the JSON body contains instructions only. Block starts,
definitions and uses index that array. Use the function's `index` to recover
module order. A block's `weights` preserve explicitly written successor
weights, while `probabilityNumerators` use LLVM's denominator of 2^31.
Explicit `bbId`, non-default `liveInMasks` and IR block references are
reported when present. A PHI's `incoming` pairs follow MIR operand order,
independent of predecessor order. Each `blockRef` names the source block
alongside the internal block number.

With `--rewrite`, the output includes conditional assumptions
for the matching live-ins. Lean assumes these facts when proving the rewrite.
The comparison checks agreement with LLVM and does not prove its analysis.
For saved printer output, supply the matching YAML MIR and target. For example,

```sh
.build/llvm/out/bin/llc -mtriple=aarch64 -passes='print<gisel-value-tracking>' \
  examples/value-tracking.mir -o canonical.mir 2>facts
.lake/build/bin/gmir analyze canonical.mir facts --mtriple aarch64 \
  --rewrite examples/ctlz-nonzero.mir
```

Saved reports use the register names in the supplied MIR. Use the canonical
file emitted alongside the report if LLVM renumbered the input. Integer and
FP reports can be separate files and may omit definitions. The importer
checks operand identity, fields and widths, and leaves absent fields unset.
The caller is responsible for the provenance of saved facts.

Without `--llc`, the native index uses the embedded triple or an explicit
`--mtriple`. For targetless MIR it looks for a unique match among the six
pinned targets using physical registers and instruction names. An ambiguous
match requires an explicit triple. LLVM still verifies the machine function.
An inferred triple does not establish the pointer layout of the source.

For a new pass manager dump, each printer report must match the adjacent
machine snapshot. When both sides surround a report, they must agree.
Repeated functions appear in `snapshots` in input order. Select a unique
snapshot with `--pass` and `--function` before using `--rewrite`.
A target-independent dump with only typed virtual registers can use LLVM
as a parser alone. Its `parserOnly` tag supplies no target or ABI facts.

A saved printer report alone supplies conditional facts, without a machine
function or definition checks. These records carry `reportOnly: true`.
Use the matching YAML MIR to check the binding.

### Verify an LLVM pull request

```sh
gm=.lake/build/bin/gmir
"$gm" verify --pr "$number" --strict-ci --output review
"$gm" replay --strict --evidence review
```

The default native path uses Git and an authenticated
`gh` to pin current main and the head, check the complete file list and apply
the full diff to a private index. Conflicts stop the run. Only changed CodeGen
tests supply obligations. Implementation files are listed for separate review.
MIR tests compare the two compiler outputs and independently check the
FileCheck expectation against the input. If main fails to compile, the
driver also checks the patched output against the input. Unsupported
captures are recorded per run. IR requires explicit GlobalISel and
target flags. On Linux, it builds target-specific llc binaries from main and
the patched tree with CMake, Ninja, Clang, LLD and bubblewrap. The pinned
importer reads their MIR at the reported stops. A comparison of two stages
of the patched compiler is labeled separately. A missing main endpoint
remains unsupported. An unchanged pair supplies no Lean proof.

For PRs, `countsByComparison` groups dispatched checks by their endpoints.
When every refutation concerns an expectation, the single or batch summary
reports `EXPECTATION_REFUTED` and keeps exit code 4. The
`expectationRefutations` count is included in `refuted`. Inspect
`patched_refines_main` for comparisons between the two compiler outputs.
Skipped tests and local value slices do not contribute to those counts.

Pass multiple numbers after `--pr` to check patches independently on one
pinned main. The driver preserves the first occurrence of each number.
A batch accepts up to 256 distinct PRs and produces a combined report
with one replayable `pr-NUMBER` directory per PR. Replay the parent
directory to check the shared baseline, proof settings and totals.
A fixed `--base-llc` and `--head-llc` pair applies to a single PR only.

Use `--equiv` with `verify --pr` or `verify --mir-checks` to require
both directions for each changed function. The report keeps
`forwardStatus` and the reverse result, including any counterexample.
A refutation in either direction refutes equivalence. A missing reverse
proof prevents an equivalence claim. Strict replay reconstructs both
directions. This option is incompatible with `--diff-only` and `--forward`.

Retain `native-llvm.git` and `native-tools` under `GMIR_CACHE` (default
`.build` for PRs). Strict replay rederives the patch and endpoints with these
local objects and binaries. It needs neither a live API nor a new build.

Concurrent requests for the same revision and target share one build
through `flock`. Set `GMIR_PR_CACHE_MIB` to limit the total size in MiB of
the published `llc` binaries in `native-tools`. Use the same setting for
all writers to a shared cache. The default is unlimited. A limit of zero
allows only cache hits. A build that would exceed the limit fails without
evicting any compiler needed for replay. Temporary build files and Git
objects are outside this limit.

For trusted local builds, pass `--pr-tools tools.json` to both
`verify --pr` and `replay --strict`. The manifest maps each full Git ID
(main commit and patched tree) to backend names such as `AMDGPU`.
Each backend entry supplies an absolute executable `path` and its
`sha256`. These binaries run outside bubblewrap. The driver checks the
digest and the `-gmir-<ID>` suffix of the LLVM version before compilation.
Replay requires the same binary contents and can use different paths.

For MIR, this option requests three comparisons alongside FileCheck.
The driver checks each compiler output against the raw input and compares
the patched output against main. If one compiler fails, the report keeps
the missing comparison and still checks the successful output against
the input. Counts include separate obligations for the same function.

### Check LLVM IR against an IRTranslator dump

```sh
gm=.lake/build/bin/gmir
"$gm" validate input.ll translated.mir --output translation --strict-ci
"$gm" replay --strict --evidence translation
```

LLVM parses both modules and verifies the machine instructions.
The native driver uses the declared data layout for GEP offsets and
derives argument and return registers from the source signature.
It checks single-block integer and integral p0 computations on
little-endian AArch64, including supported fixed and scalable vectors.
The report records both refinement directions for the extracted rewrite.
The IR lowering and ABI mapping are trusted parts of this check.
Unsupported operations, effects and ABIs stay visible, as do functions
missing from either input. Strict replay regenerates the rewrite from
the two saved inputs and checks each claimed direction in Lean.

### Check one pass on tests from a pull request

```sh
gm=.lake/build/bin/gmir
"$gm" pass "$number" --strict-ci --output mir-pass
"$gm" pass "$number" --pass legalizer --strict-ci --output ir-pass
"$gm" replay --strict --evidence mir-pass
```

Both commands check that the complete patch applies to pinned main.
They read changed CodeGen tests from the submitted head and run the
local instrumented compiler on each input.
The first command follows MIR pass pipelines.
The second selects a pass on GlobalISel IR inputs.
Use `--run` to supply one explicit llc command.
An IR file without RUN lines needs an embedded target triple.
A matching stop-before becomes stop-after to capture both pass callbacks.
The report records the original RUN, test revision and unsupported inputs.
The forward claim covers the pass in this compiler.
Use `verify --pr` for FileCheck expectations or patched compiler comparisons.

### Compare two trusted compilers

```sh
gm=.lake/build/bin/gmir
"$gm" review test.ll test.mir --base-llc "$base" --head-llc "$head" --output pair
"$gm" replay --strict --evidence pair --base-llc "$base" --head-llc "$head"
```

Use a PR number in place of the files, or pass both compilers to
`verify --pr`, to compare their outputs on the patched tests.
The supplied executables are caller-trusted and identified by content.
Their association with the revisions is the caller's responsibility.
Replay requires both executables again and checks their digests.
MIR comparisons use the specified machine pipeline.
IR comparisons use explicit stops or the inputs to legalization and bank selection.
The report retains unsupported RUNs and compilation failures alongside
the results for successful runs. Unchanged endpoints count as skipped.
For an explicit IRTranslator stop, review also checks the head output
against the source IR, even if the base compiler failed. The separate
`validationCounts` contribute to the strict verdict. A successful
validation does not clear a compilation failure. Use `--diff-only`
to skip the independent check.

### Verify a MIR FileCheck expectation

```sh
gm=.lake/build/bin/gmir
"$gm" verify --mir-checks mir-infra/tests/expectation.mir --strict-ci --output expected
"$gm" replay --strict --evidence expected
```

This checks forward refinement of a concrete expected body against the input.
Each llc RUN supplies a machine pass list, target options and a FileCheck
pipe. The driver checks every pipeline in order, using its own check prefixes
(`--check-prefix` or `--check-prefixes`, default `CHECK`). Direct verification
rejects unrecognized commands. PR discovery records unsupported pipelines and
continues with recognized ones.

Each function needs one entry block, a matching label, an exact live-in
anchor (or the first instruction when there are no live-ins), contiguous
`-NEXT` lines with literal instructions and fresh virtual register captures,
and an explicit return. Strict replay recovers the ordered commands, imports
both endpoints again and runs LLVM FileCheck on each printed expectation.

The report uses `expected_mir_refines_input` and `pairCheck: not-run`.
The theorem concerns these two bodies under the selected semantic profile.
The named passes do not run. A successful proof gives no guarantee that a
compiler build produces the expected MIR or that register allocation succeeds.

### Prove a MIR file diff from LLVM IR

Use `--file-diff` to stop LLVM on both sides of a machine pass.
This example checks two legalization regions in one function.

```sh
gm=.lake/build/bin/gmir
"$gm" pass mir-infra/tests/file-diff.ll --pass legalizer --file-diff \
  --strict-ci --output legalized
"$gm" replay --strict --evidence legalized
```

The driver checks the pass callbacks for the two separate invocations.
It records `captureSource: llvm-stops` and leaves the same-invocation
`pairCheck` at `not-run`.
Use a RUN line without stop options, or provide one with `--run`.
Strict replay regenerates both MIR files and the canonical delta from
`input.ll` with the pinned compiler.

For a saved `mir diff-mir` delta, supply both endpoints for comparison.
This example requests both proof directions.

```sh
"$gm" diff legalized/input.mir legalized/right.mir --delta legalized/delta.json \
  --strict-ci --output compared
"$gm" replay --strict --evidence compared
```

Both routes require `mir-check apply-mir` to reproduce the new file
byte for byte before LLVM imports the old and reconstructed functions.
Inspect `delta.json` for the file edits and `machine.json` for the SSA
regions derived from the imported endpoints. In the example, the seven
edits include register declarations and a property change. The two
value rewrites in `binding-0.json` replace truncation and zero extension
with masks of 255 and 65535. In `claim-0.lean`, the first result feeds
the second rewrite through an unchanged addition.

The scalar proof plan `region-sequence` checks each closed rewrite and
composes it with the unchanged instructions and return in Lean.
Only the resulting function theorem establishes refinement.
A local counterexample can disappear at a later use.
For example, changing the first mask to 65791 preserves bit 16,
which the second mask discards after the addition.
The first region is refuted and the function remains `UNKNOWN` unless
Lean checks a complete proof or a function counterexample.
For small functions without separable cuts, `whole-program` checks the
complete computation directly.
Review the scope, direction and verdict for each function.
For example, the pinned AArch64 `shift-logic.ll` with
`--run 'llc -mtriple=aarch64-linux-gnu -global-isel -global-isel-abort=1 %s'`
at the legalizer yields four composed proofs and two proofs of forward
refinement for returned `G_ANYEXT` values. For the latter, Lean checks
that the widened target agrees on the low bits and supplies a valid
choice of the high bits. The reverse direction has counterexamples for
both functions. Two further functions remain unsupported.
Strict CI reports `PARTIAL` and exits with code 6.

### Capture and replay constraints

The native driver runs local llc RUN lines using a restricted argument list,
with no shell evaluation. FileCheck is run separately by the test suite.
`--llc` must identify the local `mir-llc`. `--diff-only` skips Lean entirely.
`offline` accepts local `Capture/v1` directories with a base pair, a patched
pair, or both. It checks the pin, fixed names, hashes and complete pairs.
Each supplied log must match the requested pass and occurrence and LLVM's
printer output for both snapshots. A pair without a log stays
`supplied` with `pairCheck: not-run`. A separate patch or sensitive paths
still require format review. Strict replay checks the ordered builds against
the same manifest in each run. Older offline requests lack this build binding
and require recapture.
For proof jobs the only Python process in the native workflow is
`python3 -I -S mir-infra/lean_bridge.py`. It transports a fresh task to
Lean, runs leanchecker and the model trust check, and enforces timeouts.
If the driver has a [content key](../docs/reference.md#the-check-of-the-lean-library)
for the last two, it starts these programs itself, or it uses a stored success.

Evidence contains the request, inputs, run streams, structural report,
per-pair bindings and verdicts. Proofs add the model identity and Lean
claims. Replay recaptures inputs with the local compiler, compares the
timeline and snapshots, runs only the structural checker, regenerates
bindings and claims, and checks the generated source in a private directory.
It never executes code from the evidence directory. The local compiler,
C++ projector, Lean installation and built libraries are trusted inputs.
Hashes bind the evidence to those inputs and do not authenticate its author.

`--lean-seconds N` sets the limit on each whole-function Lean process. The
default is 90 seconds. The environment variable `GMIR_LEAN_SECONDS` can only
lower this default, and the option has priority over it. `--witness-queries N`
limits the queries that make a counterexample smaller. See
[Limits of a search](../docs/reference.md#limits-of-a-search). A reduced
time limit is recorded in v3 capture and offline
requests and applied again on strict replay. A timeout without a checked
claim yields TIMEOUT with a reason that names the limit. Independent local
claims retain their own budget. If a check of a recorded theorem reaches
the limit, replay reports `REPLAY_INCOMPLETE` and not a rejection. An unresolved function, direction or value slice
without a claim stays TIMEOUT or UNKNOWN. Replay retains its search diagnostic without
retrying the search. A missing proof or counterexample fails replay.
The bridge source is part of the model identity,
so proof packages from before this bridge change require regeneration.

No process may stay after a run. On Linux, `gmir-native`, each worker and each supervisor of a command ask for a signal
when their parent ends (`endWithParent` and `runGroup` in `gmir/Workers.cpp`). The supervisor and its command are a
process group, and the supervisor stops the group. Lean has a session of its own because of its time limit. In that
session, a process of the bridge holds one end of a pipe and stops the session when the bridge ends.

Native witness arrays use JSON integers through `2^64 - 1` and decimal
strings for larger unsigned bit patterns. This preserves all bits across
the LLVM JSON reader and strict replay. Evidence generated before this
change to the Lean model must be regenerated.

Use `--semantic-profile auto` (the default), `gmir-v1`, `gmir-to-machine`
or `machine`. Explicit profile requests are recorded in v4 capture and
offline requests and must agree with the captured stages. The selected
SSA profiles cover a gfx1250 HSA Wave32 block with a single VGPR add,
physical input and output COPYs and SI_RETURN. The checker tracks the
full incoming frame, EXEC, SCC, memory and logical continuation. It checks
operand commutation, register renaming and supported overflow flags.
An extra inline V_WRITELANE_B32 or S_CMP_EQ_U32 can distinguish the
blocks even with EXEC zero. Lean checks every reported counterexample.
Unsupported stages or effects remain explicit gaps.

The supported straight-line profiles include a scalar AArch64 W0/X0 return,
a scalar RV32 or RV64 X10 return with X10 through X17 inputs and ORC.B,
gfx1250 fallthrough or S_ENDPGM with up to four consecutive VGPR outputs
or ordered virtual observations, and gfx600 SGPR0_SGPR1 epilog. The C++ generator
renders the actual instruction lists separately from the expression DAG.
Lean checks their link with `regionRule` and proves `Program.Refines` or its
negation. For one closed interior rewrite, the projection can compose a long
common context, up to 16,384 source instructions per side. Above 512
instructions the renderer breaks the common parts into blocks of at most
192 instructions and uses a parametric terminal proof. Size, source byte
and time limits still apply. The test suite exercises the 5,000-step
chain in each half. The optional 50,000-step stress case exceeds the limit.

AMDGPU `G_FLDEXP` requires IEEE mode and preserved input and output
denormals at the operand precision. The legalizer proof checks signed
exponent clamping before narrowing. For padded three-lane returns the
source can reuse a target padding choice only through a checked choice
plan covering all returned bits.

For little-endian bitcasts between fixed vectors and scalars, the DAG
and the program split or merge only lanes with overlapping bits. A poison
input affects each result lane it contributes to. On AMDGPU a register-only
sequence of COPYs and equal-width pointer bitcasts can also preserve the
raw bits of integral 32- or 64-bit pointers. This claim observes physical
registers and covers neither address translation nor dereferencing.
The pinned legalize-bitcast.mir test has one case that reads eight VGPRs
with only four declared live-ins. The missing units remain unsupported.

The matcher can synchronize repeated consumers along a verified def-use
chain. A sequence of up to 512 closed cuts uses one local theorem per
distinct statement and a balanced tree of Lean composition proofs. The
binding records the exact renamed program, cuts, retained constants and
killed registers. The program theorem checks every context and boundary.
For smaller graphs the projector can release masks or conflicting input
correspondences, then recompute ports and components. The structural cuts
stay visible in machine.json. The binding records the resulting proof cuts,
their members and exits.

Local statements carry up to four outputs and normally up to four inputs.
A single modular sum can use up to 32 inputs. Lean checks reassociation
and commutation on values including poison. Native single cuts can have
up to 128 nodes, subject to the same expression expansion budgets. The
generic worker retains its 16-input and 64-node limits. Identical
statements in one job reuse a checked claim by full canonical comparison.
A local counterexample is reported separately. The function verdict
requires an independent program theorem, including for a refutation.
A bounded gfx1250 SGPR or VGPR profile also handles explicit branches,
parallel PHIs and backedges via `Program.refines_of_blocks`. Its block proofs
cover all instructions and edges independently of candidate matching.
The v3 control binding numbers virtual registers by defining instruction.
A backwards walk from readers on both sides includes PHI uses on incoming
edges. Each non-entry block carries its inputs through the body. The kernel
checks all these relations and the link to each block, including when
several blocks share a proof of the same local rewrite. The search accepts
up to 512 blocks and 4096 instructions per side, subject to the existing
transport and kernel budgets. Earlier control bindings need regeneration.
For a layout change, the binding records the old block index
at each new position. Lean checks the permutation, its inverse and the
actual jump targets with `Program.Refines.relabel`. Refutations execute
both programs in their original order.
Failure to prove a local rewrite cannot refute a whole program.

For deterministic scalar programs, `--total` checks that the source
returns on every defined entry and that the target refines it there.
The v2 request and the report bind this mode and the input registers.
For CFGs, C++ proposes a rank from SCCs and guarded countdown steps.
Lean checks every edge, including parallel PHI updates. A checked cycle
can refute totality even when both executions diverge. Running out of
steps leaves the result UNKNOWN. Memory, wave and choice bindings lack
this termination contract and report UNSUPPORTED.

Integer lowering preserves modeled overflow and comparison flags through
explicit poison guards. Each use of a G_IMPLICIT_DEF gets a definition of
its own. If the two sides align, such a choice can use
ChoiceProgram with a deterministic prefix, a fresh choice and a common
suffix. The value is never treated as a shared deterministic constant.

For converged AMDGPU readlane and readfirstlane, the wave model observes
the selected lane and the complete returned tuple. All reads must use the
same selector. The continuation may use broadcast values and constants.
An inactive, absent or nonuniform selection is unavailable on both sides.
A refutation must exhibit an available selection. Static LDS reads require
matching subtarget and machine function context with an immediate size
and no unresolved local allocation.

A packed AMDGPU workitem X read uses the same entry word as an explicit
COPY of its preload register. Both snapshots must provide the same context,
a full live-in VGPR31 or VGPR0, mask 1023 and maximum ID 1023. The proof
extracts the low ten bits in both the rule and the instruction stream.
This profile supports scalar returns and a single terminal store.

For plain AMDGPU reads, OrderedLoads/v2 binds the address space and
pointer width of each access. Flat, global and constant pointers use
64 bits and share storage. Local and private pointers use 32 bits and
have separate storage. Vector loads check the whole range and keep
poison separate for each lane. The common read prefix preserves order,
alignment and size. Plain scalar loads of non-byte-sized integers read
whole bytes and give poison for nonzero padding before extension, as
specified by LangRef for `trunc nuw`. This check does not constrain the
arbitrary high bits of a wider destination register.
Single scalar reads can also use separate accesses
to check narrowing or refute a stronger requirement. An extending G_LOAD
keeps its arbitrary high bits in the program. A proof must account for
all target choices and all outputs together. A single volatile global
read uses a separate request and response model. Atomic reads remain
unsupported.

For a plain, aligned gfx1250 global store using a p1 register pair, the
driver can refute refinement with MemoryProgram. It uses sequential memory
with no interference and observes the returned registers and memory. The
witness records its entry values, probes and resulting bytes. This path
can return UNKNOWN when the bounded witness does not distinguish the sides.
It cannot conclude equivalence from a failed search.

The AMDGPU floating-point profiles check sign operations, constants,
canonicalization, typed conversions and integral rounding.
The floating program checks `nnan` and `ninf` at the instruction that
carries them, including the rounded result. A select checks only its
chosen value. With preserved denormals, `nsz` on arithmetic allows
independent zero signs for each operand. All users of one result still
observe the same bits. Unsupported flag combinations fail binding.
On gfx1250,
FMED3 and CLAMP use the captured IEEE and DX10 clamp settings and the
input and output denormal modes. In IEEE mode with preserved
denormals, `amdgpu-fp-cfg/v1` can prove removal of a widening and narrowing
pair in a branch, including when the arm becomes empty. Its block proof
checks the branch condition and parallel PHI assignments on each edge.
Each exit observes every physical register written on either path. The
model distinguishes half and bfloat conversions and rejects ambiguous
16-bit casts. A signaling NaN can refute the reverse direction.

The scalar profiles are deliberately bounded. General memory, vector,
floating point, arbitrary flags, register aliases, changed control flow,
multiple compiler builds, patched inputs and arbitrary target instructions
need further model support. Unknowns and unsupported inputs retain their
verdicts. Strict exits are 0 for proof, 3 for unsupported, 4 for refutation,
5 for unknown, 6 for partial and 7 for empty. Malformed requests fail with
a diagnostic. A successful strict replay can confirm a refutation or an
empty result. Read the summary.

## Diagnosing a failed input

The native driver prints the LLVM error, a short summary and a single-line
`mir-diagnostic: ` JSON record on stderr. The record uses `MirDiagnostic/v1`.
For example, inspect errors from a comparison with

```sh
gmir-native diff before.mir after.mir --diff-only 2>diagnostics.log
sed -n 's/^mir-diagnostic: //p' diagnostics.log | jq .
```

Use `stage`, `code` and `reason` to group failures. LLVM input errors include
the original file, side, pass, command arguments and compiler stderr. When
LLVM reports a location, `line` and `column` are one-based. MIR function and
block names inferred from surrounding text are display hints. For an SSA or
semantic gap tied to a captured instruction, inspect its zero-based `mi`,
`opcode` and `instruction` object. A transformed instruction may have no
source location. For a malformed run, `mir` and `mir-check` report the frame
number and byte offset when available.

Diagnostics leave stdout, evidence and exit codes unchanged. A coverage gap
can appear during a successful structural comparison or replay. The census
stores pass diagnostics and failed replay diagnostics in `summary.json` under
`diagnostics`, with counts under `summary.diagnosticCodes`. It skips duplicate
diagnostics from successful replay.

## Regressions

```sh
sh mir-infra/tests/capture.sh ../.build/samples
sh mir-infra/tests/standalone.sh ../.build/samples
sh mir-infra/tests/full-sides.sh ../.build/samples
sh mir-infra/tests/no-fallback.sh .build/dispatch
MIR_SAMPLES="$PWD/.build/samples" python3 mir-infra/tests/test_native.py -v
sh mir-infra/tests/workflows.sh
sh mir-infra/tests/isolated.sh .build/isolated
```

During development, select affected tests by name. Omit the selectors above
for full runs. Use a fresh directory for each isolation or census run.

```sh
MIR_SAMPLES="$PWD/.build/samples" python3 mir-infra/tests/test_native.py -v Native.test_pass_run_discovery
sh mir-infra/tests/workflows.sh test_analysis.Analysis.test_header_layout
sh mir-infra/tests/isolated.sh .build/check-chain chain
python3 mir-infra/tests/census.py .build/check-ubfx --file postlegalizercombiner-ubfx.mir
```

The isolation and dispatch tests hard-link executables into each fresh directory
and copy them if linking fails. On success they remove staged tools and model
copies, keeping reports and evidence. On failure they leave the directory for
inspection. The CI shard runner deletes its temporary tree after saving the log.

Isolation accepts one or more suite names (Python filename stems, `chain`,
`expectation`, or `pull-request`). Each selected suite still runs its replay
checks. The PR suite replays with its remote and API removed. All other
suites replay with the search executable removed. Repeat `--file` to check several complete LLVM
inputs, and pass `--historical "$CONTROL_MIR"` when selecting the historical
control. The summary marks these runs as focused. Add `--proof` to include
Lean and strict proof replay.

The first three paths are relative to `mir-infra`. Capture compares compiler
output and diagnostics with capture off and on. The core tools are run with
`PATH=/missing`. The Python black-box suite is a test harness only. The
workflow suite invokes the original repository tests using the public
executable. The isolation test stages a runtime with just the bridge, removes
the search executable for replay and rejects a missing request and a forged
claim. Tests using real library checks can take several minutes each.


The full-side test checks every complete source, delta and reconstructed
target for the original 40 pairs. The dispatch test runs the public CLI
with an empty executable search path and checks both missing backend and
missing search errors. The negative tests also reseal mutated streams.
The local checker can check structure against such a stream. Strict
workflow replay additionally checks it against fresh compiler output.

The workflow script selects the migrated original tests. The broader
legacy test suite also examines historical Python objects and files.
A successful native workflow run does not imply legacy suite parity.

### Comparing with the historical baseline

The native NativeBatch tests use the complete input set built by
tests/test_regions.py and require strict replay. Run the frozen LLVM
census separately with a fresh output directory.

```sh
python3 mir-infra/tests/census.py .build/native-census --historical "$CONTROL_MIR"
python3 mir-infra/tests/census.py .build/native-proofs --historical "$CONTROL_MIR" --proof
```

The default census mode executes public pass capture and strict structural
replay for the files named by the frozen importer selection. It inventories
bindings without running Lean. Each of the 152 selected functions must
have a binding, a region and a port, with no unassigned instructions or
unresolved ports in the structural report. The proof mode also checks the generated
claims and replays them. The selected functions are a historical importer
coverage set. Their membership alone says nothing about provability.

The pinned tree lacks shl_and_positive_control. CONTROL_MIR is the
[historical LLVM input](https://github.com/llvm/llvm-project/blob/1d35b66c0787bd424819a5f2bbb00eb9ab7d149a/llvm/test/CodeGen/AMDGPU/GlobalISel/combine-shift-of-shifted-logic-shlsat.mir).
Its digest must match tests/gmir/fixtures/pr-241191/fix.json. Only the
missing control uses that input. The compiler stays pinned. Omit the option
to test the pin alone and report any missing historical names as errors.
