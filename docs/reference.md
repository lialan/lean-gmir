# lean-gmir reference

Start with the [quick start](../README.md#quick-start). Run all commands from
the repository root.

- [Rewrite syntax](#standalone-mir-syntax), [scalar operations](#scalar-operations-and-limits),
  [fixed vectors](#fixed-integer-vectors) and [scalable vectors](#scalable-integer-and-pointer-vectors)
- [Legalizer rewrites](#check-a-legalizer-rewrite), [MIR dump analysis](#mir-dump-analysis),
  [MIR snapshots](#compare-two-llvm-mir-snapshots)
  and [live LLVM PRs](#live-llvm-prs) with a [PR reply template](#pr-reply-template)
- [Instruction families](families.md): one page for each family is in [families/](families)
- [Results and replay](#results-and-replay), [TableGen rewrites](#check-globalisel-tablegen-rewrites)
- [Lean library](#run-the-library), [checked results](#checked-results),
  [consumer checks](#reproduce-the-consumer-checks) and [compiler experiments](#reproduce-the-compiler-experiments)

## Scope

Lean 4 proofs and executable checks for native GlobalISel generic machine IR
(GMIR). The library imports as `GMIR`. The executable is `gmir`. Neither needs
an MLIR translation or an LLVM installation.

**Research only.** The checked catalog uses `pure-stable-scalar-v1`. A proof
relates all ordered outputs under one input environment. Defined source values
must be preserved. A poison source permits refinement. The standalone MIR reader
expands supported instruction flags into explicit poison checks. The
consumer catalog retains its separate restrictions on flags. The production allowlist in
[policy.json](../integration/policy.json) is empty.

### Checked results

The original [research index](../results/b155276/results.json) records the run with
[these checker sources](https://github.com/lialan/lean-gmir/tree/b155276).
The [operation ledger](../results/b155276/ledger.json) links 283 declarations
to their source locations and the historical catalog and fold records. The
[solver inventory](../results/b155276/clients.json) lists the exercised scope
and unresolved work for each of 18 roles.

| Population | Evidence | Outcome |
| --- | --- | --- |
| 128 ordinary rules | [Catalog](../results/b155276/inventory.json) | 557 selected clause, 38 unselected clause and 555 DNF mappings checked |
| 21 joint rules | [Catalog](../results/b155276/inventory.json) | 42 mappings checked |
| 177 candidate rules | [Candidate proofs](../results/b155276/candidate-proofs.json) | 49 registry matches and 269 reconstructed proofs |
| 1,187 historical entries | [Archive replay](../results/b155276/archive-proofs.json) | 2,224 mappings proved and 142 unresolved |

The populations overlap. The index lists all open historical mappings under
`historical.replay.unresolved`. Its `artifacts` field gives the SHA-256
of each run file. The saved JSON reports include build identities and
proof inputs. To recheck correspondence to the consumer, regenerate
the local files with the [consumer checks](#reproduce-the-consumer-checks).
Only the standalone examples below use the portable CLI certificate format.

The [ecfe343 checker](https://github.com/lialan/lean-gmir/tree/ecfe343)
rechecked the [318 candidate mappings](../results/ecfe343/candidate-proofs.json)
and the [2,366 historical mappings](../results/ecfe343/archive-proofs.json).
It preserved all 2,224 earlier successes and proved 50 more. The remaining
92 mappings are unresolved. This update covers those two populations only.
The compiler measurements and full research index above remain at b155276.

## Directed MIR comparisons

```sh
gmir diff before.mir after.mir --semantic-profile auto --forward --output result
gmir diff generic.mir selected.mir --semantic-profile gmir-to-machine --forward --output lower
gmir diff selected.mir renamed.mir --semantic-profile machine --output rename
gmir replay --strict --evidence lower
```

`auto` resolves the two stage descriptions. Use `gmir-v1` to require GMIR
on both sides. Selected comparisons are forward only. The selected importer
supports the [gfx1250 Wave32 register add](phase210/machine.md) with a COPY
boundary. Post-RA input, assembly, unsupported effects and incomplete mappings
have no selected proof. A supported pair without a certificate stays `UNKNOWN`.
A refutation requires a legal entry and a checked violation. Strict replay
recovers the [comparison contract](phase210/profiles.md) from both captures.
The report gives the profile, entry assumptions, observations, direction,
claim scope and certificate binding. A v1 comparison needs fresh verification.

## Verify a rewrite

Build once from this checkout. The standalone commands require the pinned Lean
toolchain (including Lake and leanchecker) and Python 3.13's standard library.
They run offline without the consumer, LLVM, a solver or an AI service.
Keep the executable in its Lake build tree. After changing source, rebuild it.

If the shell cannot find Lean or uses an older system Python, the
following sets the search path for this shell with an existing default
elan installation and a uv-managed Python 3.13. Skip this block if
`lean`, `lake` and `python3` already resolve to the required tools.

```sh
py=$(uv python find --offline --managed-python 3.13)
export PATH="$HOME/.elan/bin:$(dirname "$py"):$PATH"
```

Build and run the examples from the repository root.

```sh
lake build
export PATH="$PWD/.lake/build/bin:$PATH"
gmir verify examples/xor.mir
gmir check examples/xor.mir
gmir eval examples/xor.mir --inputs examples/inputs.json
gmir prove examples/carry.mir
gmir prove examples/fold.mir
gmir prove examples/products.mir
gmir prove examples/commute.mir
gmir prove examples/reassociate.mir
gmir prove examples/sign.mir
gmir prove examples/convert.mir
gmir prove examples/nan.mir
gmir prove examples/divrem.mir
gmir prove examples/amdgcn.mir
gmir prove examples/mulhi.mir
work=$(mktemp -d)
gmir prove examples/xor.mir --certificate "$work/proof.gmir"
gmir replay "$work/proof.gmir" --rewrite examples/xor.mir
gmir prove examples/weak.mir --certificate "$work/counterexample.gmir"
gmir replay "$work/counterexample.gmir"
gmir export-lean examples/xor.mir > "$work/Export.lean"
lake env lean "$work/Export.lean"
gmir prove examples/unknown.mir
```

The first evaluation reports a true guard and the pair `["11","11"]`.
For the weaker guard, setting both inputs to one with all bits known gives
`["00","01"]`. A single admissible counterexample refutes validity.
The final example distributes multiplication over addition at width 13.
Both `gmir prove` and `gmir verify` now prove this example using the
shared Lean tactic.

### Standalone MIR syntax

Write the source and target as two GMIR fragments separated by
`=>`. Each `ret` lists the observable values in order. For example,
[divrem.mir](../examples/divrem.mir) checks that one instruction can produce
both the quotient and the remainder.

```text
inputs %x:_(i8)

%q:_(i8) = G_SDIV %x, i8 -3
%r:_(i8) = G_SREM %x, i8 -3
ret %q, %r

=>

%q:_(i8), %r:_(i8) = G_SDIVREM %x, i8 -3
ret %q, %r
```

To use instructions from a dump, copy the assignments and add a `ret` on
each side. The checker accepts one rewrite per UTF-8 file. It does not
read full LLVM MIR
YAML, physical registers, implicit operands, undef, memory
or control flow.

- Omit `inputs` to infer live-ins in first-use order on the source side.
  Type the first use of each external register, as in
  `%r:_(i8) = G_XOR %9(i8), %2(i8)`. A target or `pre` cannot add inputs.
  Alternatively, declare all shared inputs once in binding order.
  Each side has its own definitions, which must precede their uses.
  Each instruction must contribute to a returned value.
- Widths range from 1 to 256. The scalar checker reads `i32`, `s32` and
  `f32` as 32 bits. Before lowering, the text reader checks register
  kinds for repeated operand types. For example, `G_ADD` with an `i32`
  result accepts `s32` but rejects `f32` operands. `G_BITCAST` must
  change the type. `COPY` and corresponding register live-outs must
  preserve compatible types. Scalar IEEE types are `f16`, `f32`, `f64`
  and `f128`. Individual opcodes may support fewer formats.
  Optional use annotations such as `%0(i32)` must match the original type.
- Write a literal inline as `i8 -3`, `i8 253` or `i8 0xfd`. All three
  encode the same bits. You can also copy `%k:_(i8) = G_CONSTANT i8 -3`
  and use `%k` on that side. Floating-point literals use raw bits.
- Give each result its own register, as in [carry.mir](../examples/carry.mir).
  Lean checks all corresponding `ret` positions together under one input
  environment. Swapping only the target returns in the example above
  yields a counterexample.
- Put optional `pre` lines before the source and after any `inputs`.
  Each line adds a requirement. The limit is 256 scalar predicates after
  expanding inline fields and vector lanes. Blank lines and text following `;` are ignored.

| Predicate after `pre` | Requirement |
| --- | --- |
| Omit all predicates and inline annotations | Unconditional |
| `%x defined` or `defined(%x)` | x is defined |
| `%x(i8) KnownBits:01??10??` | Bits 7 and 2 are zero, bits 6 and 3 are one |
| `%x(i32) SignBits:25` or `signbits(%x, 25)` | At least 25 high bits equal the sign bit |
| `%x IsKnownNeverZero:1` or `nonzero(%x)` | Any defined value is nonzero |
| `%x SignBitKnown:0` | The sign bit is clear |
| `%x(f32) FPClasses:(nan pinf pzero psub pnorm)` | NaN or a nonnegative IEEE value |
| `srange(%x, -8, 7)`, `urange(%x, 4, 20)` | Inclusive signed or unsigned bounds, respectively |
| `ranges(%x, 252, 9, 32, 40)` | Union of modular half-open intervals [252, 9) and [32, 40). Equal endpoints cover the full domain |
| `isPowerOf2(%x)` or `powerof2(%x)` | Exactly one set bit |
| `align(%x, 8)` | Low three bits are zero. The alignment must be a power of two |
| `%x zero`, `%x ones`, `zero(%x)`, `ones(%x)` | Known-zero or known-one mask covers every bit |
| `required(%x, 0xfe)` | Known-zero mask contains the requested bits |
| `masks(%x, %y, true)` | x's known-zero and y's known-one masks jointly cover all bits. Use false for y's known-zero mask |
| `ult(%x, %y)` | Unsigned maximum of x is below the minimum of y according to their masks |
| `udivfits(%x, %y, 32)` | Both inputs are defined, fit unsigned i32 and y is nonzero |
| `sdivfits(%x, %y, 32)` | Both inputs are defined and fit signed i32. Division must be safe at both widths |
| `defined(%x) && zero(%y)` | Both predicates hold |

The CLI still accepts [the original five-field JSON format](https://github.com/lialan/lean-gmir/blob/eb78fb5/README.md#standalone-mir-syntax)
for generated rewrites. Both formats use the same DAG checks and proof
search. Certificates bind the exact input text, including comments.

### Guarded division and remainder

The final argument of `udivfits` or `sdivfits` is a positive width no
larger than the common input width. Both guards exclude zero divisors.
The signed guard also excludes signed minimum divided by −1 at either
width. A guard applies to the named inputs in order, their truncations
or their low unmerged parts. A false guard makes no claim about the result.

The [signed example](../examples/narrow-sdivrem.mir) models the 64-to-32-bit
rewrite in [LLVM PR 237617](https://github.com/llvm/llvm-project/pull/237617).
The [unsigned example](../examples/narrow-udivrem.mir) uses the split and
merge from [LLVM PR 246209](https://github.com/llvm/llvm-project/pull/246209)
and models its software division helper as a 32-bit `G_UDIVREM`.
[Division.lean](../GMIR/Division.lean) proves the guards follow from sound
sign-bit counts (at least 34 and 33 respectively) or known-zero high
halves, given defined inputs and a nonzero divisor. The proofs assume
the LLVM analysis facts and the helper's arithmetic contract.

```sh
for name in narrow-sdivrem narrow-udivrem ptrmask-index ptrmask-p8 bfe-width ubfx-mask
do
  gmir prove "examples/$name.mir" --certificate "$work/$name.gmir"
  gmir replay "$work/$name.gmir" --rewrite "examples/$name.mir"
done
```

### Inline KnownBits

[knownbits.mir](../examples/knownbits.mir) needs no header. The source
uses one external register, `%0`. The mask selects exactly the bits whose
values are fixed, so the result refines to `0x48`.

```text
%1:_(i8) = G_AND %0(i8) KnownBits:01??10??, i8 0xcc
ret %1
=>
ret i8 0x48
```

The [LLVM analysis printer](https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/lib/CodeGen/GlobalISel/GISelValueTracking.cpp#L3235-L3240)
prints `KnownBits:` separately from the instruction. Placing the field
directly after a source live-in is a CLI extension. You can instead put
`pre %0(i8) KnownBits:01??10??` above the source and remove the inline
field. The first source use still supplies the input type.

Read the pattern most significant bit first. Each `?` leaves a bit
unconstrained. Use exactly one character per bit of the scalar or vector
element. A vector pattern applies to every lane. Conflicts (`!`), different
patterns on repeated uses, facts on local results and target annotations
are rejected. Known bits alone allow poison. Add `pre %0 defined` to
exclude it.

```sh
gmir eval examples/knownbits.mir --inputs examples/knownbits-inputs.json
gmir prove examples/knownbits.mir --certificate "$work/knownbits.gmir"
gmir replay "$work/knownbits.gmir" --rewrite examples/knownbits.mir
sed 's/01??10??/0???10??/' examples/knownbits.mir > "$work/weaker.mir"
gmir prove "$work/weaker.mir"
```

The input `{"%0":["5b","01??10??"]}` satisfies the guard. Both sides
return `48`. Relaxing bit 6 allows `08` as an input, yielding `08` on
the source and `48` on the target. Lean checks that counterexample.

### MIR dump analysis

`gmir analyze` reads LLVM YAML MIR, human machine-function dumps, or the
integer and floating-point GISelValueTracking printer reports. Analysis
alone needs no LLVM installation. Use `--llc` to run the printers on one
YAML file. Use `--integer-only` with `--llc` for builds or types that the
FP printer cannot handle. For example, some LLVM builds fail in that
printer when a scalable vector size is converted to a fixed width.
The CLI reports the failure and never silently drops FP facts.

```sh
work=$(mktemp -d)
gmir analyze examples/value-tracking.mir
gmir analyze examples/value-tracking.mir --llc llc --mtriple aarch64 \
  --function test --rewrite examples/ctlz-nonzero.mir > "$work/guarded.mir"
gmir verify "$work/guarded.mir" --output "$work/proof"
gmir verify examples/ctlz-nonzero.mir --output "$work/control"
```

In [the input](../examples/value-tracking.mir), shifting 1 by a masked
count produces a nonzero i32. The integer printer leaves every individual
bit unknown. The generated precondition combines both printers' fields.

```text
pre %5 KnownBits:???????????????????????????????? SignBits:1 IsKnownNeverZero:1 FPClasses:(all) SignBitKnown:?
```

The first check proves refinement. In the control, `%5 = 0` gives 32 for
`G_CTLZ` and poison for `G_CTLZ_ZERO_POISON`. Each certificate binds the
exact rewrite including its preconditions. The report records the input
order and guard under `assumptions`. Lean assumes the supplied facts.
It does not validate LLVM's analysis, identify the rewrite in the dump,
or establish that the assumptions are satisfiable. The general proof
attempt for new predicates splits poison cases for up to four scalar
inputs after lane expansion. If no proof or counterexample is found,
the result remains `UNKNOWN`.

The five fields also work on a `pre` line or after a source live-in.
`IsKnownNeverZero:0`, `SignBitKnown:?` and `FPClasses:(all)` add no
constraint. FP classes use binary16, binary32 or binary64 encodings.
Use `snan qnan ninf nnorm nsub nzero pzero psub pnorm pinf` or the
groups `nan inf norm sub zero`. The empty class set `(none)` permits
only poison. All new value predicates allow poison and apply to each
lane. Add `defined(%x)` when definedness is a separate requirement.

To save the reports, keep the canonical MIR from the same invocation.
LLVM may renumber registers while reading MIR.

```sh
llc -mtriple=aarch64 -passes='print<gisel-value-tracking>,print<gisel-value-tracking-fpclass>' \
  examples/value-tracking.mir -o "$work/canonical.mir" 2> "$work/facts.txt"
gmir analyze "$work/canonical.mir" "$work/facts.txt" --function test
```

Saved reports match by function and register spelling. Their numbering
and provenance are the caller's responsibility. With `--llc`, the tool
checks definition order, opcodes and types against the canonical MIR,
recording renamed IDs in `printedRegister`. `--rewrite` selects one
function and matches its definitions to the supplied rewrite inputs.
Assertions on those definitions and resolved, same-type `G_LOAD` range
metadata can also supply input facts. Memory access alignment alone
says nothing about the loaded value's low bits.

For a log with repeated dumps, use `gmir analyze trace.log` for the
ordered `snapshots` per function or `gmir analyze trace.log --pass
ir-translator --function f` for a single pass. Ambiguous snapshots
cannot supply rewrite facts. With new pass manager logs, select the
printed pass name, such as `--pass GISelValueTrackingPrinterPass`.
The analyzer associates each interleaved report with its own pass
and function. For an unnamed function the adjacent report supplies
its module slot. A quoted numeric symbol such as `@"2"` is distinct
from slot `@2`.

The JSON includes function properties,
block labels and printed edges, instruction flags, register definitions
and uses, operand modifiers, memory accesses and metadata. Body indices
start at zero and include block headers. The index retains instruction
text and unrecognized YAML property values. It does not infer all
fallthroughs, resolve aliases or prove target instructions, control flow,
memory ordering, debug information or unmodeled flags.

To find the instruction that defines `%5`, follow the register's first
definition into the function body. The example returns `G_SHL` with
operands `%2` and `%4`.

```sh
gmir analyze examples/value-tracking.mir |
  jq '.functions.test | .body[.registers["%5"].definitions[0]] | {opcode, uses}'
```

| Question | JSON fields within one function |
| --- | --- |
| Where is a virtual register declared? | Use `registers[reg].declaration` as a zero-based row in `properties.registers`. A declaration does not count as a definition. |
| Which physical inputs have virtual copies or debug entry values? | Check `liveInCopies` and follow `registers[reg].entryValues` into `properties.entry_values`. |
| Which instructions read a register? | Follow `registers[reg].uses` into `body`. Repeated indices indicate multiple uses in one instruction. |
| Which edges and values reach a block? | Inspect `blocks[].predecessors`, `successors`, `weights` and the PHI instruction's `incoming` pairs. For omitted edges, `successorSource` distinguishes `llc` from locally `inferred` or `partial` lists. A partial list may omit a fallthrough. |
| What does an instruction access? | Inspect its `memory` entries for address, offset, type, ordering and metadata. See below for size and alignment. |
| Where is a referenced object defined? | Look up operand IDs in `frameObjects`, `jumpTables` and `constantPool`. Stack object `debug` fields can reference `metadataNodes`. |
| Where did an instruction originate? | YAML provides `debug-location` and its resolved `debugLocation` fields when available. Human dumps can include source coordinates and an inline chain in `sourceLocations`. |
| What does a metadata ID reference? | Follow `metadataNodes[id].references` within the same function. Machine-local nodes take precedence over module nodes. References can form cycles. |
| Which extra annotations were printed? | Check `operands`, `registerMasks`, `targetFlags`, `debug-location`, `callSite` and the original `text`. |

A memory operand's `sizeBytes` is the access size in bytes. Scalable
vectors use `minSizeBytes`. The `effectiveAlign` field accounts for the
default base alignment and the byte offset. Explicit `align` and
`basealign` fields retain their printed values. For example, a
four-byte access at offset 2 from a base aligned to 16 has effective
alignment 2. Pointer sizes require a data layout in the input or the
canonical MIR from `--llc`. Missing sizes remain unknown.

The analyzer also records printed types outside the scalar proof profile.
For example, it can index an `i1024` register and its 1,024 known bits.
The standalone rewrite parser still enforces its own type limits.

In a standalone rewrite, `G_ASSERT_ZEXT %x, 8`, `G_ASSERT_SEXT %x, 8`
and `G_ASSERT_ALIGN %p, 8` check zero extension, sign extension and
alignment respectively. A failing check poisons the local result in
the model. It cannot exclude the offending input from the rewrite.

### Poison flags

Use MIR printer order, with the flags before the opcode. For example,
`%r:_(i8) = nuw nsw G_MUL %x(i8), i8 2` requires the product to fit in
both unsigned and signed i8. At 64 only the signed condition fails.
A failed check yields poison in that lane. Proof search can drop checks
on the source, including under strict binary operations or a shared check.
For example, `nuw nsw G_MUL` refines to `nsw G_MUL`. Reversing the
rewrite may give a counterexample. Duplicate or misplaced flags are invalid.

| Flag | Operations | Condition |
| --- | --- | --- |
| `nuw`, `nsw` | `G_ADD G_SUB G_MUL G_SHL G_TRUNC` | Preserve unsigned or signed value, respectively |
| `exact` | `G_UDIV G_SDIV G_ASHR G_LSHR` | Zero remainder or no shifted-out ones |
| `disjoint` | `G_OR` | No common set bits |
| `nneg` | `G_ZEXT G_UITOFP` | Sign bit clear |
| `samesign` | `G_ICMP` | Matching sign bits |
| `nnan`, `ninf` | `G_FNEG G_FABS G_FPEXT G_FPTRUNC` | Exclude NaNs or infinities, respectively, on the operand and result |

The same operand restrictions apply as for unflagged instructions.
The trusted reader lowers flags into ordinary scalar operations and
`require` nodes. Lean checks each condition and result in the expanded DAG.
[Arithmetic flags](phase26/flags.md) defines the integer flags in the theorem
about a whole function. [Shifts](phase26/shifts.md) defines the shifts, their
amounts and their flags. [Control flow](phase26/control.md) defines select, branches,
PHIs and returns with poison. [Fixed-length vectors](phase27/vectors.md) defines the
lanes, the vector structure operations, dynamic indices and shuffles.
[Vector operations](phase27/vector-operations.md) defines lane-wise operations,
reductions and bit conversions. [Vectors across blocks](phase27/vector-flow.md) defines
facts and choices of lanes, and has the index of the vector acceptance cases.

A statement that uses a division which can trap needs the first line
`undefined division`. Such a division has a divisor that can be zero, or a signed
overflow. Without the line, and without a guard such as `sdivfits`, the result is
`UNSUPPORTED` with the reason `unsupported divisor`. With the line, the outputs
count only where no source division traps, and the target must not trap there:

```text
undefined division
inputs %x:_(i32), %y:_(i32)

%r:_(i32) = G_UREM %x, %y
ret %r

=>

%q:_(i32) = G_UDIV %x, %y
%m:_(i32) = G_MUL %q, %y
%r:_(i32) = G_SUB %x, %m
ret %r
```

The line is for scalar integers and not for `G_FREEZE` or vectors, and not for a
pointer as an input or an output. A vector in any operation of the statement is
refused, also if each output is a scalar. A pointer between `G_INTTOPTR` and
`G_PTRTOINT` is an integer of the same width in this model. The checker rejects the
line if no division can trap. With `--equiv`, the other direction has the conditions
of its own source.
[Division and remainder](phase26/divisions.md) has the exceptional operands and
the rules for a whole function. [Instructions with two
results](phase26/multi-result.md) defines overflow, carry and combined division
there.
A statement can have premises. The line `given N` (after `undefined division` and `partial
results`, if those lines are there) says that the first `N` values of the source `ret` are conditions of the
context. Each one is an `i1` value. The target has `i1 true` in their place, and the other
outputs count only where each premise is a defined 1. The result of such a statement is
conditional, and the report says so in `premises`. [Contextual facts](phase27/facts.md)
defines the premises and how the theorem about a whole function discharges them. With
`--equiv`, both directions have the same premises, and each direction has the division
conditions of its own two sides. [Facts across control
flow](phase27/joins.md) covers joins, loops, `G_ASSERT_*` and choices in a function, and
[batch A](phase27/batch-a.md) has the results of the acceptance cases. [Vectors across
blocks](phase27/vector-flow.md) covers fixed-length vectors, and [batch C](phase27/batch-c.md)
has their results.
[Forms of Phase 2.7](phase27/g0-f0.md) lists the legal forms of the generic opcodes in
the LLVM pin, with their class and their support.

### Integral pointer addresses

The standalone text reader accepts scalar `p0`, `<N x p0>` and
`<vscale x N x p0>` with 64-bit addresses and 64-bit indices. Use this profile
only for integral address space zero with those widths. It compares
addresses and poison. It does not establish pointer provenance, aliasing,
memory safety or equivalence of accesses. The following operations use the
flat `p0` layout. When comparing MIR dumps, `gmir diff` and `gmir review`
require a DataLayout matching this model for projected pointer operations
and split accesses using `G_PTR_ADD`. A missing layout or a 32-bit pointer
or index gives `UNSUPPORTED`. LLVM defaults to 64 bits for `p0` when a
DataLayout omits its pointer entry.

- `G_PTR_ADD` adds an i64 byte displacement per lane. `nuw` checks unsigned
  addition. `nusw` checks that adding a signed displacement to the unsigned
  base address stays in the unsigned address range.
- `inbounds` implies `nusw`. For a nonzero displacement, both addresses
  must lie in the original object's inclusive interval, ending at its
  one-past address. A zero displacement needs no valid object. Supply
  additional inputs `%p.lo` and `%p.hi` for each such pointer live-in
  `%p`, with the same lane shape. A zero lower bound denotes no object.
  The reader tracks bounds through splats, copies and chained additions.
  It rejects an inbounds check if the originating input is unknown.
- `G_PTRMASK` computes a bitwise AND. `G_PTRTOINT` and `G_INTTOPTR`
  truncate or zero-extend the address when widths differ.

[ptr.mir](../examples/ptr.mir) drops the flags and replaces splats with
explicit builds. In [the sample](../examples/ptr-inputs.json), the first
lane reaches the one-past address and the second exceeds it. The second
source lane is poison, so a defined target is a valid refinement.

```sh
gmir eval examples/ptr.mir --inputs examples/ptr-inputs.json
gmir prove examples/ptr.mir --certificate "$work/ptr.gmir"
gmir replay "$work/ptr.gmir" --rewrite examples/ptr.mir
```

This text reader is separate from the theorem about a whole function.
[Pointers](phase28/pointers.md) defines the AMDGPU address spaces, objects, casts
and alignment in that theorem. [Memory](phase28/memory.md) defines loads, stores and
the memory that a function claim observes. [Loads](phase28/loads.md) defines memory
operands, extensions and the known bits of loaded values. [Stores](phase28/stores.md) defines
partial stores, alias facts and facts of several blocks. [Forms](phase28/forms.md) defines
indexed and vector loads, and what is known after a branch or in a loop.
[Resize](phase28/resize.md) defines vector stores, forwarding, dead stores and joined
accesses. [Bulk](phase28/bulk.md) defines copies, moves and fills of a fixed length.
[Composition](phase28/composition.md) defines the identity of the memory model in each document.
[Summary](phase28/summary.md) defines the summary of the memory effects of a region.

### AMDGPU buffer descriptors

With `target amdgcn-amd-amdhsa gfx1100 ieee-preserve`, scalar `p8` uses
`p8:128:128:128:48`. [G_PTRMASK](../examples/ptrmask-index.mir) masks only
the low 48 bits and preserves the upper 80. The reader also accepts
`COPY` and splits or merges of two 64-bit halves. It rejects other
operations on this pointer type and mixtures with `p0`.

The [legalizer rewrite](https://github.com/llvm/llvm-project/pull/246989)
can start with a 48-bit mask or [truncate an i64](../examples/ptrmask-p8.mir).
The reader replaces a 48-to-64-bit `G_ANYEXT` with zero extension only
when every use ORs in `0xffff000000000000` and the extended value is
never returned directly. [PtrMask.lean](../GMIR/PtrMask.lean) proves that
every fill gives the same padded mask. These proofs compare descriptor
bits and poison and assume the stated layout.

### Fixed integer vectors

[vector.mir](../examples/vector.mir) commutes an addition of two four-lane
vectors. Try these commands after building.

```sh
gmir check examples/vector.mir
gmir eval examples/vector.mir --inputs examples/vector-inputs.json
gmir prove examples/vector.mir --certificate "$work/vector.gmir"
gmir replay "$work/vector.gmir" --rewrite examples/vector.mir
gmir export-lean examples/shuffle.mir > "$work/Shuffle.lean"
lake env lean "$work/Shuffle.lean"
```

```text
inputs %x:_(<4 x i32>), %y:_(<4 x i32>)
%r:_(<4 x i32>) = G_ADD %x, %y
ret %r
=>
%r:_(<4 x i32>) = G_ADD %y, %x
ret %r
```

Write one JSON array per vector input, in increasing lane order. Each
entry takes the same input forms as a scalar. The example gives
3, poison, 0 and 9 on both sides. The second lane alone is poison.
`check` and `eval` include a `layout` with `[name, lanes, bits]` per input
and `[lanes, bits]` per return. Scalars have one lane. Output pairs and
counterexample positions are flattened in return order, then lane order.
Witnesses use the same arrays as `eval`. A vector guard must hold in
every lane. Binary guard arguments must have the same shape. For example,
changing every `i8` in [xor.mir](../examples/xor.mir) to `<4 x i8>` gives
four applications of the XOR theorem, each with its own zero-mask premise.

The standalone text reader expands vectors to scalar SSA. Lean checks
one proposition over the entire ordered tuple. Replay redoes the expansion
and compares the layout and DAG to the certificate. The parser and lane
mapping remain part of the trusted frontend. The proof covers the expanded
terms. It makes no claim about GPU threads or a compiler's application
of the rewrite.

- Use `<N x iW>` or `<N x sW>` for 2–64 lanes. The scalar limits below
  apply after expansion, including 16 input lanes across all variables,
  256 guard atoms and 64 output lanes. Discarded operations are also checked
  before projecting the result. Floating vectors are unsupported.
- Integer arithmetic, casts, comparisons and multi-result operations
  work lane by lane. `G_SELECT` accepts a single i1 or one i1 per lane.
  Scalar bit packing, bit slicing and target intrinsics have no vector form.
- `G_SPLAT_VECTOR` broadcasts one scalar to every lane, truncating a wider
  integer to the element width. Use `G_BUILD_VECTOR` with scalar operands,
  `G_BUILD_VECTOR_TRUNC` to
  narrow them or `G_CONCAT_VECTORS` with equal input shapes.
  [shuffle.mir](../examples/shuffle.mir) checks `shufflemask(3, 0, 5, 3)`
  over two four-lane vectors. Index 5 selects lane 1 of the second input.
  Repeated indices are allowed.
- `G_EXTRACT_VECTOR_ELT` and `G_INSERT_VECTOR_ELT` take a scalar index
  as their last operand. For AArch64 dumps the index must be 64 bits,
  even under ILP32. AMDGPU dumps and AMDGPU target profiles require
  32 bits. Target-independent rewrites have no target width constraint.
  A constant index must be in range. For a register index, the checker
  adds an unsigned bounds check unless it can prove the index is in range.
  For instance, `%k:_(i32) = G_AND %i, i32 3` bounds the index of a
  four-lane vector. A poison or out-of-range register index poisons the
  entire result, including every lane of an insertion. For insertion
  the register index type must be wide enough to address every lane.
- `G_VECREDUCE_ADD`, `MUL`, `AND`, `OR`, `XOR`, `SMIN`, `SMAX`, `UMIN`
  and `UMAX` use the `G_VECREDUCE_` prefix and return one element-width
  scalar.

### Scalable integer and pointer vectors

Use `<vscale x N x iW>`, `<vscale x N x sW>` or `<vscale x N x p0>` with
one common factor N from 1 through 64. The runtime length is N times a
positive integer. All live-outs must have that length. Scalar operands
can feed `G_SPLAT_VECTOR` or select a whole vector with `G_SELECT`.

[scalable.mir](../examples/scalable.mir) broadcasts a scalar stride and
adds byte offsets to a vector of addresses. The source multiplication
has two overflow flags. Dropping them preserves every defined result.

```sh
gmir eval examples/scalable.mir --inputs examples/scalable-inputs.json
gmir prove examples/scalable.mir --certificate "$work/scalable.gmir"
gmir replay "$work/scalable.gmir" --rewrite examples/scalable.mir
gmir export-lean examples/scalable.mir > "$work/Scalable.lean"
lake env lean "$work/Scalable.lean"
```

- `eval` infers `vscale` from equal-length vector inputs. The example
  supplies four elements for N = 2, so `vscale` is 2. With only scalar
  inputs it defaults to 1. Evaluation accepts up to 256 lanes. Guards
  including KnownBits must hold in every lane.
- `prove` checks one symbolic lane. Lean's
  [scalableValid_iff](../GMIR/Lanes.lean) lifts that proof to **every positive
  scale**. The exported proposition is `rewrite.ScalableValid N`.
  A refutation repeats a checked lane at `vscale = 1`. Replay verifies
  that the witness and all reported outputs match this repetition.
- This lane proof requires pointwise operations. The separate insert
  models below handle specific cross-lane rewrites. Other cross-lane
  operations and mixed fixed and scalable vectors remain unsupported.

### Check a legalizer rewrite

Run these examples from the repository root after building `gmir`.

```sh
work=$(mktemp -d)
for name in narrow-shl widen-rotr freeze-lanes slide-insert stack-capture
do
  gmir prove "examples/$name.mir" --certificate "$work/$name.gmir"
  gmir replay "$work/$name.gmir" --rewrite "examples/$name.mir"
done
```

For scalar rewrites the CLI can try bit-level reasoning and transfer
lemmas. See [narrowing a shift](../examples/narrow-shl.mir), [testing a bit
inside a field](../examples/ubfx-test.mir), [known bits of ORC.B](../examples/orc-b.mir)
and [converting through i16](../examples/f16-to-i8.mir). An inconclusive
proof attempt leaves the result `UNKNOWN` and produces no certificate.

[Freeze](../examples/freeze-lanes.mir) checks all output lanes together.
[Shuffles and constant indices](../examples/freeze-shuffle.mir) route frozen
lanes without creating choices. Freezing an already frozen lane preserves
its choice. Splitting a shared choice or selecting the wrong live-in can
produce a replayable counterexample. A frozen implicit definition can
follow a more defined target lane. An implicit definition that several
independent freezes read is `UNSUPPORTED`
([reason](phase26/choices.md#local-statements)). Guarded and scalable regions
remain unsupported.

When the proof contains `model`, the [Python matcher](../integration/models.py)
selects a quantified Lean theorem from the typed instruction pattern.
Replay repeats that match and checks the theorem. The translation from
MIR to the theorem and the target assumptions below remain trusted.
Use `gmir export-lean` to inspect the selected theorem. Concrete `eval`
is unavailable for these models and frozen choices.

| Example | Scope of the proof |
| --- | --- |
| [Widen rotate](../examples/widen-rotr.mir) | i8 or i16 repeated to i32, with arbitrary high bits of the shift amount and a matching source choice |
| [Mask insert](../examples/mask-insert.mir) and [RV32 insert](../examples/slide-insert.mir) | Defined index, low-bit extraction or two low-word-first slides. RV32 requires fewer than 2³² lanes, an all-ones mask and an undisturbed tail |
| [Fixed-point division](../examples/sdivfix.mir) | Scalar width `w` widened to at most 256 bits. Unsigned scale ≤ `w`, signed scale < `w`. The intermediate needs `w + scale` bits plus one signed correction bit. [Example at scale 15](../examples/sdivfix16.mir) with saturation. Without saturation, each quotient must [fit](phase27/fields-and-fixed-point.md#standalone-rewrites-of-a-division) |
| Fixed-vector division | Each output lane must match the same scalar division theorem on the corresponding pair of input lanes. Cross-lane permutations are rejected |
| Promoted fixed-point division | Only with saturation. For 2–4 bit inputs truncated from a wider register, kernel reduction checks all input pairs at the selected scale. Only the low result bits are constrained by a terminal `G_ANYEXT` |
| Same-width fixed-point division | Zero scale for unsigned division, and for non-saturating signed division with a [bounded dividend](../examples/sdivfix-zero.mir). Non-saturating signed division also supports [sign extension with room to shift](../examples/sdivfix-sext.mir) and [exact constant reduction](../examples/sdivfix-constant.mir). Both require a floor correction |
| [Integer to bf16](../examples/itobf16.mir) and [bf16 arithmetic](../examples/bf16-add.mir) | i32 and [signed](../examples/si64-bf16.mir) or [unsigned](../examples/ui64-bf16.mir) i64 round-to-odd paths, or rounding an f32 result. `quietpayload` assumes a preferred quiet NaN or a quieted payload from an extended operand. For [AArch64](../examples/bf16-aarch64.mir), the value proof derives the condition for scalar FADD, FSUB, FMUL and FDIV in the concrete binary fold. It excludes exception flags and other target NaN choices |
| [bf16 bitcast](../examples/bitcast-bf16.mir), [three](../examples/pack-bf16.mir) and [five](../examples/pack-f16.mir) halfwords | Little-endian raw payloads. The i48 and i80 legalizations prove the source ANYEXT with zero high bits and arbitrary discarded padding. No floating-point arithmetic |
| [NEON interleaved store](../examples/st2.mir) | One aligned ordinary i32-vector store to ST2, ST3 or ST4. Checks the complete shuffle mask, operand order and little-endian memory update with a valid non-wrapping address range |
| [Median](../examples/med3-nnan.mir) | Ordered binary32 bounds 2 and 4 and inner `nnan` |
| [Packed FP8 or BF8](../examples/packed-fp8.mir) | An arbitrary shared pair of converted bytes and a preserved half-word. Conversion accuracy is outside this model |
| [Wave exit](../examples/wave-exit.mir) | A single wave32 or wave64 if.break mask recurrence over any finite sequence of predicates. Block numbers, PHI incoming order, successor order and copies of the loop mask may vary |
| [Wave exit with a counter](../examples/wave-counter.mir) | The mask records which active lanes left. An independent wrapping i32 counter is captured per lane and can differ at the exit |
| [First and arbitrary active lanes](../examples/readanylane.mir) | `llvm.amdgcn.readfirstlane` requires `G_INTRINSIC_CONVERGENT`. The first lane is computed from EXEC. The replacement may pick any active lane. Requires nonempty EXEC and uniform active i32 values at a single program point |
| [Volatile widening](../examples/volatile-no-widen.mir) | Proves that widening an over-aligned volatile vector load to the next power of two changes the observable event. No target split policy is required |
| [Volatile v3i16](../examples/volatile-v3i16.mir) | The explicit AArch64 policy assumes three ordered halfword events for a non-native six-byte load at alignment 8. The proof checks the event trace and the three little-endian return lanes for arbitrary read values. The general memory comparison still preserves event boundaries |
| [NEON mixed banks](../examples/sqadd-mixed.mir) and [GPR copies](../examples/uqadd-gpr.mir) | Compare two MIR bodies for scalar i32 or i64 SQADD, UQADD, SQSUB and UQSUB. The reader checks live-ins, register classes, copies and return registers. Lean checks the low-lane value with arbitrary upper bits. Excludes status flags and the selector implementation |
| [MIPS word selection](../examples/mips-load.mir) | MIPS32 and pre-r6 microMIPS signed 16/12-bit offsets, [folded loads](../examples/mips-fold.mir) and [stores](../examples/mips-store.mir). Checks both endpoints, LE/BE byte merges and ORi/ADDu fallback for unsigned 16-bit constants. Assumes ordinary, non-wrapping memory and the physical registers in the examples. Virtual registers may be renamed independently on each side. |
| [Temporal divergence](../examples/wave-temporal.mir) | Checks the loop and exit PHIs, COPYs, backedge and SI_LOOP mask for wave32/64. The free per-iteration break predicate permits two lanes to capture different counts. This shows possible divergence |
| [Constant bank](../examples/phi-users.mir) | For ordinary uniform scalar constants, checks the bank against a supplied complete list of non-debug uses. Only a nonempty list of divergent PHIs selects VGPR. Floating constants use raw bits. Excludes lane-mask overrides. Assumes PHI classifications and active-edge writes |
| [DS append and consume](../examples/ds-lds.mir) | Checks a single opaque memory transition, including returned word and state. LDS uses an aligned unsigned 16-bit immediate with optional M0 initialization. [GDS](../examples/ds-gds.mir) requires target support, a uniform aligned 16-bit address and size packed into M0 with zero instruction offset. [Constant GDS](../examples/ds-constant.mir) checks the packed immediate. Assumes valid accesses and dead M0/SCC. Excludes concurrent execution and diagnostics. |
| [X86 vector legality](../examples/x86-abs.mir) | Check G_ABS and [i16 multiply high](../examples/x86-mulh.mir) for named SIMD profiles, with lane preservation through padding and splitting. Require VL for narrow qword ABS. Excludes scalar fallbacks and instruction selection. |
| [Inline assembly operands](../examples/asm-half.mir) | For AMDGPU f16/bf16 with `=v,v`, preserve all side effects and all choices of the high 16 bits under the same opaque execution relation. Assumes the stated register contract. Excludes SPIR-V cleanup and constraint inference. |
| [Stack capture](../examples/stack-capture.mir) | An arbitrary SP update between save and restore. `stack wave32` and `stack wave64` assume the saved wave offset is a multiple of 32 and 64 respectively. `stack flat` requires no alignment |

These examples isolate local obligations. Applying the result to LLVM
also requires checking the matcher, its premises and the emitted code.

### Compare two LLVM MIR snapshots

```sh
gmir diff before.mir after.mir --output "$work/diff"
cat "$work/diff/report.json"
```

Use YAML MIR from `llc` before register bank selection. The command matches
functions by name, checks the target triple and layout, and reports missing
or failed functions separately. Add `--diff-only` to skip proofs. The output
directory must be new. Without `--forward`, the command checks both directions
as two separate requests. Inspect the `forward` and `reverse` rows of each
function. The function status is `PROVED` only when both are proved. The
[regions section](#regions-of-a-changed-function) explains the rows.

#### Slices of changed LLVM tests

The rest of this section describes the local statements that `gmir verify --pr`
extracts from changed tests. `gmir diff`, `pass`, `offline` and `review` do not
use them. They compare complete functions and report unmodeled memory as a gap.

The slicer traces returns and store values back to physical inputs and loads.
It compares ordinary full-width accesses in order, including exact memory
operands and structurally identical SSA addresses. Each generic load or
store must carry exactly one memory operand. Matched loads become
independent shared inputs. The result has a `SLICE_` prefix because an
abstract counterexample might be unreachable in actual memory. Changes
confined to memory operands have status `MEMORY_OPERAND_CHANGE`. Inspect
the old and new annotations, including alignment, before relying on them.
Extending scalar loads and truncating stores expose the memory width.
With explicit byte order, one ordinary scalar access can match disjoint
parts with the same base, contiguous bytes and per-byte alignment. This
comparison assumes ordinary accessible memory and ignores faults and
concurrent observations. Volatile loads must preserve the complete event
sequence including width, address and memory operands. Changed volatile
events, volatile stores and atomics are unsupported. The slicer cannot
match addresses that depend on `G_ANYEXT` across traces. Separate
extensions may choose different high bits even for identical inputs.

The dump importer expands AArch64 fixed-vector immediate `G_VASHR` and
`G_VLSHR` and AMDGPU `G_AMDGPU_CVT_F32_UBYTE0` through `UBYTE3` only
for matching target triples. It also accepts exact binary32 `f0x` constants.
Inspect `boundary.expanded` for the target and instructions used. These
expansions are trusted assumptions about the target instructions.

For acyclic, pure machine functions the importer follows explicit jumps
and fallthroughs, checks listed successors and PHI predecessors, and
merges each return register with a `G_SELECT` on the branch condition.
PHIs must precede other instructions in their block. Each return COPY
must read a value already defined on every path reaching the COPY.
`CFG_PROVED` and `CFG_REFUTED` describe these guarded values, including
poison on a branch predicate. This is a value model. It does not model
branch UB, divergence, EXEC masks or speculative effects. Loops,
non-entry physical inputs, memory and division on expanded paths are
rejected. Expansion is bounded at 64 blocks and 128 block visits.

#### Byte order in region verification

The MIR module must identify one byte order in its LLVM DataLayout. For example,
the bytes `01 23 45 67` at increasing addresses load as `0x67452301` under `e`
and `0x01234567` under `E`. A truncation of that load to eight bits reads
the byte at offset zero or three, respectively. The same distinction applies to
a bitcast of four i8 lanes to i32. A shuffle mask still uses logical lane indices.

The region importer records the order in the target profile. Memory claims
also bind the order in the contract, the Lean effects and their replay.
Mixing orders or omitting a required order blocks a function claim.
[Memory model](phase28/architecture.md) and [lane conversions](phase27/vector-operations.md)
describe the supported shapes. Target-specific shortcuts and the separate
value-slice adapter retain their own restrictions.

#### Regions of a changed function

`gmir diff`, `gmir review`, `gmir pass` and `gmir offline` split each changed
function into regions. A region is a small set of changed instructions with
the values that enter and leave it. The tool states one local rewrite for each
region and sends all of them to Lean in one batch. It then composes the local
proofs into one Lean theorem about the function.

```sh
gmir diff before.mir after.mir --forward --output "$work/regions"
gmir replay --evidence "$work/regions" --strict
```

Each function row lists its regions in `regions` and names the evidence for
its status in `basis`. Only `function-theorem` and `function-refutation` decide
a function. The [architecture](phase25/architecture.md) describes the pipeline.
The `conclusion` is `behavioral_refinement`, the
[refinement contract](phase26/refinement.md), or `total_on_admissible_inputs`
with `--total`.

In a `REFUTED` row, `function.ends` says how each side ends on the entry state:
`returns`, `undefined` or `diverges`. Lean checks both. A run that only uses all
its steps refutes nothing. If `function.assumptions` contains
`source-divergence-is-defined`, the result does not apply to a function that is
`mustprogress`.

| Status | Meaning |
| --- | --- |
| `PROVED` | Lean checked the theorem about the complete captured function. |
| `REFUTED` | Lean checked an entry state on which the function violates the requested refinement. |
| `REGION_PROVED` | Lean proved the local rewrite, and the checker bound it to both snapshots. |
| `REGION_REFUTED` | Lean checked a counterexample of the local rewrite. The surrounding code might not produce these inputs. If the region also has `context: PROVED`, the function theorem uses the region with the facts of its place ([facts](phase27/facts.md)). |
| `REGIONS_PROVED` | Every region is proved. This is not a proof of the function. |
| `REGIONS_REFUTED` | At least one region is refuted. This is not a counterexample of the function. |
| `PAIR_UNVERIFIED` | The log does not show that both snapshots come from one pass instance. |
| `CAPTURE_LIMIT` | The compiler reached a resource limit. |
| `INVALID_INPUT` | The MIR of this function is malformed, such as an operation with a missing operand, a jump to a missing block or a register that is read before its definition. Other functions of the run continue. |

`target` compares the machines of both snapshots. A local rewrite is pure
integer arithmetic and holds on every target. The machine of a function
(`provenance.machine`) is what the pinned `llvm-as` reads from the IR module of
the MIR file and the pinned `llvm-dis` prints: the triple, the data layout,
each module flag and the function header with each attribute. Build the two
tools with `integration/ir_tools.sh LLVM_CHECKOUT` (it replaces an output
directory only if that is empty, or if its record `ir_tools.sha256` agrees with
each file and it has no other files), or set `GMIR_IR_TOOLS` or
`LLVM_BUILD_DIR` to a pinned build that has them. `different` means that any
part of the machine or the tables differ, so no result applies to one machine.
Such a function is never `PROVED` or `REFUTED`: its row has the reason
`target-mismatch` or keeps `REGIONS_REFUTED`, and strict replay rejects a
function claim for it. A file without an IR module, a module that the tools do
not accept, or missing tools give `UNSUPPORTED` with the reason
`target-unknown: ...`. `open`
means that a profile is incomplete or contradicts itself. `gaps` names each
reason, such as `unknown architecture`. A contradictory profile also blocks each
function claim (`contradictory-target`). A capture whose command has
`-amdgpu-xnack` or `-amdgpu-sramecc` gets `UNKNOWN` with the reason
`target-override`. The tool never assumes a GPU model.

A region that is never sent to Lean keeps its reason in
`instances.json`, and strict replay lists it in `skipped`. `ACCEPTED` means
that the evidence is consistent. It does not mean that every region is proved.

Read `coverage` and `gaps` before you rely on a result. A loop stays
`partial`, and `relations.json` lists its seven open obligations. Memory
accesses, unknown implicit writes, irreducible loops and nondeterministic
values are gaps. For the last item, the gap stays in the list, but the function
can be `PROVED` or `REFUTED`:
[Nondeterministic values](phase26/choices.md#production) gives the rules and the
limits. [Floating-point formats](phase29/formats.md) defines the formats, the
constants and the NaN results. `G_FNEG`, `G_FABS`, `G_FCONSTANT` and `G_BITCAST`
are bit operations, and a function with them can get a verdict.
[Comparison and arithmetic](phase29/arithmetic.md) does the same for `G_FCMP`,
`G_IS_FPCLASS` and `G_FCOPYSIGN`. [Conversions](phase29/conversions.md) defines
`G_SITOFP`, `G_UITOFP`, `G_FPTOSI`, `G_FPTOUI` and the two saturating operations. A
function with them on `f16`, `bf16`, `f32` or `f64` can get a verdict.
The function checker also handles typed `G_FPEXT`, `G_FPTRUNC`, `G_FCANONICALIZE` and arithmetic
under the [recorded conditions](phase29/acceptance.md).
[Fused operations, minimum and maximum](phase29/fused.md) defines `G_FMA`,
`G_FMAD` and the eight minimum and maximum operations. [The environment](phase29/environment.md) defines the
rounding, the denormal modes and the reasons for strict operations.
[Vectors and memory](phase29/vectors-memory.md) defines floating-point lanes, loads and stores.
A sequential function can combine a typed conversion with a memory access under its explicit interference assumption.
[Fast-math flags](phase29/fastmath.md) defines the seven flags and `nneg`, and the class of
each floating-point operation without a model (`floatBoundary` in a report).
Entries in `witnesses` come from a Python interpreter, so
they have `trusted: false`. A function with such a witness is never
`REGIONS_PROVED`.

`--strict` parses the raw snapshots again. It rebuilds every graph, rewrite
and instance binding, rechecks the Lean library, and then replays each
certificate and function claim. It never searches.
A failure names the rejected field. Keep the complete output directory.
The MIR reader and the return convention are trusted Python code. Lean checks
the local rewrites, and it checks the function claims of `PROVED` and `REFUTED`
rows. The binding of a row with basis `regions` is checked in Python only.
Replay recomputes `summary` from the claims in `run.json` and does not read
`report.json`.

`gmir offline DIRECTORY` reads a saved `capture.json` and the snapshots that
it names. It needs no compiler and no network.

For LLVM IR, choose one GlobalISel machine pass. For example, from the repository root:

```sh
gmir pass tests/gmir/legalize-i8.ll --pass legalizer --llc "$LLC" --no-cache --strict-ci --output result
gmir replay --strict --evidence result
```

The same llc and target options produce both MIR snapshots. A third invocation
prints adjacent before and after frames for the named pass. Each pair must
match its snapshots before the function can be proved. The claim is that
the result refines the input under the recorded entry contract. For a single pass,
`report.json` lists unchanged functions under `unchangedFunctions` when
both the complete MIR snapshots and the paired pass log show no change.
This ignores the Legalizer's stage marker. A changed function still needs
its inputs, control flow and side effects, including unchanged instructions
that affect the rewrite. An unchanged function contributes no proof.
A run with only unchanged functions gives `NO_GMIR_CHANGE` and an `EMPTY`
verdict under `--strict-ci`. See `run.json` for the replayable evidence.

For generic MIR, `gmir pass` and `gmir diff --forward` report `diffScope`
when the instruction lists differ. The frontend compares ordered instructions
before building the semantic graphs. `IN_DIFF` marks changed instructions.
`DEPENDENCY` covers affected uses, their producers and conservative context
such as memory and control flow. `UNRELATED` means outside this data slice.
The counts and located gaps are diagnostics. A function-wide failure may
have no instruction location. A location with no side names both candidates.

When an unsupported function yields no regions, a single-block SSA change
may still give a standalone scalar statement. This requires a contiguous
rewrite with matching live outputs and unrelated context. Other inputs to
the statement are arbitrary typed values. The full function and its effects
are preserved for the original check. The statement and its answer appear
under `diffScope.statement` and `diffScope.local`. Replay the separate
statement with `gmir replay --strict --evidence result/isolated`. A proof or
counterexample here applies only to that statement. Function coverage and
the exit status still use the original function result.

Each explicit GlobalISel RUN selects one configuration. Without RUN lines,
a standalone `.ll` supplies its target triple in the IR. Use `--run "llc ..."`
to specify one command for either input format. A `.mir` input names its
pipeline with `-run-pass` in the command and takes no `--pass`.
Set `GMIR_CACHE` to a
directory to reuse certificates, and add `--no-cache` to ignore it. Replay
checks a reused certificate in the same way as a new one.

The [public package](../region-core/README.md) describes the file formats.

### Extract a scalable GEP from GlobalISel

Use an AArch64-enabled `llc` built with
[LLVM PR 249683](https://github.com/llvm/llvm-project/pull/249683).
Set `LLVM_SRC` to its llvm-project checkout and use the PR's
[IR test](https://github.com/llvm/llvm-project/blob/828e632c35a63c2d0e2bfa254681e7b71b08096d/llvm/test/CodeGen/AArch64/GlobalISel/irtranslator-scalable-vector-gep.ll).
Capture the generic instructions immediately after IR translation, where
[translateGetElementPtr](https://github.com/llvm/llvm-project/blob/828e632c35a63c2d0e2bfa254681e7b71b08096d/llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp#L2411)
has emitted the generic address calculation. Look under each YAML
`name:` in the `body: |` section.
The original translator asserts on a scalable result, so there is no
before-patch MIR to compare for this test. Later, AArch64 legalization
can fall back to SelectionDAG for scalable `G_PTR_ADD`.

```sh
work=$(mktemp -d)
testdir="$LLVM_SRC/llvm/test/CodeGen/AArch64/GlobalISel"
llc -mtriple=aarch64 -mattr=+sve -O0 -global-isel=1 \
  -aarch64-enable-gisel-sve -stop-after=ir-translator -verify-machineinstrs \
  "$testdir/irtranslator-scalable-vector-gep.ll" -o "$work/gep.mir"
sed -n '/^name: *vec_base_const_idx$/,/^\.\.\.$/p' "$work/gep.mir"
gmir validate "$testdir/irtranslator-scalable-vector-gep.ll" "$work/gep.mir" \
  --output "$work/translation"
```

`gmir validate` derives an independent reference from the supplied IR,
without using function-specific templates. It accepts straight-line integer
binary operations, i32-to-i64 sign and zero extensions, and GEPs on
integral p0, using little-endian AArch64 register arguments and results.
The supported GEP subset includes scalar, fixed and scalable indices,
scalable i64 constant splats, integer elements, arrays, unpacked literal
structs and at most one variable index. Flagged GEPs require a single
variable i64 index. The importer recognizes a constant inserted into
lane zero of an otherwise unused undefined scalable vector and immediately
read from the same lane. The frontend uses the dump's DataLayout for field
padding, allocation stride and pointer width. It reports unsupported
signatures, types and instructions per function. For IRTranslator cuts,
`review` also stores the head translation check under each run's
`validation`, even if the base compiler fails. Read `validationCounts`
for those results and `counts` for the two-build comparison. A function
tested at two optimization levels contributes twice. The proofs cover the
generated register and address model. The IR parser, layout calculation,
lane-zero simplification and ABI mapping are trusted.

To compare builds, use the same test with `gmir review`. It honors the
explicit `-stop-after=ir-translator`. If one side fails, the report records
`COMPILATION_FAILURE` and retains the other dump for inspection.

```sh
.lake/build/bin/gmir review "$testdir/irtranslator-scalable-vector-gep.ll" \
  --base-llc "$BASE_LLC" --head-llc "$HEAD_LLC" --output "$work/comparison"
```

To include the PR's `sve-gep.ll` and `combine-mul.mir` tests, use
`gmir review 249683 --base-llc "$BASE_LLC" --head-llc "$HEAD_LLC"`.
This fetches test inputs via `gh`. Supply the two compiler binaries
yourself. The report records their hashes separately from the PR revisions.
For `sve-gep.ll`, inspect the IRTranslator run with
`-aarch64-enable-gisel-sve`. A scalable **result** with a fixed stride
can be checked. A scalable **stride** can leave no translated body
(`NO_COMPARABLE_GMIR`).

On macOS the pass capture process samples compiler resident memory
every 50 ms because Darwin rejects a finite address-space limit.
Other platforms use the address-space limit. Both paths bound execution
time and output size. Sampling can miss brief memory spikes.

An explicit test cut takes precedence. For a PR without one, filenames
under `llvm/lib/` supply hints for IR translation, pre-legalization,
legalization and post-legalization. Inspect `passHints` and the actual
`argv` for each run. Without a hint, the defaults are before legalization
and before register bank selection. An unsupported explicit cut is
reported instead of silently substituting another stage.

Changes to AMDGPU register bank legalization select the boundaries before
and after `amdgpu-reg-bank-select`, then after `amdgpu-reg-bank-legalize`.
Changes to `AMDGPULegalizerInfo` retain the two Legalizer cuts and also
capture the output of `amdgpu-reg-bank-legalize` on AMDGPU. An explicit
test cut still takes precedence. A banked snapshot must be legalized,
bank-selected and unselected.

At the downstream cut, `reference` compares the patched compiler's
`-stop-before=amdgpu-reg-bank-legalize` and `-stop-after=amdgpu-reg-bank-legalize`
outputs. Check the primary row separately. A missing output from main
still gives `NO_COMPARABLE_GMIR`, even when the reference proof succeeds.
A timeout remains a tool error. For small sets of edited functions (up to
eight), a timeout after Legalizer can also produce `isolatedLegalizer`
evidence. Both compilers run on the same standalone, self-contained
numeric vector freeze. This comparison does not cover sibling functions.

#### AMDGPU banked blocks

The `banks amdgpu legalize` statement contains both complete single-block
bodies. Replay checks their typed SSA definitions, ordered operands,
memory operands, register banks and terminators before using a theorem
from [BankLegalize.lean](../GMIR/BankLegalize.lean). The supported
observations assume common live-ins and fixed EXEC within a single wave.

| Transformation | Observation and assumptions |
| --- | --- |
| Uniform pointer mask followed by readfirstlane | Every returned word through the SGPR-to-VGPR copies. EXEC must be nonempty. |
| Uniform i64 truncation and promoted addition | Global store address and low 16 payload bits, for independent ANYEXT choices. The common kernarg read must be valid and invariant. |
| Uniform i64 truncation and f16 multiply | The same store observation, with the same ordered multiplication, FP mode and NaN result policy. |
| Seven 64-bit lanes through freeze | One choice per lane and 56 bytes of ordered writes. The matcher checks pointer conversions, offsets and split reads. Pointer lanes use integral p1 with one poison bit per lane. |

The seven-lane widening reads **64 bytes** where the input reads **56**.
The report records `extraReadBytes` and the memory assumptions. The proof
requires a valid aligned input snapshot including all eight extra bytes,
defined pointer offsets, a valid destination and no concurrent observers.
It cannot establish that a particular allocation permits the wider read.
No proof covers instruction selection or arbitrary EXEC changes.

Run `gmir prove tests/mir/banks/splitFreeze.mir --equiv` to check a
captured block pair. The fixtures under `tests/mir/banks` come from the
LLVM tests in [#254867](https://github.com/llvm/llvm-project/pull/254867),
[#254663](https://github.com/llvm/llvm-project/pull/254663) and
[#254837](https://github.com/llvm/llvm-project/pull/254837).

In [scalable-gep.mir](../examples/scalable-gep.mir), the source models
index 3 with a four-byte stride. The target comes from the function's
`body`. Turn the incoming `%0:_(<vscale x 2 x p0>) = COPY $z0` into
a typed input, keep the generic assignments, and replace the outgoing
`$z0 = COPY %3(...)` and return instruction with `ret %3`.
To check equivalence, run `gmir prove examples/scalable-gep.mir --equiv`.

### Compare a single MIR combiner pass

For a `.mir` test, `gmir review` runs the explicit `-run-pass` list on
both compilers. A single-block fixture can end with physical output
copies. Their register names and types must agree across the two dumps.
The comparison observes all copied bits. For a narrow ABI return, check
the actual return width before interpreting a register difference.

[This AMDGPU fixture](../examples/narrow-shl-nsw.mir) exercises the narrowing
of a signed-no-wrap shift in [#237714](https://github.com/llvm/llvm-project/pull/237714)
and [#238803](https://github.com/llvm/llvm-project/pull/238803).
Use the unmodified compiler and a build with one of the patches.

```sh
.lake/build/bin/gmir review examples/narrow-shl-nsw.mir \
  --base-llc "$BASE_LLC" --head-llc "$HEAD_LLC"
```

### Verify rewrites and LLVM PRs

After building, use `gmir verify` with one or more standalone GMIR rewrites
or with [live PRs](#live-llvm-prs).

```sh
gmir verify examples/xor.mir examples/weak.mir
```

The JSON response gives the overall status and the directory containing
`report.json`, the inputs and any certificates. Use `--output` to choose a
new directory. For files, inspect `results` for the verdict on each rewrite.
The first example reports `PROVED` for XOR and `REFUTED` for the weaker guard.

Standalone `prove` and `verify` default to forward refinement. Add `--equiv`
to check both directions with the same guard and output order. A checked
refutation in either direction refutes equivalence. Otherwise an unsupported
direction takes precedence over an open goal. One envelope retains all
available checked evidence, including partial results. Add `--explain` to see
candidate selection, open goals and budget limits. See the
[proof search limits and evidence](automatic-proof-progress.md).

Both commands use the same proof search, including a bitwise Lean tactic
for eligible scalar rewrites with one to four inputs and an optional extra
input guarded by `defined`. A fresh process checks decisive certificates
against the original bytes. Inconclusive checks stay `UNKNOWN`.

#### Scope summary and strict CI

Every verification command returns `summary`. It counts the discovered,
attempted, proven, refuted, unknown, unsupported, skipped, invalid and failed
units of `requestedScope`, and gives one `verdict`. `coverage` is the attempted
share of the discovered units. It does not measure the rest of a PR.

By default an open or refuted result still exits 0. Add `--strict-ci` to
`verify`, `prove`, `diff`, `review`, `validate`, `pass` or `offline` to derive
the exit code from the verdict. Only a fully proved scope exits 0.

| Exit | Verdict | Meaning |
| --- | --- | --- |
| 0 | `PROVED` | Every unit is proved for the requested conclusion. |
| 1 | `TOOL_ERROR`, `PATCH_CONFLICT` | A tool, compilation or patch application failed. |
| 2 | `INVALID_INPUT` | A unit is malformed. |
| 3 | `UNSUPPORTED` | No unit is proved, refuted or open, and at least one is outside the model. |
| 4 | `REFUTED` | At least one unit has a checked refutation. |
| 5 | `UNKNOWN` | No unit is proved, and at least one is open. Region-level results count as open. |
| 6 | `PARTIAL` | Some units are proved. The others are open, unsupported or skipped. |
| 7 | `EMPTY` | The request is valid but has nothing to prove, such as two equal dumps. |

Errors take precedence over refutations, and refutations over the other rows.
A command line without its required arguments also exits 2. It prints usage to
stderr and no JSON, because there is no request. `EMPTY` always has a report.

Use `gmir replay --evidence DIRECTORY --strict` on the output directory of any
of these commands. `gmir prove` returns a single certificate instead.

#### Live LLVM PRs

Run `gmir verify --pr <number>` with an authenticated GitHub CLI.
The checker fetches LLVM main and pins the PR head and base. It reconstructs
the full binary diff from the merge base to the head, checks the file list
against GitHub and applies the patch to main in a temporary Git index.
For changes confined to LLVM test files (`.mir` or `.ll`), the checker
compares all affected paths at head and main, including both names of a
rename. If the same paths are absent and all remaining modes and blob IDs
match, it records `TESTS_ALREADY_PRESENT`, uses the main tree as patched
output and selects tests from the original diff.
The per-PR fields `main` and `patchedTree` identify the exact comparison pair.
When the baseline differs from today's LLVM main, `currentMain` retains the
fetched revision. Check `patchStatus` before interpreting results.

| Status | Pair |
| --- | --- |
| `MERGED_HISTORY` | First parent and actual merge commit, with the landed diff saved separately. A different changed-file set is an error. |
| `BRANCH_BASE` | Merge base and head of a PR targeting a branch other than main. This retains the prerequisite changes. |
| `PR_SNAPSHOT` | Merge base and head when a change to LLVM library sources, headers, TableGen, CMake or GlobalISel unit tests conflicts with current main. `mainConflict` retains the diagnostic. |
| `PATCH_CONFLICT` | No usable pair. The command returns a nonzero exit. |
| Absent after successful application | Current main and the tree obtained by applying the diff. |

The checker derives changed lines from the selected pair. It accepts multiple numbers
and shares certificates for identical rewrites within a run.
If a PR's metadata or patch cannot be retrieved consistently, the checker
records a `TOOL_ERROR` with the PR number, stage and reason. It finishes
the other PRs and exits with code 1. If Git cannot read a patched test
file, the report includes its path and the `cat-file` stage. Processing
continues with the remaining files and PRs, with the same nonzero exit.
A failure to fetch the common main revision still stops the entire batch.
No prior PR models, expected verdicts or manual replay are required.

The CLI extracts obligations only from changed `.mir` and `.ll` files under
`llvm/test/CodeGen/`. It also runs changed `TEST`, `TEST_F` and `GTEST_TEST` cases in GlobalISel C++
unit test sources, including edits within existing bodies. Local builds of
`GlobalISelTests` select the backend from the fixture prefix (AMDGPU, X86,
RISCV, ARM or Mips), defaulting to AArch64. The report records log digests,
exit codes and a separate regression result. A timeout preserves partial output.
Missing, skipped and failed executions are errors. Even a passing concrete
test contributes no proof. Other files participate in the full patch check
and appear in `skipped`. An implementation-only patch makes no proof attempt.
`counts` reports it as `UNSUPPORTED`, and `summary.verdict` is `EMPTY`.

On Linux the default sandbox builds llc and FileCheck together from
the exact llvm-project object used for that side of the comparison.
For trusted local sources and test inputs on a machine without bubblewrap,
the following commands build a local pair and use it for verification.

```sh
python3 integration/compilers.py --trusted-local --output tools.json "$MAIN" "$PATCHED_TREE"
gmir verify --pr "$NUMBER" --pr-tools tools.json
```

Use the full `main` and `patchedTree` object IDs from the report. Both must
exist in the same local llvm-project repository under
`$XDG_CACHE_HOME/lean-gmir/llvm.git` (default `~/.cache/lean-gmir/llvm.git`).
An applied tree can differ from the PR head. If main advances and the pair
changes, rebuild for the new IDs. Omitting the revisions builds the
project pin for fixed fixtures. Repeat `--target` to restrict the six
default backends. Only run this command for revisions you trust because
the host executes build scripts and binaries without sandboxing.

```sh
python3 integration/compilers.py --trusted-local --output pinned.json
GMIR_PR_TOOLS=pinned.json python3 -m unittest tests.test_pr_toolchain.PinnedDiagnostics \
    tests.test_pr_stages.PinnedStages tests.test_pr_check_routes.Upstream
```

The opt-in tests read original inputs from that Git object, run the
original commands and the diagnostic route, and check the FileCheck input
digests and exit codes. The manifest maps each full comparison revision
to a target such as `AArch64`, `RISCV`, `AMDGPU` or `GlobalISelTests`.
Each target entry must give an absolute `path` to a nonempty executable
file and its `sha256`. MIR comparisons requiring assertions use a separate
`AArch64-assert` entry for each revision. A release
build can additionally supply a `rules` object mapping a named combiner rule
to the integer ID from that build's generated table. These tools run directly
on the host. The compiler and FileCheck must report a version ending in
`-gmir-<full object ID>`, embedded by the build helper. A hash alone cannot
associate a tool with the listed revision. Both the hash and the version
are checked before replay. The marker records the selected source and
does not authenticate an untrusted build. The explicit `verify --pr`
base/head llc path checks these markers against the PR base and head.
GlobalISelTests remains hash-checked. Without the flag, automatic
compilation and execution still require the Linux sandbox.

A new or edited GlobalISel RUN command selects all functions in the patched
test for that command. The same applies when a module header edit changes
the command’s effective triple or DataLayout. A command-line triple still
overrides the module triple, subject to the MIR target checks. Other commands
keep function-level selection. The checker compares joined RUN lines, so
reordering them alone does not select extra functions. A removed command
has no patched run to check. RUN discovery reads quoted options on the
compiler side of the pipe. FileCheck arguments cannot enable a compiler pass.

For IR files the checker tracks which functions have edited checks under
each command's active prefixes. This includes checks in function bodies,
leading and trailing labels, and deletions in the old file. Checks owned
only by a sibling llc invocation can leave a GlobalISel RUN `unaffected`.
A real change to the IR or a dependency still reaches every relevant RUN.
Commands without a recognized FileCheck invocation retain the conservative
selection.

- For changed MIR tests, the checker reads concrete FileCheck sequences
  without running lit. When every edit is a recognized check under another
  active prefix, a RUN appears as `unaffected` in the report and contributes
  no verdict or coverage unit. Shared prefixes still select every matching
  RUN. FileCheck prefixes can use separate values, equals signs or repeated
  options. Both `--check-prefix` and `--check-prefixes` accept comma-separated
  lists. Required prefixes must occur across the file unless the RUN
  specifies `--allow-unused-prefixes`. An active directive with an unsupported modifier such as
  `CHECK-NEXT{LITERAL}` makes its function `UNSUPPORTED`. The checker also
  diagnoses directives in unexpected positions. If it cannot identify
  an owning function, the RUN is `UNSUPPORTED`. In this PR frontend,
  literal MIR bodies and embedded IR modules accept
  explicit indentation and chomping indicators such as `|2`, `|-` and `|+`.
  They end at the next document, an explicit end marker or the end of the file.
  Edits in embedded IR select the corresponding MachineFunctions, including
  changes to function attributes and references to globals and metadata in
  the MIR itself. Shared module inputs or an ambiguous index select all
  owners. This indexing step supplies no additional proof assumptions.
  MIR expectations require stdout when an output is specified. They
  accept explicit MIR input and simplified output. Single-quoted MachineFunction
  names use YAML apostrophe escaping. Label separators accept spaces and tabs.
  The C++ backend resolves `-only-enable-rule` and `-disable-rule` with
  TableGen matchers from the pinned LLVM build for AArch64, AMDGPU, RISC-V
  and X86. It checks the pass spelling for the selected pass manager.
  The comparison driver accepts a named leaf or a supported multi-rule
  enable filter for the target. Only pinned capture uses the resolved
  numeric IDs. External compiler replay has a separate allowlist.
  The AMDGPU pair `simplify_demanded_bits,intrinsic_demanded_bits` is
  accepted only for FileCheck with an explicit AMDGPU triple. The second
  rule has no ID in the pinned build.
  The checker tests whether the expected MIR refines the test input.
  Expectation checks alone cannot establish what LLVM emits. A library
  change with a no-change expectation in a supported AArch64 pre- or
  post-legalizer combiner also triggers actual compiler comparisons.
  `compilerComparison` separates input-to-old, input-to-new and old-to-new.
  When the manifest supplies both matching trusted compilers and a
  library change includes an incomplete combiner expectation, the checker
  may still compare a complete single-block AArch64 integer input with
  the compiler outputs. The expectation remains unsupported.
  Only the patched comparison and expectation enter the requested verdict.
  `inventory` lists old refutations and invalid fields by PR, file and function,
  and counts unique inputs and forward rewrites. Shared fixtures retain
  distinct compiler comparisons. A prevented rewrite is a diagnostic.
  The FP extremum slice checks both signs of zero per lane, excluding
  other inputs. Pure debug metadata and LegalizerInfo diagnostics are
  skipped for proofs. Supply a trusted `FileCheck` entry at the patched
  revision to replay supported debug-only O0 combiner commands. Legalizer
  diagnostics also require an `AArch64-assert` or `RISCV-assert` entry.
  Their concrete results appear under `regression`.

  When the patched manifest provides both FileCheck and the matching target
  compiler, an unsupported RUN can also carry diagnostic replay evidence.
  The allowlist covers the GISel value-tracking printer, selected IR stops
  from IR translation through instruction selection, assembly output and
  MIR passes. The diagnostic tables in
  [live_checks.py](../integration/live_checks.py) bind each MIR pipeline
  to its backend, pass manager and permitted controls. Wrapped passes and
  ordered sequences retain their original arguments. A fixture without
  an explicit command-line triple can select a compiler from its IR.
  The checker preserves the command's original target options. It validates
  FileCheck variable presets against the actual fixture and keeps missed
  optimization remarks in the merged stream when requested.
  FileCheck can check sparse patterns and target register classes once
  for the whole MIR file. With a matching tool manifest, this also applies
  when only a slice of an expectation has a proof obligation. A slice
  alone never starts a compiler build. The replay
  preserves stdin and merged output modes. A matching FileCheck result
  leaves each function's original verdict intact.
  Late IR stops use a separately identified generic cut before register
  bank selection for a paired comparison. If a base build fails, a
  diagnostic run on the patched tool can still supply FileCheck evidence.
  The report retains the original build failure.
  An explicit unregistered-pass diagnostic for the single legacy
  register bank selection pass allows one retry between `reg-bank-select`
  and `regbankselect`. The row retains the original command, the attempted
  alias in `argv` and the first diagnostic in `passCompatibility`. Negative
  RUNs, pass lists and target-specific passes never use this retry.

  A failed tool or check produces a tool error. `failureKind` distinguishes
  `TOOLCHAIN`, `MIR_PARSE`, `LLC_ERROR`, `FILECHECK_MISMATCH` (exit 1),
  `FILECHECK_ERROR` and `RUN_COMMAND`. A second failure during diagnostic
  replay after a build error uses `diagnosticFailureKind`. The inventory
  separates `toolFailures` from `proofRefutations`, which lists directions
  with replay-accepted counterexamples. No replay of a free-form pass
  list or user-supplied output path is allowed.
  For MIPS32r2
  instruction selection it can check left/right word pairs on either
  endianness under the [word model](../GMIR/Mips.lean). This path
  excludes microMIPS, release 6 and halfword accesses.
  Pre-bank AArch64 scalar GPR definitions retain their integer type.
  For AMDGPU generic instructions, a typed slice may project SSA values
  in a single SGPR or VGPR bank. The boundary records the bank. It covers
  the scalar value or one lane, and excludes bank allocation, cross-lane
  behavior, memory and special registers.
  A single implicit 16-bit virtual result on `S_ENDPGM` can serve as
  the observable output. A widened build followed by a terminal extract
  at the same input index compares all original lanes. An out-of-range
  source index produces poison. A shuffle mask entry of `undef` also
  produces a poison lane. AArch64 pairwise-add slices compare the ordered
  f32 operands, keeping each unmerge result distinct.

  AArch64 unsigned reductions of 65–512 bytes from one load can use a
  sum in the inclusive range from zero to 255 times the lane count.
  The extractor checks that the reduction covers each lane exactly once
  and tracks narrowing of partial sums. If the old compiler fails on
  a multi-function fixture, a standalone reduction can be retried for
  diagnostic evidence. The original RUN failure remains visible.
  Scalar memory splits compare contiguous byte footprints and alignment
  in the target byte order, including big-endian 80-, 96- and 160-bit
  stores. Proofs assume valid memory and defined address calculations.

  AArch64 scalar `G_VSCALE` slices share one defined scale across both sides.
  A void stub may specify `vscale_range(1,N)` inline or via an attribute
  group. The single argument form `vscale_range(1)` sets N to 1. A representable
  power-of-two upper bound uses `1 + (input & (N-1))`. An unconstrained scale covers all
  bit patterns. An edit to the embedded range selects its user even when
  the machine body is unchanged. Check the scale against the target before interpreting a
  refutation. For AMDGPU, a direct `G_SEXT_INREG` to zero-offset `S_BFE_I64`
  slice compares the value of one SGPR pair and excludes SCC and other state.
  The AMDGPU p1 vector-copy slice compares the stored bits using a
  little-endian integral 64-bit pointer carrier. Its boundary records
  read and write sizes. It assumes valid accesses including any extra
  bytes read and excludes provenance and memory safety.
- For supported CodeGen IR tests with explicit GlobalISel RUN lines,
  the checker builds `llc` for the selected pair, then compares
  both on the same patched IR at the recorded pass boundary. Selection
  tracks multiline headers and quoted function names. Changed checks can
  also identify an owner through line-anchored assembly and MIR labels,
  an IR definition header, a named instruction selection fallback warning
  or an assembly symbol comment matching the label. Other regular
  expressions in labels do not determine a function. Changes to shared
  attribute groups select the functions that reference them directly in
  their headers or call sites. Renumbering an otherwise identical group
  alone does not. Changes to a defined function’s interface also select
  its users. A shared global reference triggers a full module check.
  Changes to initializers, aliases and metadata select direct and transitive
  users. Module assembly, comdats, named metadata, LLVM special globals,
  named types and external function declarations can affect all
  surviving definitions, so the checker revisits the entire module.
  See the [Linux prerequisites](install.md#live-llvm-prs). The cache under
  `$XDG_CACHE_HOME/lean-gmir` (default `~/.cache/lean-gmir`) stores a
  shallow bare LLVM repository and binaries keyed by revision and target.
  The report records compiler identities and dump hashes. Cold builds
  also produce build logs in the output directory. Compiler setup and build
  failures appear as `TOOL_ERROR` at stage `build`. A timeout or launch
  failure during primary compilation reports `TOOL_ERROR` with the side
  and pass boundary. Other cuts continue. The IR path recognizes
  32-bit X86, ARM and Thumb subarchitectures, and both widths and byte
  orders of Mips. ARM64EC, arm64e and arm64_32 tests select the AArch64
  backend. The compiler still receives the requested triple.
  Target and pipeline controls use a restricted list of values, including
  relocation, code model, float ABI and register bank selection.
  Negative RUNs are skipped for proofs. With trusted target and FileCheck
  binaries at the patched revision, supported `not llc ... 2>&1 | FileCheck %s`
  commands require exit 1 and matching diagnostics. Signals, fatal errors,
  unexpected success and mismatches fail the regression. Inspect
  `compilerExit`, `fileCheckExit` and `fileCheckInputSHA256`. Use lit for
  `not --crash` and commands outside the supported subset.
  If main has no post-legalizer output for a function, a separate
  `reference` check can compare the patched compiler’s input and output
  at legalization when the target triple and layout agree. The comparison against main
  remains `NO_COMPARABLE_GMIR`.
  Unresolved attribute IDs shared by both versions stay opaque during
  selection and are reported. Both compilers still receive the original IR.
  A RISC-V scalar splat slice stops at the broadcast input. It tracks
  index zero through insert/extract and VLMAX moves. The frame cast
  slice checks only the bits passed in `$x10` given the same frame address.
  For scalar AMDGPU `fabs(fmul)` contracted into FMA or FMAD, a slice
  checks the finite product and addend signs, including both subtraction
  orders. FMA requires contract on both original arithmetic operations.
  FMAD rounds the product separately. An expanded BF16 multiply may
  require an earlier source boundary. In that case the report keeps the
  unsupported same-cut comparison in `sameCut` and identifies the source
  as main before legalization. The projection follows the low lane of
  a packed pair or the BF16 sign bit shifted into the f32 sign position.
  These slices exclude rounding, exceptions, the numerical result and
  memory effects.
  Selected RISC-V vector selects also compare the IR expression with
  the returned bits under explicit ABI assumptions. AArch64 interleaved
  stores compare lane order with the IRTranslator output on each revision.
  Explicit pass boundaries apply to the primary comparison. An auxiliary
  dump uses its own boundary and retains all other code generation options.
  An auxiliary dump failure is recorded for each dependent check. Other
  functions and independent checks continue. A tool failure gives a nonzero
  exit, while an unsupported dump format is reported as `UNSUPPORTED`.

Inspect `report.json` for the exact source, function, boundary, assumptions
and evidence. Multiple PRs appear under `prs`. Check `countsBySource`
to distinguish a baseline counterexample from one on patched main. Files
outside the supported paths appear in `skipped`. Counts include runs,
functions and additional checks. They are not a fraction of the PR proved.
`NO_GMIR_CHANGE` and `NO_COMPARABLE_GMIR` do not establish correctness.
`SLICE_PROVED` covers only the recorded values. A forward proof permits
a poison result to become defined. It does not imply equivalence.
`UNKNOWN` means proof search was inconclusive. `UNSUPPORTED` marks gaps in
extraction or modeling. Check which revision a counterexample concerns.

To compare your own two builds, pass `--base-llc` and `--head-llc` with
one PR number. Like `gmir review`, this checks both directions. You
are responsible for matching those binaries to the revisions.

Use the [PR reply template](#pr-reply-template) to summarize the results.

#### PR reply template

For a [live LLVM PR](#live-llvm-prs), replace the placeholders below with
the results from `report.json` and any separate checks. See the
[published reply on LLVM #249668](https://github.com/llvm/llvm-project/pull/249668#issuecomment-7812833473)
for an example covering both `.mir` and `.ll` tests.

````markdown
[lean-gmir](https://github.com/lialan/lean-gmir/tree/main) proved that the
`G_*` MIR transformations observed in <tests and targets> preserve results
<under the proved conditions>.

**Equivalence : proved <conditions>** (<count and breakdown by test type>).

[Install lean-gmir](https://github.com/lialan/lean-gmir/blob/main/docs/install.md)

```sh
gmir verify --pr <number> --base-llc "$BASE_LLC" --head-llc "$HEAD_LLC"
```

<details>
<summary>Build setup, test coverage, poison and proof limits</summary>

Set `BASE_LLC` and `HEAD_LLC` to the unpatched and patched `llc` binaries.
I used lean-gmir <revision> and LLVM <baseline> with the patch from <PR head>.

| Test input | Changed functions | Target and pass boundary |
| --- | --- | --- |
| <file> | <functions> | <target, optimization level and stage> |

<Report unchanged and unsupported cases separately.>
<Give the forward and reverse results, any poison witnesses and replay counts.>
<Identify any additional proofs and their assumptions.>

The proofs cover only the extracted `G_*` MIR computations. The C++
implementation, IR lowering and final assembly are outside the proofs.
Extraction or modeling errors could hide bugs.

</details>
````

Use the equivalence verdict only when both directions hold under the stated
conditions. For forward refinement alone, write “lean-gmir proved that the
new MIR refines the original MIR” and use **Forward refinement proved**.

Plain `gmir verify --pr <number>` attempts both directions for compatible
rewrites. Function status and counts still describe forward refinement.
Check each function’s `classification`, `forward` and `reverse` records before
claiming equivalence. A reverse refutation alone leaves a forward proof intact.
Show that command and replace the build setup with
“I used lean-gmir <revision>, LLVM main <main> and the patched tree
<patchedTree> from PR head <head>” and the compiler identities from
`report.json`. Omit the build setup only if no IR test was compiled.

Keep `UNKNOWN` inconclusive and identify the direction of any `REFUTED`
result. Report `NO_GMIR_CHANGE`, `NO_COMPARABLE_GMIR`, `SLICE_PROVED`,
`UNSUPPORTED` and `PATCH_CONFLICT` separately. They do not establish
correctness.

### Target-specific scalar intrinsics

Put `target amdgcn-amd-amdhsa gfx1100 ieee-preserve` before `inputs`.
Use `G_INTRINSIC intrinsic(@llvm.amdgcn.mulhi.i24), %x, %y` with the
base name and typed operands. The [adapter](../AMDGCN.lean) checks the
overload and binds the target, chip and mode in each DAG node. Other
profiles are unsupported. The ten names cover signed and unsigned
`mul` and `mulhi` on low 24-bit inputs, `sbfe`, `ubfe`, `class`,
`frexp.mant`, `frexp.exp` and `cvt.off.f32.i4`. Poison propagates
from every operand. Floating-point status flags are outside this profile.

[amdgcn.mir](../examples/amdgcn.mir) extracts the high word of a 64-bit
intrinsic product. [mulhi.mir](../examples/mulhi.mir) expresses the same
source with generic truncations, extensions and a multiply. Both prove
refinement to one signed high-word intrinsic. Changing both extensions
to `G_ZEXT` and the target to `mulhi.u24` proves the unsigned variant.
Changing only the target gives a replayable counterexample. These are
model-level proofs. They do not verify instruction selection or hardware.

### Scalar operations and limits

- The limits are 64 KiB, 16 inputs, 1–64 live-outs, 8 operands (64
  for `G_MERGE_VALUES`) and up
  to 64 results per instruction, 64 instructions per side and 64 distinct
  nodes after sharing. Expanded expressions have at most 256 occurrences
  each and 4,096 in total across both sides of all live-outs.
- The CLI exposes 76 integer opcodes with executable probes in
  [generic.py](../integration/generic.py). They include saturating arithmetic,
  high and carryless products, funnel shifts and bitfield operations.
  The six signed and unsigned division and remainder operations accept
  [guarded input pairs](#guarded-division-and-remainder) or a same-width
  nonzero literal divisor. A signed literal divisor of −1 requires a
  literal dividend other than the signed minimum. Count operations require
  enough result bits for the input width or, for a literal, its actual count.
  [Decode.lean](../GMIR/Decode.lean) checks the exact operand and result types.
- Thirteen additional operations use floating-point bit patterns. `G_FNEG`,
  `G_FABS`, `G_FCOPYSIGN`, `G_IS_FPCLASS` and `G_FCMP`
  support binary16, binary32 and binary64. Use a final decimal class mask
  from 0 to 1023, as in `G_IS_FPCLASS %x, 64`. Write comparisons as
  `G_FCMP floatpred(oeq), %x, %y`. The predicates are
  `false oeq ogt oge olt ole one ord uno ueq ugt uge ult ule une true`.
  Classification and comparison return i1. `G_SITOFP` and `G_UITOFP`
  accept up to 64 input bits and round to nearest with ties to even.
  `G_FPTOSI` and `G_FPTOUI` truncate binary16, binary32 and binary64
  toward zero to produce integers of 1 to 256 bits. Nonfinite inputs
  and out-of-range truncated results give poison.
  `G_FPTOSI_SAT` and `G_FPTOUI_SAT` clamp to the result range and map
  NaNs to zero. `G_FPEXT` and `G_FPTRUNC` widen and narrow between the
  three binary formats. For a resize involving binary16, use typed MIR
  with `f16`. Width-only JSON cannot distinguish it from `bf16` and exits
  3 for an otherwise valid resize. A wrong cast direction exits 2.
  The pinned fold model quiets NaNs and rounds
  finite results to nearest with ties to even. This
  interface has no exception state or fast-math flags.
- For `G_ICMP intpred(ult), %x, %y`, choose the predicate from
  `eq ne slt sgt ult ugt sle sge ule uge`.
  The result, select conditions and carry bits use i1. Three-way comparisons
  `G_SCMP` and `G_UCMP` require a result of at least two bits.
- Write the bit offset of `G_INSERT` or `G_EXTRACT` and the narrow width
  of `G_SEXT_INREG` as a final unsigned decimal operand without leading zeros.
  For example, `%lo:_(i8) = G_EXTRACT %x, 0` takes the low byte
  of a wider input. `G_SBFX` and `G_UBFX` use two equal-width literal
  operands after the value for the offset and nonzero field width.
  The field must fit. [bfe-width.mir](../examples/bfe-width.mir) distinguishes
  a full generic field from an AMDGPU intrinsic width reduced modulo
  the value width. [ubfx-mask.mir](../examples/ubfx-mask.mir) checks a
  zero-offset extraction against a computed low-bit mask.

The JSON input file for `eval` maps every shared name to a hexadecimal string,
`"poison"`, `[value,"pattern"]` or `[value,knownZero,knownOne]`. The pattern
uses the KnownBits syntax above. Omitted masks are zero.
Masks must be disjoint and agree with each defined value. Poison may carry
consistent masks. A numeric zero alone gives no known-zero facts.

### Additional Lean checks

After `lake build`, run `lake env lean tests/Trust.lean` to check the
axioms of the following proofs and run the arithmetic boundary examples.
These models have no standalone MIR syntax.

| Model | What the proofs cover |
| --- | --- |
| [Transfer](../GMIR/Transfer.lean) | Intersection of known bits and minimum sign-bit count for MIN3/MAX3, and ORC.B transfer within one byte |
| [FixedDivision](../GMIR/FixedDivision.lean) | Signed floor correction, XOR sign test and signed or unsigned saturation with exact intermediate integers |
| [BFloat](../GMIR/BFloat.lean) | Sticky bit and round-to-odd for shifts 17 through 24, plus a sufficient condition for skipping NaN handling when rounding binary32 to bfloat16 |
| [Med3](../GMIR/Med3.lean) | A QNaN counterexample to the old outer-MAX guard in [LLVM PR 249142](https://github.com/llvm/llvm-project/pull/249142) and refinement with ordered numeric bounds and a non-NaN input or inner `nnan`, assuming canonicalized binary32 inputs |
| [Legalizer](../GMIR/Legalizer.lean) | One scalable insertion via a tail-undisturbed slide, EXEC mask algebra for one waterfall iteration and byte offsets touched by a volatile three-lane i16 load |

The byte-offset check ignores event boundaries and faults. The models
do not establish memory equivalence, loop behavior, target instruction
semantics or the correctness of the LLVM matchers.

### Symbolic scalar rewrites

Run `gmir prove examples/wordsym-refine.mir` or pass several rewrites to
`gmir verify`. After the existing search (including counterexamples and
specialization) misses, [WordSym](../GMIR/WordSym.lean) checks same-width
scalar `G_ADD`, `G_SUB`, `G_MUL`, `G_AND`, `G_OR` and `G_XOR` nodes.
It preserves input identity, operand order and every ordered output.
Vector layouts, freeze and specialized models use their existing paths.

One worker request tries the following checks in order. The `wordSym`
string in `body.proof` selects the same fixed theorem for proof, Lean
export and independent replay.

| Version | Check | Example |
| --- | --- | --- |
| `eq-v1` | [`check_sound`](../GMIR/WordSymSound.lean) folds literal pairs, removes neutral operands and combines adjacent right-hand AND masks on both sides. | [Pair](../examples/wordsym-pair.mir) and [pair with a guard](../examples/wordsym-defined.mir) |
| `refine-v1` | [`checkRefine_sound`](../GMIR/WordSymRefineSound.lean) keeps equal pairs and further reduces only the source of each remaining pair. | [Dropping a poison dependency](../examples/wordsym-refine.mir) |
| `guard-v1` | [`checkGuard_sound`](../GMIR/WordSymGuardSound.lean) normalizes both sides using facts from the original guard under a sound environment. | [Disjoint addition](../examples/wordsym-guard.mir) |

The first two checks work under any decoded scalar guard without using
its facts. Equality preserves poison even in `x & 0`. Refinement can
replace `a xor a`, `a & 0` and `a * 0` with zero, including a zero on
the left of AND or MUL. This can expose further identities such as
`0 + y = y`. In the refinement example, a poison `x` can become irrelevant
to both outputs. Reversing the rewrite can introduce poison into a
defined output. Reducing both sides this way would also incorrectly
accept `x xor x` to `y xor y` when only `y` is poison.

With `pre masks(%x, %y, false)`, the inputs' known zero bits together
cover every bit. WordSym can rewrite their sum to OR, including under
other operations. Both propagate poison. With `pre %x defined`, it can
also replace `x xor x` with zero and fold AND with a literal mask when
one KnownBits fact determines all selected bits. KnownBits alone admits
poison. These checks use matching widths and direct input indices and
can select facts from conjunctions. The certificate binds the original
rewrite, guard and DAG even when a fact goes unused. LLVM's inference
of these facts remains outside the proof.

A miss leaves the bitwise and fact candidates available. If no proof
or counterexample succeeds, the result is `UNKNOWN` with no certificate.
A template or axiom audit failure after a positive WordSym check is a
tool error. Replay reconstructs only the recorded proof and requires
matching dependencies. Regenerate certificates after changing builds.
See the [WordSym comparison](../results/4246dc6/README.md) for inputs,
timings and reproduction commands.

### Results and replay

`check` returns `CHECKED` with the canonical DAG. `eval` returns `EVALUATED`
with the guard, ordered pairs and pointwise refinement even if the guard is
false. Neither outcome establishes validity.

`prove` tries an exact registry match, identity and neutral-element proofs,
floating-point sign identities and congruence under reassociation and operand
swaps.
In [commute.mir](../examples/commute.mir) each of `G_ADD`, `G_XOR`, `G_AND`,
`G_OR` and `G_MUL` swaps its operands. The proof checks both the shared
sum and the final product, including poison inputs.
In [reassociate.mir](../examples/reassociate.mir), the search matches
`(x + y) + y` with `x + (y + y)` by counting both occurrences of y.
For all five operations, the exported proof derives associativity and
commutativity from Lean's bit-vector laws and checks the original grouping.
In [sign.mir](../examples/sign.mir) the two outputs show that double
negation preserves all bits and absolute value ignores a preceding
negation, including for signed zeros and NaN payloads.
[convert.mir](../examples/convert.mir) drops sign and zero extensions before
conversion to binary16. For input `ff`, signed conversion after zero
extension produces 255 (`5bf8`). Direct signed conversion would produce
−1 (`bc00`). The proof instead uses direct unsigned conversion for that output.

If earlier proofs miss on an unguarded single-output rewrite over two `i1` inputs using
`G_ICMP`, `G_AND`, `G_OR` and `G_XOR`, the checker tests all nine pairs
of zero, one and poison. If no counterexample is found, Lean checks
a proof by cases over both inputs.

When the initial proofs miss, the checker searches a finite set of
assignments for a violation. These include signaling NaNs at widths
16, 32 and 64. In [nan.mir](../examples/nan.mir), the model extends binary16
to binary32 and truncates back, and `7c01` becomes `7e01`. LangRef.md also
permits the unchanged value `7c01`. Thus another NaN of the new side is no
counterexample if the old value depends on a conversion of a NaN, and the answer
is `UNKNOWN`. The opposite direction adds the result `7e01`, so it is `REFUTED`.
`gmir diff` has the full set of results ([floats.md](families/floats.md)).
The legacy e-graph verifier considers all NaNs equal. Its result cannot justify
the identity in this profile.

In [products.mir](../examples/products.mir)
both the 13-bit and 64-bit multiplications swap their operands. Lean
proves commutativity including poison and transports equality through
the zero extension. A failed congruence check alone never refutes a rule.
With no inputs,
Lean can reduce every output directly. In [fold.mir](../examples/fold.mir),
adding 255 and 1 produces an eight-bit zero and a carry of one. Shifting
by the word width gives source poison, so the replacement may use a
defined value there. Changing the carry to zero yields a refutation with
the empty input assignment. The same tuple checks a binary64 halfway
value rounded to binary32 and widened back, plus saturating conversions
of positive infinity and NaN. The bitcast names the format of the NaN:
`0x7e00` is a finite number in `bf16`, so a conversion of `i16 0x7e00`
has no verdict.

For a `required` guard the search also asks Lean for a nonzero value
allowed by the mask. For example,
replacing the XOR guard with `pre required(%y, 0xfb)` lets y be `04`.
Every proposed witness must satisfy the entire guard. If these checks
are inconclusive, it tries specializing existing Lean theorems to the
input and result widths. For example, changing every width in the XOR
example to 24 still gives a proof. A theorem can also use one conjunct
or an all-bits `required` mask when Lean proves that the input guard
implies its precondition. Replay checks the recorded theorem
instance directly. The fixed consumer schedules are unchanged.

The command returns
`PROVED`, `REFUTED` or `UNKNOWN` on stdout with exit code 0, unless
[`--strict-ci`](#scope-summary-and-strict-ci) is set. Inspect the
status before consuming any result. Only decisive answers include evidence.
Without a filename, save the canonical JSON encoding of the `certificate`
field (sorted keys, compact separators, ASCII escapes, one trailing newline).
With `--certificate` the CLI writes those bytes directly to a new file and
refuses to overwrite it. `export-lean` prints the typed proposition and,
when decisive, a checked proof of validity or its negation. For `UNKNOWN`
it prints just the definitions.

Replay needs the certificate and a matching build of the checker.
It reconstructs the DAG from the bundled rewrite, checks names, mappings,
versions and source hashes, then reconstructs a proof from data. It never
runs certificate-supplied code or repeats search. A fresh Lean process
checks the specified theorem or assignment, guard and failing output.
The CLI also runs leanchecker on GMIR and RegionCore and audits transitive axioms. The reply
includes the checked axioms, SHA-256 of the original MIR bytes and SHA-256
of the canonical typed DAG. For scalable vectors the statement hash also
includes the scalable factor. Hashes do not authenticate the producer.
Tests can reuse one library check with the [library cache](phase26/library-cache.md).
The [Phase 2.6 record](phase26/acceptance.md) has the regression matrix and the measured results.
The [Phase 2.9 scope](phase29/README.md) freezes the floating-point forms, expected results and references.
`gmir verify` and `gmir replay` never use it. Release checks must run with
`GMIR_TEST_LIBRARY_CACHE` and `GMIR_TEST_LIBRARY_CACHE_REPLAY` unset.

Use `gmir replay proof.gmir --rewrite rewrite.mir` when verifying a
particular file. It rejects a certificate for another rewrite even if
that certificate is valid on its own. This comparison includes whitespace
and line endings. Without `--rewrite`, replay checks the bundled input only.

The [six standalone certificates](../results/9feb67a) use the
[9feb67a checker](https://github.com/lialan/lean-gmir/tree/9feb67a).
From a matching build, check each one against its example.

```sh
for name in xor knownbits mulhi shuffle weak nan; do
  gmir replay "results/9feb67a/$name.gmir" --rewrite "examples/$name.mir"
done
```

All six should return `ACCEPTED`. The first four establish refinements.
The other two return `REFUTED`. The weak guard permits both inputs to
be one, and the floating-point conversion changes `7c01` to `7e01`.
The [earlier certificates](../results/b155276) require the
[b155276 checker](https://github.com/lialan/lean-gmir/tree/b155276).

Malformed input exits 2 (`INVALID_INPUT`) and unsupported operations or
profiles exit 3 (`UNSUPPORTED`). Evidence rejection and tool failures exit 1
with a diagnostic on stderr. Neither authorizes pruning or deployment.

To transfer a checker with its evidence, package the committed source
that produced the certificate. The optional revision argument defaults
to HEAD. Use the same Python and Lean toolchain on the receiving system.

```sh
bash integration/cli-package.sh HEAD > "$work/checker.tar.gz"
(
  cd "$work"
  tar -xzf checker.tar.gz
  cd lean-gmir
  lake build
  .lake/build/bin/gmir replay ../proof.gmir
  .lake/build/bin/gmir replay ../counterexample.gmir
)
```

Run `python3 -S -m unittest discover -s tests -p test_cli.py` after building.
On Linux, `bash integration/cli-audit.sh` tests committed HEAD with Git and
strace. It disables connections, checks process and file access, deletes
the producer checkout and home, and verifies that both archives are
byte-identical. It checks every unpacked file against each certificate
before building and replaying the certificates without the repository or
example inputs.

## Check GlobalISel TableGen rewrites

[Install lean-gmir](install.md) and use a local llvm-project repository.
The C++ backend links LLVM's TableGen library. Once the LLVM commit is
available locally, run the check offline from the lean-gmir root.

```sh
LLVM="$HOME/llvm-project"
rev=a865d225344bf2d36c22aa4dded4e2d2ced9f073
work=$(mktemp -d)
python3 -S bot/review.py --llvm "$LLVM" --rev "$rev" \
  --rule canonicalize_icmp_bool --out "$work" > "$work/report.md"
cat "$work/report.md"
case_name="$work/canonicalize_icmp_bool_sgt"
.lake/build/bin/gmir replay "$case_name.gmir" --rewrite "$case_name.mir"
```

Use `--rule canonicalize_icmp_bool_sgt` for a single rule. Omit `--rev` to
check local edits. With a revision, the tool reads committed TableGen files
using `git archive` and leaves the LLVM working tree unchanged. Use trusted
LLVM sources. To inspect the expanded rules in a working tree without
running proofs, use the native frontend directly.

```sh
gmir extract-combine "$LLVM/llvm/include" canonicalize_icmp_bool
```

The JSON array follows group order. Each entry has a `name` and either
`forward` and `reverse` MIR strings or a `reason` for skipping extraction.

Each member of the selected group supplies its own root, typed operands,
comparison predicate and replacement instructions. The frontend prints
the generated source and target. One `gmir verify` batch checks both
directions and replays each certificate. The output directory retains
both directions as `.mir` and `.gmir` files. Use an empty directory to
avoid collisions. Without `--out`, the tool prints the report and discards the temporary files.
A counterexample, an unknown direction or an unsupported member makes
the group check exit nonzero. The report distinguishes each outcome.

The supported subset is a single scalar `i1` `G_ICMP` with two distinct
input bindings, a predicate equality test, optional recognized legality
checks and a sequence of `G_AND`, `G_OR` and `G_XOR` instructions. The
proof covers all modeled inputs, even when a legality check would prevent
the rewrite. The translation, matcher, target legality and generated
C++ remain outside Lean's proof. Other C++ guards and actions, target
predicates and nested groups are unsupported.

Run the frontend tests with `python3 -S -m unittest tests.test_tablegen`.

## Run the library

Use Linux, Git, Bash, Python 3.13 and elan with the toolchain in
[lean-toolchain](../lean-toolchain). Run commands from the repository root.

```sh
bash integration/generic.sh
PYTHONPATH=integration python3 -S - <<'PY'
from worker import call
cap = call("capabilities", [])
print(cap["profile"], len(cap["checked"]))
PY
```

The script builds with Lake, checks the proof registry and exercises the
worker. It writes `.build/generic.json`. The opcode inventory covers the 283
declarations at the LLVM pin. The scalar DAG currently has executable probes
for 89 of them. A probe checks concrete inputs. Registry entries record
specific proved statements.

[Decode.lean](../GMIR/Decode.lean) validates the DAG. [Main.lean](../Main.lean)
handles length-prefixed JSON. [worker.py](../integration/worker.py) checks
framing and checker identities. [test_worker.py](../tests/test_worker.py) has
examples including corrupted certificates. Before a refutation enters
search feedback or the history database, [Feedback.lean](../integration/Feedback.lean)
reconstructs the assignment from the witness. It proves that the masks
permit the inputs, the guard holds and the named output fails refinement.
The kernel also checks both sides of every reported output, including
poison and unchanged values, against that same assignment. Standalone
certificates use the same observation function. The feedback check runs
again on resume. Registry replay uses
`leanchecker GMIR RegionCore` and a separately interpreted registry. Other supported
statements are reconstructed in fresh Lean processes by
[Batch.lean](../integration/Batch.lean). The axiom allowlist contains
`propext`, `Classical.choice` and `Quot.sound`. The Lean kernel, toolchain,
decoder, translation from the consumer and the correspondence with LLVM
remain part of the trust or review boundary.

[Context.lean](../integration/Context.lean) proves substitution for pure
scalar contexts satisfying `Expr.noWithin`. For unequal addresses,
`within` can return false for a poison bound and true after refining
that bound, so the check excludes this operation at any depth. Under a
valid rule's guard and sound input facts, the proof binds all outputs by
index and width in one environment on each side. Repeated reads share the
same binding. Other reads use a common frame. The new environment discards
analysis facts, so another rewrite must establish its guard afresh. The result
does not cover per-use choices or establish that a compiler edit
preserved the frame. Run `lake env lean integration/Context.lean` after
building to check the proof and its axiom report.

The same file proves `flaggedSource` for an ordered sequence of scalar
definitions whose right-hand sides and final context also satisfy
`Expr.noWithin`. A violated flag can replace its result with poison and has
no other effect. The proof allows any violation test at each definition,
including tests that observe earlier flagged results. A refinement from
the unflagged source therefore still holds for the flagged source with
the same target. A counterexample checks why adding such a flag to the
target is unsafe. This argument excludes immediate UB and does not
justify omitting flags from an instruction reused by the target.

Run `bash integration/reflection.sh` to compare search, LRAT replay
and a direct kernel proof of the same one-bit identity. Both
`bv_decide?` and `bv_check` introduce an extra native axiom on
the pinned toolchain. Kernel reduction of the reflected check stops at
the LRAT parser. Bypassing the parser with the seven clause additions
still stops at `LRAT.Internal.check.go`. The runtime checker accepts the
complete sequence and rejects it without the final empty clause. The
test also corrupts one byte and requires a parse failure. Only the direct
proof passes the axiom policy. These controls run separately from CLI
replay.

[TrustProbe.lean](../tests/TrustProbe.lean) also tests an eight-round CEGAR
limit. Uninterpreted function support proves congruence for an abstract
product under a mask equality. The EPR path accepts a universally
quantified predicate implication over an abstract sort and fails for
the corresponding `BitVec 8` example. Both successful tactic probes
depend on native computation. Neither authorizes a choice reduction.

## Reproduce the consumer checks

The numbered patches in [integration](../integration) apply to
[gisel-egraph-synth at a7472983d](https://github.com/lialan/gisel-egraph-synth/tree/a7472983dd51748e8c1a8669f1335991f7c5cd4b).
Setup needs read access over SSH or a local Git repository containing that
commit. It creates a detached checkout in `.consumer` and checks its patched
tree. Rerunning setup upgrades a checkout that matches an earlier prefix
of the patch series. The script refuses to update modified consumer sources.
Use `--check` to compare against the entire series without applying changes.

```sh
bash integration/setup.sh
# Alternatively, pass the local repository path as the first argument.
bash integration/setup.sh --check
bash integration/check.sh --core
```

The research runner uses Python's standard library with site packages
disabled and rejects a visible Z3 executable. Keep the optional oracle
environment off PATH. The core run rebuilds the inventory and exercises
both recheck and emission paths without compiling LLVM.

| Pinned population | Checked scalar mappings |
| --- | --- |
| 128 ordinary rules | 557 selected clauses, 38 unselected clauses, 555 DNFs |
| Ordinary target groups | 31 base IDs, 149 DNFs, 4 additional commuted XOR checks |
| Joint catalog | 21 rules, 42 mappings |
| Joint candidates | 177 records, 318 mappings including 49 registry hits and 269 reconstructed proofs |

For the first seven logic rules, the core run also writes 29 concrete
theorems to `.build/Logic.lean`. The index proposed by the worker must
supply a proof of the exact statement decoded from the consumer. Each
row in `.build/logic.json` records the rule ID, width map, DAG, theorem
and transitive axioms. The proofs reference the shared catalog, so their
axiom sets include its dependencies. Run `lake env lean .build/Logic.lean`
to check the file independently, or `python3 -S integration/logic_audit.py --check`
to reconstruct both files and check their contents.

The [saved theorems](../results/b155276/Logic.lean) and
[axiom report](../results/b155276/logic.json) cover those 29 mappings at
[b155276](https://github.com/lialan/lean-gmir/tree/b155276). To check
the theorems without a consumer checkout or LLVM, run the following
commands after `lake build`. The output pairs each zero-based theorem
index with its transitive axioms. The import step above is still needed
to check correspondence to the consumer rules.

```sh
lake env leanchecker GMIR RegionCore
lake env lean results/b155276/Logic.lean
```

Re-running `python3 -S integration/candidates.py` resumes completed batches
from `.build/history.sqlite3`. A fresh Lean process still checks each batch.
The first run saves a batch only after two matching proofs. Use
`python3 -S integration/candidates.py --check` to ignore the database and
compare a full replay against the saved report.

These populations overlap. The target groups contain 34 variants and 99
matcher records. The inventory marks 24 selected clause maps and 24 DNF
maps with infeasible guards. They contribute no evidence of a possible firing.

To measure cache reuse run the two commands below. The verifier uses
a new temporary database, checks the certificates again and reconstructs
the fixed schedule, cache counts and observed ranges. A timeout
or an incomplete pair invalidates the report.

```sh
python3 -S integration/history_timing.py
python3 -S integration/history_timing.py --check
```

The measured workload has 1,197 requests, including three refutations.
Deduplication leaves 632 queries. Both arms start after the registry audit
and replay all 632 results in fresh workers. An empty cache also requires
verification. This comparison excludes the separate candidate snapshot.

For seven rules the replacement computes an integer constant.
[recipe_emit.py](../integration/recipe_emit.py) checks the generated APInt
expression and ordered shift bounds for all 38 selected mappings. Lean
proves the value for arbitrary defined constant bindings satisfying those
bounds. This checks the expression against a model of APInt. The C++
implementation and the actual binding of registers remain review boundaries.

[FactImplication.lean](../integration/FactImplication.lean) checks implication
over consistent known bits, definedness and FP analysis facts.
The Lean search splits positive formulas into consistent extensions. The
adapter supports all 595 clause maps, including integer precision, FP class
masks and integrality. It also handles the consumer's eight integer range
predicates on binary16, binary32 and binary64 bounds.
The six floating literals and exact inverse predicate require complete
known bits, including the sign. Positive and negative zero are distinct.
An exact inverse requires a zero fraction and an exponent field from
1 through twice the bias minus 1. The separate `nofpe` predicate
requires bit 3 of the four-bit environment to be known one. None of
these predicates implies a separate definedness fact.
The legacy implication check incorrectly used properties
of actual values for these FP facts. A finite integer need not have a reported
finite class mask. Patch 10 separates the two queries. Of 595 guards, 24 are
infeasible. Removing one atom at a time produces 567 queries. In 24 the
remaining facts still imply the guard. The other 543 yield counterexamples
checked against the consumer predicates. The rewrite itself might still be
valid. The optional oracle checks each verdict.

[synthesis.py](../integration/synthesis.py) replays 139 selected and
unselected catalog clauses from 128 ordinary rules. Each of the 595
width maps needs a proof for its exact guarded statement. The results
index compares feasibility with the independent implication check.
This measures replay coverage. Guard learning from executions was removed.

Patch 11 checks both consumer guard filters over the entire proved width
domain. For example, a zero sign bit implies an unsigned value below eight
at width four. At width eight it permits 127. The filters retain a guard
when a replacement lacks a schedule or an implication is inconclusive.
Run `python3 -S integration/dominance.py` to replay the 86 distinct
comparisons across the nine multi-clause rules. Patch 12 also rederives
all 27 rule substitutions from 225 distinct fact queries. It requires one
operand alignment to cover all widths and clauses of the replaced rule.
A substitute that requires a single use cannot displace a rule that allows
shared uses. This comparison uses generic costs and leaves target eligibility
and profitability to separate checks.

[vectors.py](../integration/vectors.py) uses the pinned consumer's lane
expansion for stable integer inputs. It independently checks each scalar
input binding, the operands of each lane operation and the left-to-right
order of reductions. It also checks lane order for builds, concatenation,
constant extractions, insertions and shuffles. For 54 integer opcodes,
including shifts, comparisons, saturating arithmetic and casts, the tests
compare a two-lane instruction with a build from two scalar instructions.
They prove tuple refinement and check both a defined and a poison lane.
The adapter checks the exact comparison predicate and in-register width.
For `G_BUILD_VECTOR_TRUNC` it checks a separate truncation of each operand.
Selects take a shared i1 condition or one
i1 per lane. The nine integer reductions require a result as wide as one
lane. This excludes the unspecified high bits of wider results. Each proof
checks one tuple of up to 64 scalar outputs and sixteen scalar inputs.

For signed and unsigned add, subtract and multiply with overflow,
`lower_pairs` flattens live-outs in result order and then in lane order.
Each lane shares one instruction between its wrapped result and i1 flag.
Tests prove six two-lane examples and replay a counterexample that leaves
the sums unchanged and swaps the two carry bits.

Signed and unsigned division and remainder in this adapter still use
the scalar literal restrictions above. The adapter checks every divisor before extracting
a subset of lanes. A trap in a discarded lane rejects the whole query.
Two-lane proofs relate separate division and remainder to both slots
of one `G_SDIVREM` or `G_UDIVREM` per lane.
For little-endian targets, `G_BITCAST:r` can join whole lanes or split
them into equal parts. `G_UNMERGE_VALUES` can select an equal part of a
lane, a whole lane, a packed group or a subvector. The adapter checks
the lane order and result index and shares the scalar split across slots. Packing a poison lane poisons the entire
packed word. Splitting it again can lose a defined neighbor, so the
round trip refines to the original vector in only one direction.

For `G_VECTOR_COMPRESS`, a vector of i1 masks selects elements in their
original order. Unfilled output slots retain the corresponding passthrough
lane. The adapter checks the consumer's select tree against a backwards
scan. Tests prove equivalence to a shuffle for all 60 constant masks
across two to five lanes and replay a poison-mask counterexample.

Dynamic insert and extract accept index types whose whole range fits
the vector. If some lanes are unreachable, insertion requires a defined
input index because the consumer leaves those lanes untouched even for
poison. Extraction reads only the reachable prefix. Wider indices can
use a literal AND mask below the lane count, zero extension of a narrow
index or unsigned remainder by a positive literal up to the lane count.
[VectorIndex.lean](../integration/VectorIndex.lean) proves the bounds,
the unchanged lanes for a defined narrow index and the elimination of
unreachable fallbacks. The adapter checks the consumer's select chains
before dropping the fallback. Tests include i1 and i2 indices and 32-
and 64-bit remainders for three, five and seven lanes. For two
lanes, Lean also proves that reading back at the same
index refines to the inserted value. Unproved index bounds and undefined
shuffle entries are rejected.

For one fixed schedule, `vectors.synthesize` checks the unconditional
statement and the definedness guards for registers newly read by an
output lane. Each guard covers the register's lanes in the 16-input
budget. Only a kernel proof on the lowered statement admits a guard.
Witness replay is separate from this search.
Run the focused tests with
`python3 -S -m unittest discover -s tests -p test_vectors.py` after setup.

[siblings.py](../integration/siblings.py) checks unconditional integer proposals
from the consumer's sibling representation. Pass one replacement per sibling.
A retained sibling uses `None` and appears on both sides of the ordered tuple.
Every requested width map must cover the entire pattern. The adapter shares
the two result slots of a single `G_UADDO` or `G_USUBO` instruction. It checks
the proposed tuple under stable inputs. It does not discover sibling groups
or establish that a machine instruction has no other users.
Run `python3 -S -m unittest discover -s tests -p test_siblings.py` after setup.

[borrow.py](../integration/borrow.py) runs the compiler extractor and the
consumer's sibling discovery on [borrow.mir](../tests/mir/borrow.mir). It
checks both roots against their raw records, including the ordered frozen
inputs, integer types, flags and use counts. At inputs 0 and 2³¹, adding
and subtracting produce the same low word. Only subtraction sets the
unsigned overflow flag. The worker replays this counterexample to
`G_UADDO`, then Lean proves both outputs of `G_USUBO` for all i32 inputs.
This fixed regression ends before applying a rewrite.

For [vector-borrow.mir](../tests/mir/vector-borrow.mir) the consumer lifts
the pair to scalar i16 patterns. The checker recovers two lanes from the
raw records. It extracts each proposed instruction in a separate MIR file
and checks that slots 0 and 1 share a definition. Lean checks both differences,
both borrow bits and both zero extensions together. With inputs
`[0,0]` and `[0,32768]`, only the second lane's flag and its extension
distinguish addition from subtraction. The two candidate files are
constructed by the test. They do not demonstrate a compiler firing.

## Reproduce the compiler experiments

Install CMake, Ninja, clang, lld and LLVM build prerequisites. Either export
`LLVM_BUILD_DIR` for an existing build with its Git source tree at
[37a1706d0](https://github.com/llvm/llvm-project/tree/37a1706d0eac1774701a0a44d9fb4fa542f56fde)
or build the pinned submodule first.

```sh
git -C .consumer submodule update --init --depth 1 third_party/llvm-project
export LLVM_BUILD_DIR="$PWD/.consumer/build/llvm"
bash .consumer/scripts/build-llvm.sh
bash integration/build.sh
bash integration/check.sh
```

For a Linux file and process trace, run `bash integration/audit.sh` in place
of the final command with `strace` installed. The full run includes the core
checks, extraction and search, regeneration, plugin builds, 18 MIR instances,
negative controls, fold and intrinsic regressions, offline e-graph proofs and
paired code generation. Use a separate checkout for concurrent runs.

[Intrinsic.lean](../integration/Intrinsic.lean) relates the gfx1100 adapter
to the generic Lean operations for defined inputs. It checks 24-bit
multiplication, signed and unsigned field extraction with masked controls,
floating classification and conversion of the low signed nibble to
binary32 scaled by 1/16. The scaling step raises no exception.
The paired `frexp` proof checks mantissa and exponent against the exact
magnitude in least-subnormal units for binary16, binary32 and binary64.
It covers signed zero, infinities, NaN quieting and exponent storage.
Run `lake env lean integration/Intrinsic.lean` after building.

The opcode and intrinsic input generators and their collection commands
were removed. The adapters check explicit regression literals only.
Historical compiler comparisons remain in the saved reports.

[choices.py](../integration/choices.py) keeps the original unfrozen MIR
for the extraction regression. It also generates four controls with
`G_FREEZE` on the byte input and requires the compiler's definedness fact.
For an outside use it checks that both roots read the same `G_ANYEXT`.
Under the stable shared model, [Choices.lean](../GMIR/Choices.lean) proves
that preserving the full extended value permits the XOR rewrite exactly
when the high byte is 18. The BSWAP rewrite requires that byte to equal
the input. The checks quantify over both bytes.
These are conditional proofs. The unfrozen records lack the definedness
fact and the compiler's sharing policy remains outside the proof.

[test_readback.py](../tests/test_readback.py) runs MachineVerifier and
the corpus extractor on two fixed vector inputs for AMDGPU and AArch64.
It checks the frozen inputs, literal mask and register identities across
three separate records. The insert and extract must read the same index.
Lean proves and replays the readback for both targets with arbitrary
32-bit lane values. This check stops before rewriting MIR.

The pilot checks 13 extracted windows. XOR guard weakening uses
a known-bits implication query. For the joint rewrite, split the input
into bits inside and outside the mask. Subtraction of the masked part
leaves exactly the outside part. A nonzero bit in each part distinguishes
the incorrect operators and output orders. Replay checks each certificate.

The offline e-graph check covers 485 of 578 entries.
[EGraphLaws.lean](../integration/EGraphLaws.lean) proves 29 rules for
arbitrary widths. Truncating an ANYEXT to the original width or less
discards every possible fill. Removing FREEZE requires a defined stable
input. The two bitfield rules require a nonempty field inside the operand.
Lean proves the computed shift amounts are in range and checks the sign
bit or low mask. Six carryless multiplication rules cover commutation of
all three product slices, low-product association and factoring over XOR.
The proof rewrites the executable product as an XOR of shifted terms.
It shows why truncating an intermediate product preserves the low bits
of the final result.

Fourteen division and remainder rules cover zero dividends, equal
operands, signed division or remainder by −1 and selection of the
divisor. The equations require defined operands and exclude division by
zero and signed minimum divided by −1. Both literal branches of the
select must be safe. Its condition may be poison. These side conditions
are separate from the CLI guards for narrowing.

Four fixed-point multiplication rules preserve the value and the
overflow domain under operand exchange. Lean uses the offline verifier's
double-width product and signed or unsigned right shift at every legal
scale. It checks clamping for saturating operations and excludes overflow
otherwise. The dump prints scale zero. The compiler leaves rounding
unspecified, so the model does not authorize constant folding.

The checker matches the exact rule text and records
the theorem names, transitive axioms and source digest. These proofs
do not verify that the compiler supplies the right constants or facts.

[EGraphEffects.lean](../integration/EGraphEffects.lean) covers seven rules
under restricted conditions. Inverting an i1 branch must exchange both
successors and preserve immediate UB for poison. Six pointer rules use
flat integral addresses with equal pointer and integer widths. Addition
and masking preserve the base tag. Reconstructing a pointer from its
address is exact if and only if the original provenance is recovered.
The checker records this requirement separately. It does not establish
provenance recovery, memory safety or validity of a CFG edit in LLVM.

[EGraphExtension.lean](../integration/EGraphExtension.lean) proves seven
conditional rules for conversions after floating-point extension. The
intermediate conversion must preserve sign, NaN and infinity classification,
the exact finite magnitude and the quieted NaN payload where applicable.
Under those conditions the final resize or integer conversion, including
saturating conversion, can omit the intermediate format. The kernel checks
the condition on nine binary16 inputs widened to binary32 and binary64
and nine binary32 inputs widened to binary64. This does not establish
the condition for every input or justify dropping a conversion back to
the original bit pattern.

[EGraphCasts.lean](../integration/EGraphCasts.lean) checks 12 conversions
for every signed and unsigned byte, including poison. Both binary16
and binary32 represent these integers exactly. The kernel checks that
conversion through the other format gives the same bits. Saturating
conversions via binary16 return the original byte, extend it to 16 bits
or clamp it to four bits according to the signedness of each operation.
The checker compares the exported typed statements with the expected
DAGs. These results cover only the specified width combinations.

[EGraphRoundTrip.lean](../integration/EGraphRoundTrip.lean) checks the
12 non-saturating conversions from every signed or unsigned byte through
binary16 to a signed or unsigned 4-, 8- or 16-bit result. The forward
rewrite is valid for all 12. Zero is a defined witness for each.
Only five are reversible. For the other seven, input `0x80` makes the
conversion back to an integer poison, while the direct integer result
is defined. The index records these reverse counterexamples separately.
This proof uses the non-strict fold model. It does not enable an
unconditional e-class merge or change the scalar worker's supported types.

The other 418 entries have 11,004 fixed-width directional proofs.
The four `DIVREM` projections account for 252 of these. Each projection
preserves the other slot as a live-out. The proofs quantify
over the dividend and use every admitted divisor at widths one through
three, then selected safe constants at larger widths. They do not cover
variable divisors. A further 252 directions distribute division and
remainder over a selected dividend for the same divisors. Both arms
are symbolic. These proofs cover the algebra behind the computed
operands, leaving the compiler's actual constants to be checked at use.
Another 126 directions check that subtracting the product of the quotient
and the divisor from the dividend gives the remainder. Signed division
rounds toward zero. The same literal restrictions apply.
Three integer-to-float rules account for 378 directions.
Lean checks all 21 widening integer width pairs with binary16, binary32
and binary64 results. Signed conversion after zero extension must use
unsigned conversion when dropping the extension. Another 42 directions
cover unsigned saturating addition associativity, the high product with one and carry detection
by unsigned comparison. The carry proof preserves the wrapped sum too.
Reversing the high product rule requires a defined operand. Three population
count rules add 274 directions. Zero extension, byte swapping and bit
reversal preserve the count. The result width must represent every
possible count, including the full intermediate width after extension.
Two further entries have unsatisfiable hooks. The compiler folds
`icmp-eq-range` and `icmp-ne-range` only when the exact comparison region
is empty or full. For every positive width, the constant itself and its
bitwise complement give opposite answers. The results index lists these
two proofs of unreachability separately from the 485 rewrites, one
refuted rule and 90 constant folding hooks.

[fold_hooks.py](../integration/fold_hooks.py) enumerates 1,950 combinations
of operand widths, result tuples and immediates for those 90 hooks.
The legacy verifier defines the proposed constant by evaluating the
left side. For each of 1,362 combinations the Lean evaluator proposes
one concrete result tuple. The kernel then proves defined equality
for all 1,619 slots. Every hook has at least one such witness.
This checks applicability on those inputs. The separate MIR tests
below inspect actual C++ results.

The other 588 combinations have different bit-field index widths.
The pinned LLVM `GenericOpcodes.td` assigns both operands to `type1`.
The index records these under `excludedFoldTypes.invalidLLVM`.
The optional [oracle comparison](../integration/fold_oracle.py) checks
the full enumeration and compares values for 1,467 projections.
The older verifier tests at most four slots per instruction, so it
omits 152 slots across eight splits.

For `fptrunc-of-fpext-same`, the checker binds the exact rule text to
six refutations under bitwise observation. It checks both directions of
binary16 through binary32 or binary64 and binary32 through binary64.
The kernel replays the three signaling NaN witnesses and observes a
changed quiet bit each time. This excludes the unconditional rule from
this profile. It makes no claim about a compiler context that permits
different NaN results.

[materialize.py](../integration/materialize.py) compares two Add3 functions
before the pass, in the extracted graph and after materialization.
Each live-in read has its own symbolic value. The checker pairs the nth
read of a register in each graph by traversing operands from the root,
visiting a shared definition once. It rejects changed read counts and
records the bindings in `mir/add3.json`. Lean checks all six directed
comparisons in one tuple per function. This checks a particular coupling
for these captures. It does not justify arbitrary reuse of undef values.

The region tests have separate counts.
[fold_regions.py](../integration/fold_regions.py) runs 104 AMDGPU MIR regions
through MachineVerifier and the e-graph pass. They cover all ten integer
comparison predicates feeding select, four merge and extract offsets,
and both slots of an unmerge feeding subtraction. For signed and unsigned
addition, subtraction and multiplication the tests also check the value,
overflow bit and its zero extension with and without overflow. In one
addition both return registers share the same constant. Eight further cases
toggle the incoming carry or borrow at the overflow boundary for signed
and unsigned addition and subtraction. Equal operands in the unsigned
subtraction have separate MIR registers and share an e-class.
The remaining 68 cases include scalar arithmetic, floating conversions,
bit fields, and three- and four-way merges. The checker matches
the exported operands to the input MIR and each extracted constant
to the corresponding return register. Lean checks both directions
for the entire tuple of intermediate and final results on these constants.
[EGraphFold.lean](../integration/EGraphFold.lean) proves that each closed
expression is independent of the input environment. For all 163 result
slots across the 104 regions, the kernel requires the two expressions
to evaluate to the same defined value. A poison result on either side
fails the check, even when both sides are poison.
The checker matches all 90 fold patterns in the compiler dump against
the fixtures, including literal order and both poison annotations.
For each region it checks the reported fold name and event count against
the first operation on constants and its number of results.
The results index records the compiler's actual fold events separately.
It observes 86 of 90 distinct `fold-*` names. Comparisons with `ult`,
`ule`, `slt` and `sle` trigger the swapped predicate rules, leaving the
four corresponding names unobserved. These fixtures do not establish
universal folding laws or add to the 485 offline entries.

Before timing, the runner replays the 18 instances and binds their digest
to the measurements. For each compilation, a separate untimed run dumps the complete
machine function before and after each synth pass. The runner compares
the emitted assembly and matcher logs between the runs. It checks the
dump against the pinned pre-state and the expected change to all uses.
The two negative controls must stay unchanged. The report separates
ordinary guard passes, joint application messages and observed changes.
The results index requires identical code, register counts, scratch space
and traces across all five repetitions for each arm and fixture. Its
`codegenVsOff` field reports the enabled arms separately. Each entry
gives changes in instruction count, bytes, registers and scratch space
plus the mean difference in compiler wall time and the observed range. These checks apply only to the four code generation fixtures.
The timings include process startup and exclude the separate trace run.
They do not measure execution of the generated code.

[Pilot.lean](../integration/Pilot.lean) proves the XOR replacement for both
operand orders when retained reads have the same sharing on both sides.
The proof keeps one assignment for all observers, including aliases.
The [two-use fixtures](../tests/mir/xor.shared.mir) check both returned registers
and the extractor's use count. A shared source XOR cannot produce two
different defined observations of the same result. Lean checks this
counterexample to treating the replacement reads as independent. Two
further cases keep a third register observing the original `G_FREEZE`.
Both operand orders must use that same freeze for all three returns.
MachineVerifier accepts a second freeze for one return. The independent
checker rejects it and Lean proves that the resulting pair can differ
on poison input. These checks cover 18 pilot applications in total.
[XorSharing.lean](../integration/XorSharing.lean) proves a necessary and
sufficient condition in the independent choice model for any positive
width. Every pair of reads sharing a source choice must still share a
target choice. Several independent choices may become one. The pilot
traces the three returns back through both XOR orientations to the
freeze definitions. Lean checks the resulting site pairs for the
captured edits and the mutations. The instance report records the
hashes of both Lean files and the ordered freeze sites for each accepted
and rejected edit. Replay reconstructs the sites from the MIR before
comparing them to the report. This result assumes the same read
function at each corresponding use and a sound known-zero mask.
Whether the compiler preserves sharing in general remains open.
The joint fixtures check all four 32-bit return registers after splitting
the two 64-bit results in the original user order. The UADDO fixture
checks the sum and zero-extended carry together.

The following commands recheck saved evidence in the same build.

```sh
python3 -S integration/fact_implication.py --check
python3 -S integration/synthesis.py --check
python3 -S integration/results.py --check
python3 -S integration/clients.py --check
python3 -S integration/ledger.py --check
```

| Local artifact under `.build/` | Contents |
| --- | --- |
| `inventory.json`, `candidate-proofs.json`, `trust.log` | Width maps, proof tiers and axiom reports |
| `archive.json`, `archive-proofs.json` | Historical overlap, independent scalar replay and per-map results |
| `guards.json` | Clause and width identities, implication queries and counterexamples |
| `synthesis.json` | Catalog guard proofs and feasibility by width |
| `discovery.json`, `parallel.json`, `history.sqlite3` | Recovered pilot rules, counterexamples, serial and parallel replay |
| `pilot.json`, `mir/instances.json`, `mir/add3.json` | Generated build, captures and a checked e-graph materialization |
| `mir/borrow.json`, `mir/vector-borrow.json` | Extracted sibling records, tuple proof and replayable counterexample |
| `mir/fold-regions.json` | Before and after hashes, exported constants and 104 tuple proofs |
| `codegen/measurements.json` | Per-case compiler arms, elapsed times and output identities |
| `results.json`, `clients.json`, `ledger.json` | Evidence index, solver import paths and opcode references |

The separate historical archive has 1,187 records and 2,366 maps. Only 30
maps still have their original query file. Import rebuilds each match plan
and derives its width domain. Four rules exclude six specializations
because a fixed `G_SEXT_INREG` immediate must be below the new result
width. A shared freeze stops guard propagation while its operand remains
part of the retention check.

The report separates two counts for the same maps. Matching against the
current registry and candidate set accounts for 74 registry matches and
269 candidate proofs, leaving 2,021 unproved and two unsupported.
At ecfe343, independent scalar replay reconstructs 1,848 distinct proofs
covering 2,200 maps. With the same 74 registry matches, 92 maps remain
unproved across 74 rules and 82 distinct statements. Filter the archive
report's `obligations` by `coverage == "unproved"` to find each rule ID,
width substitution and hashes of the record and statement. A missed proof
leaves validity open.

The results index checks every mapping against both the catalog overlap
and the published ecfe343 archive. Losing a proof fails this check even if
a different mapping gains one. The archive runner sends known candidates
and previously proved statements straight to Lean for strict reconstruction.
It uses the published list on every run and the local report as well on
recheck. These lists only select statements from the rebuilt archive.
The bounded search still runs on every remaining statement.

The first command below checkpoints successful batches in
`.build/history.sqlite3` after two strict reconstructions. On restart,
the probe runs again, including on inconclusive statements. An identical
batch with the same checker still requires one fresh strict reconstruction.
The second command ignores the database and checks each successful batch
twice against the saved report.

Two reconstructed
maps share the same proof for a suffix after a retained `G_FREEZE` prefix.
For these rows `retainedOutput: 0` identifies the unchanged first output.
The suffix proof quantifies over one arbitrary i1 value, including poison,
bound to this output on both sides. Independent choices at different reads
can refute the rewrite. The archive has no deployment authority.

The importer can drop known poison flags from dying source instructions
when neither the flagged value nor its users survive in the target.
[Context.lean](../integration/Context.lean) proves this direction for pure
definitions without `within` whose flag can only change the result to
poison. The importer checks the saved actions and follows actual data
dependencies. The classification of each LLVM flag remains an adapter
assumption.

```sh
python3 -S integration/archive_replay.py
python3 -S integration/archive_replay.py --check
```

## Optional comparisons

Run `bash integration/veir.sh` to build the pinned VeIR integer bridge in
isolation. The core library uses Lean BitVec. The script checks the Lean,
VeIR and Coinductive revisions and rejects extra axioms in the XOR and
refinement bridge proofs. It records and checks the sorted transitive
module names in `.build/core.modules` and `.build/veir.modules`.
Importing `GMIR.Scalar` alone loads 1,183 modules. Adding
`Veir.Data.LLVM.Int.Bitblast` brings the total to 2,489, including
`Int.Basic`, `BVNormalizeSimp` and `BVDecide`. The other additional
modules belong to the Lean toolchain. The VeIR build resolves ExArray
and lean-ctrees in its own checkout and Coinductive at `a63e4d190`.
None of those three packages enters this import closure.
The pinned license files identify Lean and Coinductive as Apache 2.0
and VeIR as Apache 2.0 with LLVM exceptions. The optional bridge keeps
these extra imports out of the standalone checker.

For the legacy differential
tests use a separate environment after building the plugin.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r integration/requirements.txt
(
  source .venv/bin/activate
  bash integration/oracle.sh
  bash integration/consumer-tests.sh  # profile and emission consistency only
)
```

Patch 15 gates the legacy solver behind `GIRS_DIFFERENTIAL=1`. The
optional test scripts set it for their own processes. The catalog timing
driver enables it only for the oracle subprocess. The Lean runner clears it.
Without the opt-in, legacy calls fail before importing Z3, even when it
is installed. Outside tests the patched consumer has two direct importers
(the lazy oracle and the legacy e-graph verifier) and 50 indirect importers,
including 14 modules that use the lazy oracle. The results index checks the source
hashes, import paths and 18 client roles again against the consumer.
Its `solverSurface` field records indirect paths and outstanding work
by role. Static paths include functions the research runner never calls.
The Lean pilot checks a restricted search, selected
MIR applications and a subset of the offline e-graph. General choices, flags,
FP and vector queries, dynamic applications and the full mining campaigns
remain unqualified. The AArch64 historical comparison uses external inputs
listed in [mibench.json](../integration/mibench.json). Run
`python3 -S integration/mibench.py /path/to/corpus` with the three family
splits present. Performance limits are provisional. A successful research
run does not authorize a production switch.

### Fixed timing order

The generated-input evaluator benchmark and its tests were removed.
The remaining drivers use the following order in each repetition.

| Driver | Order |
| --- | --- |
| `paired.py` | Z3, Lean batch, then Lean singleton for multiple requests |
| `catalog_timing.py`, `compare.py` | Oracle, Lean |
| `codegen.py`, `mibench.py` | Off, historical, pilot. MiBench sorts the files by name |
| `freeze.py` | Patched, original |
| `parallel.py` | Sorted window keys, one worker then the configured worker count |
| `history_timing.py` | One worker then the configured count. Empty then verified database for each |

Ranges describe the observed differences. The catalog margin check includes
both the per-pair values and the aggregate estimate.

### Historical measured limits

The [cold catalog run](../results/b155276/catalog-timing.json) and
[checked comparison](../results/b155276/checked-comparison.json) use
[b155276](https://github.com/lialan/lean-gmir/tree/b155276).
The [earlier run](../results/9e5b415) predates patch 13, which requires all
requested schedules outside discovery. Both ordinary runs checked singleton
schedules. Each historical row covers five cold process pairs. Times include
initialization, the Lean kernel audit and proof replay on the Lean side.
The last column reproduces the historical interval for the mean wall-time
difference in seconds. Current runs report the observed range. Negative
differences favor Lean.

| Workload | Obligations | Z3 mean (s) | Lean mean (s) | Lean minus Z3 (s) |
| --- | ---: | ---: | ---: | ---: |
| Ordinary | 1,150 | 18.00 | 9.20 | −9.08 to −8.51 |
| Joint | 42 | 0.76 | 8.51 | 7.68 to 7.84 |
| Candidates | 318 | 5.18 | 22.92 | 17.30 to 18.28 |

The joint and candidate groups missed the provisional throughput and
latency limits. All three groups exceeded the peak process RSS limit.
Peak process RSS ranged from 2,128 to 2,170 MiB for Lean across the
three groups and was 153 MiB for the oracle. Registry initialization
and checking took 8.30 seconds on average for the joint group. Five pairs
give little information about tail latency. Other verification jobs ran
on this machine during the measurement. These measurements cannot establish
campaign throughput.

The ordinary group has 1,152 branches across 1,150 obligations.
In the raw timings, `certificateBytes` counts serialized registry replies.
For candidates this covers 49 mappings. The other 269 required kernel
reconstruction, recorded separately under `kernelProofs` and `proofDigest`.

For the [earlier AArch64 pilot](../results/9e5b415/mibench-results.json), 33 files across three splits produced 165 triples
of pass-off, historical and shift-only runs. Both enabled arms preserved
instruction count, code bytes and fallback behavior on each file.
All three arms fell back for `bmh_init` and `bmhi_init` in the validation split.
The observed shift in `bstr_i.ll` produced no measured code size saving.
The external MiBench split is separate from the unqualified release
portfolio. The measurements cover compilation only.

To collect new measurements after the consumer checks, use the optional
oracle environment for the timing producer. Keep the same Lean thread
count for the independent check. Use the same corpus for both MiBench
commands.

```sh
export LEAN_NUM_THREADS=2
.venv/bin/python integration/catalog_timing.py
python3 -S integration/compare.py
python3 -S integration/mibench.py /path/to/corpus
python3 -S integration/mibench.py /path/to/corpus --check
```

The raw files record machine-specific timings and binary identities.
Keep them separate from new local runs in `.build/`. The comparison
reconstructs proof identities and checks the measurements for consistency.
It cannot authenticate the timer or replace a new run.
