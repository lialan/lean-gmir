# lean-gmir reference

This page describes the syntax and the output of each `gmir` command. Start
with the [quick start](../README.md#quick-start). Run all commands from the
repository root.

- [Supported inputs, verdicts and assumptions](supported.md)
- [Status of each generic opcode](opcode-matrix.md)
- [Rewrite files](#standalone-mir-syntax), [scalar operations](#scalar-operations-and-limits),
  [fixed vectors](#fixed-integer-vectors), [scalable vectors](#scalable-integer-and-pointer-vectors)
  and [legalizer rewrites](#check-a-legalizer-rewrite)
- [Comparison of MIR files](#compare-two-llvm-mir-snapshots), [compiler
  passes](#check-one-compiler-pass), [two compilers](#compare-a-single-mir-combiner-pass)
  and [LLVM PRs](#live-llvm-prs) with a [PR reply template](#pr-reply-template)
- [MIR dump analysis](#mir-dump-analysis), [results and replay](#results-and-replay)
  and [TableGen rewrites](#check-globalisel-tablegen-rewrites)
- [Instruction families](families.md)
- [Research tools and historical results](#research-tools-and-historical-results)

## Scope

`gmir` checks rewrites of LLVM GlobalISel generic machine IR (GMIR). The
executable starts a C++ driver that reads MIR with the LLVM libraries. The
driver writes a Lean 4 statement for each comparison, and Lean checks the
proof or the counterexample. The Lean library imports as `GMIR`.

The commands need the C++ backend, which links a pinned and patched LLVM. The
[installation guide](install.md) builds it. The Lean library alone needs no LLVM.

[What lean-gmir supports](supported.md) states the exact meaning of each
verdict, the trusted parts and the assumptions.

## Verify a rewrite

After the installation, set the search path and run some examples.

```sh
export PATH="$PWD/.lake/build/bin:$PATH"
gmir verify examples/xor.mir
gmir check examples/xor.mir
gmir eval examples/xor.mir --inputs examples/inputs.json
gmir prove examples/carry.mir
work=$(mktemp -d)
gmir prove examples/xor.mir --certificate "$work/proof.gmir"
gmir replay "$work/proof.gmir" --rewrite examples/xor.mir
gmir prove examples/weak.mir --certificate "$work/counterexample.gmir"
gmir replay "$work/counterexample.gmir"
gmir export-lean examples/xor.mir > "$work/Export.lean"
lake env lean "$work/Export.lean"
```

The evaluation reports a true guard and the pair `["11","11"]`. For the weaker
guard, setting both inputs to one with all bits known gives `["00","01"]`. One
admissible counterexample refutes the rewrite.

| Command | Result |
| --- | --- |
| `gmir check FILE` | Reads the rewrite and prints its expression graph. It makes no proof. |
| `gmir eval FILE --inputs JSON` | Calculates both sides for one set of inputs. |
| `gmir prove FILE` | Searches for a proof or a counterexample and prints the evidence. |
| `gmir export-lean FILE` | Prints the Lean proof or counterexample as a file for `lean`. |
| `gmir verify FILE...` | Does `prove` for each file and writes a directory with a report and all evidence. |

`prove` and `verify` check that the target refines the source. Add `--equiv` to
check both directions with the same `pre` facts. Add `--explain` to see the
attempts that failed.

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
each side. One file contains one rewrite. This form does not read full LLVM MIR
YAML, physical registers, implicit operands, memory instructions
or control flow. To check a full MIR file, use
[`gmir diff`](#compare-two-llvm-mir-snapshots).

The header can have a `target` line, then an `inputs` line, then `pre` lines. All
of them are optional. There are no other header lines, except in the [closed
legalizer patterns](#check-a-legalizer-rewrite).

- Omit `inputs` to infer live-ins in first-use order on the source side.
  Type the first use of each external register, as in
  `%r:_(i8) = G_XOR %9(i8), %2(i8)`. A target or `pre` cannot add inputs.
  Alternatively, declare all shared inputs once in binding order.
  Each side has its own definitions, which must precede their uses.
  Each instruction must contribute to a returned value.
- Scalar types are `iN`, `sN`, `f16`, `bf16`, `f32` and `f64`. `N` is from 1
  to 256. In a rewrite with `G_FREEZE`, `N` can be up to 1024. `f128` is not
  supported. `G_BITCAST` must change the type, and `COPY` must keep the width.
- An operation on a 16-bit floating-point value needs the type `f16`. The types `i16` and
  `s16` do not tell the tool if the value is `f16` or `bf16`. `bf16` works only
  in a copy, a bitcast and some [conversion patterns](#check-a-legalizer-rewrite).
- Write a literal inline as `i8 -3`, `i8 253` or `i8 0xfd`. All three
  encode the same bits. You can also copy `%k:_(i8) = G_CONSTANT i8 -3`
  and use `%k` on that side.
- Give each result its own register, as in [carry.mir](../examples/carry.mir).
  Lean checks all corresponding `ret` positions together under one input
  environment. If you exchange only the target returns in the example above,
  the result is a counterexample.
- Each `pre` line adds a requirement. The limit is 256 scalar predicates after
  the tool expands vector lanes. The tool ignores blank lines and text after `;`.

| Predicate after `pre` | Requirement |
| --- | --- |
| No `pre` line and no inline fields | Unconditional |
| `%x defined` or `defined(%x)` | x is not poison |
| `%x(i8) KnownBits:01??10??` | Bits 7 and 2 are zero, bits 6 and 3 are one |
| `%x(i32) SignBits:25` or `signbits(%x, 25)` | At least 25 high bits equal the sign bit |
| `%x IsKnownNeverZero:1` or `nonzero(%x)` | Any defined value is nonzero |
| `%x SignBitKnown:0` | The sign bit is clear |
| `%x(f32) FPClasses:(nan pinf pzero psub pnorm)` | NaN or a nonnegative IEEE value. The type must be `f16`, `f32` or `f64`. A class fact on `bf16`, `sN` or `iN` is refused, because the type does not name an IEEE format |
| `srange(%x, -8, 7)`, `urange(%x, 4, 20)` | Inclusive signed or unsigned bounds, respectively |
| `ranges(%x, 252, 9, 32, 40)` | Union of modular half-open intervals [252, 9) and [32, 40) |
| `isPowerOf2(%x)` or `powerof2(%x)` | Exactly one set bit |
| `align(%x, 8)` | Low three bits are zero. The alignment must be a power of two |
| `zero(%x)`, `ones(%x)` | Known-zero or known-one mask covers every bit |
| `required(%x, 0xfe)` | Known-zero mask contains the requested bits |
| `masks(%x, %y, true)` | x's known-zero and y's known-one masks jointly cover all bits. Use false for y's known-zero mask |
| `ult(%x, %y)` | Unsigned maximum of x is below the minimum of y according to their masks |
| `udivfits(%x, %y, 32)` | Both inputs are defined, fit unsigned i32 and y is nonzero |
| `sdivfits(%x, %y, 32)` | Both inputs are defined and fit signed i32. Division must be safe at both widths |
| `defined(%x) && zero(%y)` | Both predicates hold |

The tool assumes the `pre` facts. It does not check that they can all be true
together. See [the assumptions](supported.md#assumptions-behind-a-proved-result).

### The two paths of a rewrite

`gmir verify`, `gmir prove` and `gmir export-lean` have two paths for a rewrite file:

1. The rewrite path decides first. If it gives `PROVED` or `REFUTED`, that is the result.
2. For `UNSUPPORTED` or `UNKNOWN`, and for a valid operation without semantics in the rewrite
   path, the driver writes the rewrite as two functions with the same inputs, facts and
   results. The path of [`gmir diff --interface`](#functions-with-a-virtual-interface) then
   tries them.

With `--equiv`, the second path tries only a direction without a verdict, and only if no direction is `REFUTED`.

| Field | Meaning |
| --- | --- |
| `path` | `"function"` if the second path gave the answer. The rewrite path adds no field. |
| `functionReason` | The reason of the second path, if both paths have no verdict and the rewrite path rejects the file. It is absent if the functions cannot state the file. |

The second path supports, for example, `G_FADD` with typed values, a divisor from `inputs` and
`G_FREEZE` with arithmetic. The functions cannot state a file with one of these features, so
the second path does not try it:

- a `target` line or an instruction `G_AMDGPU_*`
- a scalable type, `G_VSCALE` or `G_FCONSTANT`
- a closed form (`policy`, `interleave`, `banks`) or the header `fp32 ieee`
- a JSON statement

`gmir check` and `gmir eval` use only the rewrite path. Thus `gmir check` can answer
`UNSUPPORTED` for a file that `gmir verify` decides.

### Guarded division and remainder

These rules apply to the rewrite path. The [second path](#the-two-paths-of-a-rewrite) also decides
a division that can have undefined behavior.

On the rewrite path, a division must not have undefined behavior. The divisor must be a
literal that is not zero, and for a signed operation also not -1, or a `pre` fact must make the
division safe. A signed literal divisor of -1 also needs a literal
dividend that is not the signed minimum. For other divisions the result is `UNSUPPORTED` with a
reason that starts with `unsupported divisor`. `gmir diff` can compare functions with a division by
an arbitrary register.

The final argument of `udivfits` or `sdivfits` is a positive width no
larger than the common input width. Both guards exclude zero divisors.
The signed guard also excludes signed minimum divided by −1 at either
width. A guard applies to the named inputs in order, their truncations
or their low unmerged parts.

The [signed example](../examples/narrow-sdivrem.mir) models the 64-to-32-bit
rewrite in [LLVM PR 237617](https://github.com/llvm/llvm-project/pull/237617).
The [unsigned example](../examples/narrow-udivrem.mir) uses the split and
merge from [LLVM PR 246209](https://github.com/llvm/llvm-project/pull/246209)
and models its software division helper as a 32-bit `G_UDIVREM`.
[Division.lean](../GMIR/Division.lean) proves that the guards follow from sound
sign-bit counts (at least 34 and 33 respectively) or known-zero high
halves, given defined inputs and a nonzero divisor.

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
prints `KnownBits:` separately from the instruction. The field after a source
live-in is an extension of `gmir`. You can instead put
`pre %0(i8) KnownBits:01??10??` above the source and remove the inline
field. The first source use still supplies the input type.

Read the pattern most significant bit first. Each `?` leaves a bit
unconstrained. Use exactly one character per bit of the scalar or vector
element. A vector pattern applies to every lane. The tool rejects conflicts (`!`), different
patterns on repeated uses, facts on local results and target annotations.
Known bits alone allow poison. Add `pre %0 defined` to
exclude it.

```sh
gmir eval examples/knownbits.mir --inputs examples/knownbits-inputs.json
gmir prove examples/knownbits.mir --certificate "$work/knownbits.gmir"
sed 's/01??10??/0???10??/' examples/knownbits.mir > "$work/weaker.mir"
gmir prove "$work/weaker.mir"
```

The input `{"%0":["5b","01??10??"]}` satisfies the guard. Both sides
return `48`. Relaxing bit 6 allows `08` as an input, yielding `08` on
the source and `48` on the target. Lean checks that counterexample.

### MIR dump analysis

`gmir analyze` reads LLVM YAML MIR, human machine-function dumps, or the
reports of the GISelValueTracking printers. The functions must be in SSA form.
The command lists registers, types, instructions and blocks. It gives the known
bits and the other value facts of LLVM only if you add `--llc FILE`. The printed MIR of that
`llc` must be the same as in the LLVM that is built with lean-gmir. The local
`.build/mir/mir-llc` always agrees. Add `--integer-only` if
the `llc` cannot print the floating-point facts of a type. `--mtriple`, `--mcpu`, `--mattr` and
`-O0` to `-O3` select the target.

```sh
gmir analyze examples/value-tracking.mir
gmir analyze examples/value-tracking.mir --llc .build/mir/mir-llc --mtriple aarch64 \
  --function test --rewrite examples/ctlz-nonzero.mir > "$work/guarded.mir"
gmir verify "$work/guarded.mir" --output "$work/proof"
gmir verify examples/ctlz-nonzero.mir --output "$work/control"
```

In [the input](../examples/value-tracking.mir), shifting 1 by a masked
count produces a nonzero i32. `--rewrite` prints the given rewrite with a `pre` line that contains
the facts for its inputs. A `G_ASSERT_ZEXT`, `G_ASSERT_SEXT` or `G_ASSERT_ALIGN` that defines
the input also gives a fact, also without `--llc`.

```text
pre %5 KnownBits:???????????????????????????????? SignBits:1 IsKnownNeverZero:1 FPClasses:(all) SignBitKnown:?
```

The first check proves refinement. In the control, `%5 = 0` gives 32 for
`G_CTLZ` and poison for `G_CTLZ_ZERO_POISON`. Lean assumes the facts. Neither Lean nor `gmir`
checks the analysis in LLVM.

The five fields also work on a `pre` line or after a source live-in.
`IsKnownNeverZero:0`, `SignBitKnown:?` and `FPClasses:(all)` add no
constraint. The FP class names are
`snan qnan ninf nnorm nsub nzero pzero psub pnorm pinf` and the
groups `nan inf norm sub zero`. The empty class set `(none)` permits
only poison. All these facts allow poison and apply to each lane. Add
`defined(%x)` when definedness is a separate requirement.

You can also save the printer output and analyze it with the canonical MIR from the
same `llc` run. LLVM can renumber registers when it reads MIR.

```sh
llc -mtriple=aarch64 -passes='print<gisel-value-tracking>,print<gisel-value-tracking-fpclass>' \
  examples/value-tracking.mir -o "$work/canonical.mir" 2> "$work/facts.txt"
gmir analyze "$work/canonical.mir" "$work/facts.txt" --function test
```

For a log with repeated dumps, `gmir analyze trace.log` gives the
ordered `snapshots` for each function. `gmir analyze trace.log --pass
ir-translator --function f` selects one pass. The tool cannot take rewrite facts
from more than one snapshot.

The output has the status `ANALYZED` and one entry for each function in
`functions`. To find the instruction that defines `%5`, follow the first
definition of the register into the function body. The example returns `G_SHL` with
operands `%2` and `%4`.

```sh
gmir analyze examples/value-tracking.mir |
  jq '.functions.test | .body[.registers["%5"].definitions[0]] | {opcode, uses}'
```

| Question | JSON fields of one function |
| --- | --- |
| Where is a register defined and read? | `registers[reg].definitions` and `registers[reg].uses` are lists of indices into `body`. An index can occur more than one time. |
| What does LLVM know about a value? | With `--llc`: `registers[reg]` has `KnownBits`, `SignBits`, `IsKnownNeverZero`, `FPClasses` and `SignBitKnown`. If LLVM changed the register number, `printedRegister` has the new name. |
| What is an instruction? | `body[i]` has `opcode`, `flags`, `operands`, `defs`, `uses`, `block` and `memory`. |
| Which edges and values reach a block? | `blocks[]` has `predecessors`, `successors`, `weights` and `start`, the index of its first instruction. A PHI instruction has `incoming` pairs. `successorSource` is `printed` or `llc`. |
| What does an instruction access? | Its `memory` entries have `type`, `sizeBytes` and `effectiveAlign`. A scalable access has `minSizeBytes`. A missing size is unknown. |
| Where is a stack object, constant or jump table defined? | `frameObjects`, `constantPool` and `jumpTables` |
| Which target did LLVM use? | `target` has `triple` and `datalayout`. |

The output has no metadata graph, no debug locations and no call site
information.

In a rewrite file, `G_ASSERT_ZEXT %x, 8`, `G_ASSERT_SEXT %x, 8`
and `G_ASSERT_ALIGN %p, 8` check zero extension, sign extension and
alignment respectively. If a check fails, the result of the instruction is poison.
The check does not remove the input from the statement.

### Poison flags

Use the order of the MIR printer, with the flags before the opcode. For example,
`%r:_(i8) = nuw nsw G_MUL %x(i8), i8 2` requires the product to fit in
both unsigned and signed i8. At 64 only the signed condition fails.
A failed check gives poison in that lane. `nuw nsw G_MUL` refines to
`nsw G_MUL`. The opposite direction can give a counterexample.

| Flag | Operations in a rewrite file | Condition |
| --- | --- | --- |
| `nuw`, `nsw` | `G_ADD G_SUB G_MUL G_SHL G_TRUNC` | Preserve unsigned or signed value, respectively |
| `exact` | `G_UDIV G_SDIV G_ASHR G_LSHR` | Zero remainder or no shifted-out ones |
| `disjoint` | `G_OR` | No common set bits |
| `nneg` | `G_ZEXT G_UITOFP` | Sign bit clear |
| `samesign` | `G_ICMP` | Matching sign bits |
| `nnan` | `G_FNEG G_FABS G_FCOPYSIGN G_FPEXT G_FPTRUNC` | No NaN operand |
| `ninf` | `G_FNEG G_FABS` | No infinite operand |

The C++ driver changes each flag into ordinary scalar operations and a check. Lean
sees the expanded expression and not the flag. This step is part of the
[trusted code](supported.md#what-a-proved-result-depends-on).

Functions in `gmir diff` have more flags, for example `nsz` on floating-point
arithmetic. These pages define the meaning in a function:
[arithmetic flags](phase26/flags.md), [shifts](phase26/shifts.md),
[division](phase26/divisions.md), [control flow](phase26/control.md),
[vectors](phase27/vectors.md) and [fast-math flags](phase29/fastmath.md). They are design
records. If they disagree with [supported.md](supported.md), that page
applies.

### Integral pointer addresses

A rewrite file accepts scalar `p0`, `<N x p0>` and
`<vscale x N x p0>` with 64-bit addresses and 64-bit indices. The model compares
addresses and poison. It does not prove pointer provenance, aliasing,
memory safety or the equivalence of accesses. In `gmir diff`, the DataLayout of both files must
match the model.

- `G_PTR_ADD` adds an i64 byte displacement per lane. `nuw` checks unsigned
  addition. `nusw` checks that adding a signed displacement to the unsigned
  base address stays in the unsigned address range.
- `inbounds` implies `nusw`. Both addresses
  must also lie in the original object's inclusive interval, ending at its
  one-past address. The tool adds the
  inputs `%p.lo` and `%p.hi` for each such pointer live-in
  `%p`, with the same lane shape. A zero lower bound denotes no object.
  The tool tracks bounds through splats, copies and chained additions.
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
```

### AMDGPU buffer descriptors

With `target amdgcn-amd-amdhsa gfx1100 ieee-preserve`, scalar `p8` is a
128-bit descriptor with a 48-bit index. [G_PTRMASK](../examples/ptrmask-index.mir) masks only
the low 48 bits and preserves the upper 80. The tool also accepts
`COPY` and splits or merges of two 64-bit halves. It rejects other
operations on this pointer type.

The [legalizer rewrite](https://github.com/llvm/llvm-project/pull/246989)
can start with a 48-bit mask or [truncate an i64](../examples/ptrmask-p8.mir).
The tool replaces a 48-to-64-bit `G_ANYEXT` with zero extension only
when every use ORs in `0xffff000000000000` and the extended value is
never returned directly. [PtrMask.lean](../GMIR/PtrMask.lean) proves that
every fill gives the same padded mask.

### Fixed integer vectors

[vector.mir](../examples/vector.mir) exchanges the operands of an addition of two four-lane
vectors.

```sh
gmir check examples/vector.mir
gmir eval examples/vector.mir --inputs examples/vector-inputs.json
gmir prove examples/vector.mir --certificate "$work/vector.gmir"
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
3, poison, 0 and 9 on both sides.
`check` and `eval` include a `layout` with `[name, lanes, bits]` per input
and `[lanes, bits]` per return. Scalars have one lane. Output pairs and
counterexample positions are in return order, then lane order.

The driver expands vectors to scalar operations, and Lean checks
one proposition over the entire ordered tuple.

- Use `<N x T>` with 2 to 8 lanes, where `T` is a scalar type or `p0`. A larger vector is
  `UNSUPPORTED` with a reason that starts with `unsupported vector type`. The limits
  apply after expansion: 16 input lanes across all variables,
  256 guard atoms and 64 output lanes.
- Integer arithmetic, casts, comparisons and overflow operations
  work lane by lane. `G_SELECT` accepts a single i1 or one i1 per lane.
  `G_FNEG` and `G_FABS` also work on vectors. Other floating-point operations, `G_ANYEXT`,
  `G_SBFX` and `G_UBFX` have no vector form here, except in a closed pattern.
- A vector division needs a literal divisor in each lane. No lane can be zero. For
  a signed operation, no lane can be -1.
- `G_SPLAT_VECTOR` broadcasts one scalar to every lane, truncating a wider
  integer to the element width. Use `G_BUILD_VECTOR` with scalar operands,
  `G_BUILD_VECTOR_TRUNC` to
  narrow them or `G_CONCAT_VECTORS` with equal input shapes.
  [shuffle.mir](../examples/shuffle.mir) checks `shufflemask(3, 0, 5, 3)`
  over two four-lane vectors. Index 5 selects lane 1 of the second input.
  An `undef` mask entry gives a poison lane.
- `G_EXTRACT_VECTOR_ELT` and `G_INSERT_VECTOR_ELT` take a scalar index
  as their last operand. The tool zero-extends a
  narrow index. The limit is 64 bits, or 32 bits with the AMDGPU `target` line.
  The index type of an insertion must be able to name every lane.
  A constant index must be in range. A poison or out-of-range register index
  poisons the entire result.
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
has two overflow flags. The target has none.

```sh
gmir eval examples/scalable.mir --inputs examples/scalable-inputs.json
gmir prove examples/scalable.mir --certificate "$work/scalable.gmir"
```

- `eval` infers `vscale` from equal-length vector inputs. The example
  supplies four elements for N = 2, so `vscale` is 2. With only scalar
  inputs it is 1. Evaluation accepts up to 256 lanes.
- `prove` checks one symbolic lane. Lean's
  [scalableValid_iff](../GMIR/Lanes.lean) lifts that proof to **every positive
  scale**. A refutation repeats a checked lane at `vscale = 1`.
- This lane proof requires operations that work lane by lane. The insert
  patterns below are an exception. Other cross-lane
  operations and mixed fixed and scalable vectors are unsupported.

### Check a legalizer rewrite

For scalar rewrites the tool can also use bit-level reasoning and transfer
lemmas. See [narrowing a shift](../examples/narrow-shl.mir), [testing a bit
inside a field](../examples/ubfx-test.mir), [known bits of ORC.B](../examples/orc-b.mir)
and [converting through i16](../examples/f16-to-i8.mir).

```sh
for name in narrow-shl widen-rotr freeze-lanes slide-insert stack-capture
do
  gmir prove "examples/$name.mir" --certificate "$work/$name.gmir"
  gmir replay "$work/$name.gmir" --rewrite "examples/$name.mir"
done
```

[Freeze](../examples/freeze-lanes.mir) checks all output lanes together.
[Shuffles and constant indices](../examples/freeze-shuffle.mir) route frozen
lanes without creating choices. Freezing an already frozen lane preserves
its choice. Splitting a shared choice or selecting the wrong live-in can
produce a counterexample. A rewrite with `G_FREEZE` cannot have a `pre` line, a
`target` line or a scalable type.

Some rewrites match a **closed pattern**. The C++ driver recognizes the complete instruction
sequence and selects a Lean theorem that is proved for this pattern. A small change to the
sequence can thus give `UNSUPPORTED`. `eval` is not available for these patterns. Most of them
can prove only the forward direction. Use `gmir export-lean` to
see the selected theorem.

| Example | Scope of the proof |
| --- | --- |
| [Widen rotate](../examples/widen-rotr.mir) | i8 or i16 repeated to i32, with arbitrary high bits of the shift amount and a matching source choice |
| [Mask insert](../examples/mask-insert.mir) and [RV32 insert](../examples/slide-insert.mir) | Defined index, low-bit extraction or two low-word-first slides. RV32 requires fewer than 2³² lanes, an all-ones mask and an undisturbed tail |
| [Fixed-point division](../examples/sdivfix.mir) | Scalar width `w` widened to at most 256 bits. Unsigned scale ≤ `w`, signed scale < `w`. [Example at scale 15](../examples/sdivfix16.mir) with saturation |
| Same-width fixed-point division | [Bounded dividend](../examples/sdivfix-zero.mir), [sign extension with room to shift](../examples/sdivfix-sext.mir) and [exact constant reduction](../examples/sdivfix-constant.mir) |
| [Integer to bf16](../examples/itobf16.mir) and [bf16 arithmetic](../examples/bf16-add.mir) | i32 and [signed](../examples/si64-bf16.mir) or [unsigned](../examples/ui64-bf16.mir) i64 round-to-odd paths, or rounding an f32 result. `quietpayload` assumes a preferred quiet NaN or a quieted payload from an extended operand. [AArch64](../examples/bf16-aarch64.mir) has a separate pattern. No exception flags |
| [bf16 bitcast](../examples/bitcast-bf16.mir), [three](../examples/pack-bf16.mir) and [five](../examples/pack-f16.mir) halfwords | Little-endian raw payloads. No floating-point arithmetic |
| [NEON interleaved store](../examples/st2.mir) | One aligned ordinary i32-vector store to ST2, ST3 or ST4, little-endian, with a valid non-wrapping address range |
| [Median](../examples/med3-nnan.mir) | Ordered binary32 bounds 2 and 4 and inner `nnan` |
| [Packed FP8 or BF8](../examples/packed-fp8.mir) | An arbitrary shared pair of converted bytes and a preserved half-word. No statement about the accuracy of the conversion |
| [Wave exit](../examples/wave-exit.mir) | A single wave32 or wave64 if.break mask recurrence over any finite sequence of predicates |
| [Wave exit with a counter](../examples/wave-counter.mir) | The mask records which active lanes left. Each lane captures an i32 counter |
| [First and arbitrary active lanes](../examples/readanylane.mir) | `llvm.amdgcn.readfirstlane` requires `G_INTRINSIC_CONVERGENT`. Requires nonempty EXEC and uniform active i32 values at a single program point |
| [Volatile widening](../examples/volatile-no-widen.mir) | Widening an over-aligned volatile vector load to the next power of two changes the observable event |
| [Volatile v3i16](../examples/volatile-v3i16.mir) | The AArch64 policy assumes three ordered halfword events for a non-native six-byte load at alignment 8 |
| [NEON mixed banks](../examples/sqadd-mixed.mir) and [GPR copies](../examples/uqadd-gpr.mir) | Two MIR bodies for scalar i32 or i64 SQADD, UQADD, SQSUB and UQSUB. The low-lane value with arbitrary upper bits. No status flags |
| [MIPS word selection](../examples/mips-load.mir) | MIPS32 and pre-r6 microMIPS loads, [folded loads](../examples/mips-fold.mir) and [stores](../examples/mips-store.mir) with the physical registers in the examples. Assumes ordinary, non-wrapping memory |
| [Temporal divergence](../examples/wave-temporal.mir) | The loop and exit PHIs, COPYs, backedge and SI_LOOP mask for wave32 and wave64 |
| [Constant bank](../examples/phi-users.mir) | Checks the bank of a uniform scalar constant against a supplied complete list of non-debug uses |
| [DS append and consume](../examples/ds-lds.mir) | A single opaque memory transition for LDS, [GDS](../examples/ds-gds.mir) or a [constant GDS address](../examples/ds-constant.mir). Assumes valid accesses and dead M0/SCC |
| [X86 vector legality](../examples/x86-abs.mir) | G_ABS and [i16 multiply high](../examples/x86-mulh.mir) for named SIMD profiles, with lane preservation through padding and splitting |
| [Inline assembly operands](../examples/asm-half.mir) | For AMDGPU f16/bf16 with `=v,v`, preserves all side effects and all choices of the high 16 bits. Assumes the stated register contract |
| [Stack capture](../examples/stack-capture.mir) | An arbitrary SP update between save and restore. `stack wave32` and `stack wave64` assume that the saved wave offset is a multiple of 32 and 64 respectively |

A proof of a pattern says nothing about the C++ matcher in LLVM that applies it.

#### AMDGPU banked blocks

A `banks amdgpu legalize` file contains two complete single-block
bodies. The driver checks their typed SSA definitions, ordered operands,
memory operands, register banks and terminators before it uses a theorem
from [BankLegalize.lean](../GMIR/BankLegalize.lean). The
observations assume common live-ins and fixed EXEC within a single wave.
Run `gmir prove tests/mir/banks/splitFreeze.mir` for an example.

| Transformation | Observation and assumptions |
| --- | --- |
| Uniform pointer mask followed by readfirstlane | Every returned word through the SGPR-to-VGPR copies. EXEC must be nonempty. |
| Uniform i64 truncation and promoted addition | Global store address and low 16 payload bits, for independent ANYEXT choices. The common kernarg read must be valid and invariant. |
| Uniform i64 truncation and f16 multiply | The same store observation, with the same ordered multiplication, FP mode and NaN result policy. |
| Seven 64-bit lanes through freeze | One choice per lane and 56 bytes of ordered writes. Pointer lanes use integral p1 with one poison bit per lane. |

The seven-lane widening reads **64 bytes** where the input reads **56**. The proof
requires a valid aligned input snapshot including all eight extra bytes,
defined pointer offsets, a valid destination and no concurrent observers.
It cannot establish that a particular allocation permits the wider read.

### Target-specific scalar intrinsics

Put `target amdgcn-amd-amdhsa gfx1100 ieee-preserve` before `inputs`.
Use `G_INTRINSIC intrinsic(@llvm.amdgcn.mulhi.i24), %x, %y` with the
base name and typed operands. The [adapter](../AMDGCN.lean) checks the
overload. The names cover signed and unsigned
`mul` and `mulhi` on low 24-bit inputs, `sbfe`, `ubfe`, `class`,
`frexp.mant`, `frexp.exp` and `cvt.off.f32.i4`. Poison propagates
from every operand. Floating-point status flags are not in the model.

[amdgcn.mir](../examples/amdgcn.mir) extracts the high word of a 64-bit
intrinsic product. [mulhi.mir](../examples/mulhi.mir) expresses the same
source with generic truncations, extensions and a multiply. These proofs do
not verify instruction selection or hardware.

### Scalar operations and limits

- The limits are 256 KiB of text, 16 inputs, 64 live-outs and 64
  distinct expression nodes after the driver expands flags and vectors and
  shares equal nodes. Each expression has at most 256 occurrences, and all
  outputs together have 4,096. The closed patterns have their own limits.
- The [opcode matrix](opcode-matrix.md) lists the opcodes. The integer operations
  include saturating arithmetic, high products, funnel shifts and bitfield operations.
  Division needs a [guard or a literal divisor](#guarded-division-and-remainder).
  Count operations require
  enough result bits for the input width or, for a literal, its actual count.
  [Decode.lean](../GMIR/Decode.lean) checks the exact operand and result types.
- `G_FNEG`, `G_FABS`, `G_FCOPYSIGN`, `G_IS_FPCLASS` and `G_FCMP`
  support `f16`, `f32` and `f64`. Use a final decimal class mask
  from 0 to 1023, as in `G_IS_FPCLASS %x, 64`. Write comparisons as
  `G_FCMP floatpred(oeq), %x, %y`. A comparison in a rewrite file cannot have
  fast-math flags.
- `G_SITOFP` and `G_UITOFP` round to nearest with ties to even.
  `G_FPTOSI` and `G_FPTOUI` truncate toward zero. Nonfinite inputs
  and out-of-range truncated results give poison.
  `G_FPTOSI_SAT` and `G_FPTOUI_SAT` clamp to the result range and map
  NaNs to zero. `G_FPEXT` and `G_FPTRUNC` widen and narrow between the
  three formats, quiet NaNs and round to nearest with ties to even.
- The rewrite path has no general `G_FADD`, `G_FSUB`, `G_FMUL` or `G_FDIV`. There, these
  operations occur only in closed patterns. The [second path](#the-two-paths-of-a-rewrite) has the
  larger set of `gmir diff`.
- For `G_ICMP intpred(ult), %x, %y`, choose the predicate from
  `eq ne slt sgt ult ugt sle sge ule uge`.
  The result, select conditions and carry bits use i1. Three-way comparisons
  `G_SCMP` and `G_UCMP` require a result of at least two bits.
- Write the bit offset of `G_INSERT` or `G_EXTRACT` and the narrow width
  of `G_SEXT_INREG` as a final unsigned decimal operand without leading zeros.
  For example, `%lo:_(i8) = G_EXTRACT %x, 0` takes the low byte
  of a wider input. `G_SBFX` and `G_UBFX` use two literal
  operands after the value for the offset and nonzero field width.
  The field must fit. [bfe-width.mir](../examples/bfe-width.mir) distinguishes
  a full generic field from an AMDGPU intrinsic width reduced modulo
  the value width. [ubfx-mask.mir](../examples/ubfx-mask.mir) checks a
  zero-offset extraction against a computed low-bit mask.

The JSON input file for `eval` maps every input name to a hexadecimal string,
`"poison"`, `[value,"pattern"]` or `[value,knownZero,knownOne]`. The pattern
uses the KnownBits syntax above. Omitted masks are zero.
Masks must be disjoint and agree with each defined value. A numeric zero alone gives
no known-zero facts. Thus the facts `zero`, `ones`, `required`, `masks`, `ult` and `KnownBits` can be
false in `eval` if the input has no mask.

### Symbolic scalar rewrites

[WordSym](../GMIR/WordSym.lean) is one of the proof methods for same-width
scalar `G_ADD`, `G_SUB`, `G_MUL`, `G_AND`, `G_OR` and `G_XOR` nodes. The field
`binding.wordSym` in the certificate names the check that the proof used.

| Version | Check | Example |
| --- | --- | --- |
| `eq-v1` | [`check_sound`](../GMIR/WordSymSound.lean) folds literal pairs, removes neutral operands and combines adjacent right-hand AND masks on both sides. | [Pair](../examples/wordsym-pair.mir) and [pair with a guard](../examples/wordsym-defined.mir) |
| `refine-v1` | [`checkRefine_sound`](../GMIR/WordSymRefineSound.lean) keeps equal pairs and further reduces only the source of each remaining pair. | [Dropping a poison dependency](../examples/wordsym-refine.mir) |
| `guard-v1` | [`checkGuard_sound`](../GMIR/WordSymGuardSound.lean) normalizes both sides using facts from the original guard under a sound environment. | [Disjoint addition](../examples/wordsym-guard.mir) |

Equality preserves poison even in `x & 0`. Refinement can
replace `a xor a`, `a & 0` and `a * 0` with zero. In the opposite direction,
such a rewrite can introduce poison into a defined output.

With `pre masks(%x, %y, false)`, the inputs' known zero bits together
cover every bit. WordSym can rewrite their sum to OR. With `pre %x defined`, it can
also replace `x xor x` with zero.

## Directed MIR comparisons

`gmir diff` compares two MIR files. `--semantic-profile` selects the pipeline
stages that the command accepts.

```sh
gmir diff before.mir after.mir --semantic-profile auto --forward --output result
gmir diff generic.mir selected.mir --semantic-profile gmir-to-machine --forward --output lower
gmir replay --strict --evidence lower
```

| Profile | Old side and new side |
| --- | --- |
| `auto` (default) | The driver reads the stage from both files. |
| `gmir-v1` | Both sides are generic MIR. |
| `gmir-to-machine` | The old side is generic MIR. The new side is selected. |
| `machine` | Both sides are selected. |

Only a small number of AMDGPU and AArch64 patterns with selected instructions have a
proof. The default check of a comparison with a selected side is forward only. MIR after register
allocation and assembly have no model. The
[backend description](../mir-infra/README.md) has the details.

### Compare two LLVM MIR snapshots

```sh
gmir diff before.mir after.mir --output "$work/diff"
cat "$work/diff/report.json"
gmir replay --strict --evidence "$work/diff"
```

Use YAML MIR from `llc -stop-before` or `-stop-after`. Both files must have the same
triple, data layout, CPU and features. The command matches
functions by name. Add `--diff-only` to skip proofs. The output
directory must be new. Without `--output`, the command deletes the evidence at the end.

Without `--forward`, the command checks both directions, and the function is `PROVED`
only if both are proved. Use `--forward` to check only that the new function refines
the old one.

`--total` adds a requirement for deterministic scalar programs: the source must return for each defined
input, and the target must refine it there. A different program gives `UNSUPPORTED` with
the reason `totality requires a deterministic scalar program`.

#### Functions with a virtual interface

`gmir diff OLD.mir NEW.mir --interface FILE` compares functions that have no calling convention.
The file has the header lines of a rewrite and one line for the types of the results:

```text
inputs %x:_(i8), %y:_(i8)
pre required(%y, 0xfe)
ret i8
```

Each function is one block. It starts with one `G_IMPLICIT_DEF` for each input, in the order of
the `inputs` line, and ends with one `FAKE_USE` that lists the results in the order of the `ret`
line. The position of a `G_IMPLICIT_DEF` selects its input, and a register cannot have the name of
a different input.

An input can be any value of its type, poison included, unless a `pre` line limits it. A `pre` line
has the meaning that it has in a rewrite. If the lines contradict each other, each claim is true
and the status is `PROVED`, as for a rewrite. One file applies to all functions of the pair.
Memory, physical registers, effects and operations without a bit-exact meaning are outside the
interface.

#### Regions of a changed function

The driver divides each changed function into regions. A region is a small set of
changed instructions with the values that enter and leave it. The driver composes the proofs
of the regions into one Lean theorem about the function, or proves the function
directly.

`report.json` has one entry in `runs` for each compared pair of files, with
these fields:

| Field | Meaning |
| --- | --- |
| `functions` | One row for each changed function |
| `functions[].status` | The verdict for the function |
| `functions[].basis` | `function-theorem`, `two-function-theorems` or `function-refutation` if Lean decided the function. `incomplete` if one direction has no result. |
| `functions[].conclusion` | `behavioral_refinement`, `behavioral_equivalence`, `counterexample` or `unresolved`. With `--total` it is `total_on_admissible_inputs`. |
| `functions[].reason` | Why there is no verdict |
| `functions[].forwardStatus`, `reverse` | The two directions of an equivalence check |
| `functions[].entryPolicy` | `gmir-entry-v2` if the result uses the [entry contract](supported.md#poison): each physical live-in register has a defined value. The `reverse` row has its own field. A proof without the field also holds for poison live-ins, with the exceptions in that section. |
| `functions[].regions` | The local statements. `REGION_PROVED` and `REGION_REFUTED` are not verdicts for the function. |
| `functions[].valueSlice` | A proof of one returned value in a function that is `UNSUPPORTED` because of its other effects |
| `unchangedFunctions` | Functions that are the same on both sides. They give no proof. |

A refuted region does not refute the function. The surrounding code might not
produce these inputs, or it might not use the wrong bits.

The function rows can contain more fields for a specific model, for example `memory`,
`wave` or `environment`. The design records for these models are [memory](phase28/architecture.md),
[nondeterministic values](phase26/choices.md) and [floating point](phase29/README.md).

#### Diagnostics

The driver prints a line `mir-diagnostic: ` with a JSON record on standard error for each gap.
`stage`, `code`, `function`, `opcode` and `reason` tell you which instruction
stopped the proof.

For a rewrite file, `reason` also gives the opcode, the types and the line in the file,
if the driver can find them. Lines start at 1. For example:

```text
unsupported divisor: G_UDIV with operand types i32, i32 and result type i32 at line 2
expected assignment or ret at line 3: foo bar
```

If LLVM rejects the instructions, the reason gives the last diagnostic of LLVM. If the tool stopped,
the reason also names the tool.

```sh
gmir diff before.mir after.mir 2>diagnostics.log
sed -n 's/^mir-diagnostic: //p' diagnostics.log | jq .
```

### Check one compiler pass

`gmir pass` runs one GlobalISel pass in the LLVM that is built with lean-gmir, and compares the MIR
before and after the pass. It checks the forward direction.

```sh
gmir pass tests/gmir/legalize-i8.ll --pass legalizer --strict-ci --output result
gmir replay --strict --evidence result
```

Each GlobalISel `RUN` line selects one configuration. Without `RUN` lines,
a `.ll` file supplies its target triple in the IR. Use `--run "llc ..."`
to give one command. A `.mir` input names its
pipeline with `-run-pass` in the command and takes no `--pass`. If a run changes no function,
the verdict is `EMPTY`.

`gmir pass` cannot use a different `llc`. To check your own compiler, use
[`gmir review`](#compare-a-single-mir-combiner-pass), or make the two MIR files
and use `gmir diff`.

`gmir offline DIRECTORY` reads a directory with a `capture.json` and saved MIR snapshots. It
needs no compiler run and no network.

### Compare a single MIR combiner pass

`gmir review` runs the `RUN` lines of a test with two compilers that you built, and compares
the outputs in both directions. It runs your compilers directly on the host, without a
sandbox. Use only compilers that you trust.

[This AMDGPU fixture](../examples/narrow-shl-nsw.mir) exercises the narrowing
of a signed-no-wrap shift in [#237714](https://github.com/llvm/llvm-project/pull/237714)
and [#238803](https://github.com/llvm/llvm-project/pull/238803).
Use the unmodified compiler and a build with one of the patches.

```sh
gmir review examples/narrow-shl-nsw.mir \
  --base-llc "$BASE_LLC" --head-llc "$HEAD_LLC" --output "$work/comparison"
```

- For a `.mir` test, `review` uses the `-run-pass` list of the test.
- For a `.ll` test, it stops both compilers before the legalizer and before register bank
  selection. If the test has a `-stop-before` or `-stop-after` option for a supported point,
  it uses only that point.
- For `-stop-after=ir-translator`, it also compares the head output with the LLVM
  IR, as `gmir validate` does. The results are in `validation` and `validationCounts`.
- If one compiler fails, the row has the status `COMPILATION_FAILURE`.

`gmir review NUMBER --base-llc ... --head-llc ...` takes the tests from an LLVM PR.

### Check the IR translator

`gmir validate SOURCE.ll TARGET.mir` compares LLVM IR with the output of the IR translator.
It makes its own translation of the IR and checks both directions.

```sh
llc -mtriple=aarch64 -mattr=+sve -O0 -global-isel=1 \
  -aarch64-enable-gisel-sve -stop-after=ir-translator -verify-machineinstrs \
  test.ll -o "$work/test.mir"
gmir validate test.ll "$work/test.mir" --output "$work/translation"
```

It accepts functions with one block, integer binary operations, integer extensions and
`getelementptr` instructions on `p0`, for little-endian AArch64 with 64-bit pointers. Each other
function gets `UNSUPPORTED` with a reason. The IR parser, the layout calculation and the
mapping of the arguments to registers are trusted.
[scalable-gep.mir](../examples/scalable-gep.mir) is a rewrite file for one such function.

### Live LLVM PRs

`gmir verify --pr NUMBER` checks the CodeGen tests that an LLVM PR changes. It needs an
authenticated GitHub CLI and the [Linux prerequisites](install.md#live-llvm-prs).

```sh
gmir verify --pr 249683 --strict-ci --output "$work/pr"
gmir replay --strict --evidence "$work/pr"
```

The command does these steps:

1. It fetches the current LLVM `main`, the head of the PR and their merge base.
2. It applies the difference between the merge base and the head to `main`. If the patch does not apply, the
   command stops with the diagnostic `PATCH_CONFLICT` and exit code 2.
3. It selects each changed `.ll` and `.mir` file below `llvm/test/CodeGen/`. All other files
   go to `skipped`.
4. It builds `llc` for `main` and for the patched tree in a sandbox. The first build for a
   revision and a target can take a long time. The limit is four hours.
5. It runs the `RUN` lines of the patched test with both compilers and compares the outputs. A
   `RUN` line must have an explicit triple and must be in the supported form.
   For a `.mir` test it also compares the test input with the MIR in the `CHECK`
   lines.

Read `countsByComparison` in the report before you interpret a verdict.

| Comparison | Old side | New side |
| --- | --- | --- |
| `patched_refines_main` | Output of `main` | Output of the patched compiler |
| `main_refines_input` | Test input | Output of `main` |
| `patched_refines_input` | Test input | Output of the patched compiler |
| `patched.after_refines_patched.before` | Input of the pass in the patched compiler | Output of the pass |
| `expected_mir_refines_input` | Test input | MIR in the `CHECK` lines |
| `patched.after_refines_base.after` | Output of your base compiler (`--base-llc`) | Output of your head compiler |

`main_refines_input` and `patched_refines_input` occur only if you supply
`--pr-tools` or if `main` cannot compile the test.

If the summary has the verdict `EXPECTATION_REFUTED`, only `expected_mir_refines_input` was
refuted. This does not show a defect in the compiler.

The report also has these fields in `pullRequest`: `pins` with the exact revisions, `patchedTree`,
`patchSHA256`, `compilers` with the SHA-256 of each `llc`, `inputs`, `skipped` and
`unsupportedTests`. A test that the tool cannot run counts as `UNSUPPORTED`.

- The default check is "new refines old". Add `--equiv` for both directions.
- `gmir verify --pr 1 2 3` accepts more than one number and writes one directory for each PR.
- To use your own builds, add `--base-llc FILE --head-llc FILE`. This checks both
  directions, as `gmir review` does. You are responsible for the revisions of these files.
- `--pr-tools FILE` names a JSON file with trusted `llc` builds. It maps each full revision
  and each target, for example `AArch64`, to a `path` and a `sha256`. The version of
  each `llc` must end in `-gmir-` and the revision. These programs run without a
  sandbox.
- The caches are below `.build` in the checkout. Set `GMIR_CACHE` to use a different
  directory.
- The command does not run lit or C++ unit tests.

#### PR reply template

For a [live LLVM PR](#live-llvm-prs), replace the placeholders below with
the results from `report.json`.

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
<Give the forward and reverse results and any poison witnesses.>

The proofs cover only the extracted `G_*` MIR computations. The C++
implementation, IR lowering and final assembly are outside the proofs.
Extraction or modeling errors could hide bugs.

</details>
````

Use the equivalence verdict only when both directions hold. For one direction, write
"lean-gmir proved that the new MIR refines the original MIR" and use **Forward refinement
proved**. Report `UNKNOWN`, `UNSUPPORTED`, `NO_GMIR_CHANGE` and `EXPECTATION_REFUTED`
separately. They do not show that the change is correct.

## Results and replay

### Scope summary and strict CI

Each command that makes proofs returns a `summary`.

| Field | Meaning |
| --- | --- |
| `verdict` | The verdict for the full request |
| `proven`, `refuted`, `unknown`, `unsupported` | The number of units with each result |
| `skipped` | Units without a comparison, for example unchanged functions in a PR |
| `attempted` | `proven` + `refuted` + `unknown` |
| `discovered` | All units |

A unit is a rewrite or a changed function. The numbers do not tell you which part of a PR is
checked.

Add `--strict-ci` to get an exit code from the verdict. Without it, exit code 0 does not mean
`PROVED`. The page [What lean-gmir supports](supported.md#exit-codes) has the exit codes of each
command.

### Certificates of rewrite files

`gmir prove` searches for a proof and for a counterexample. The search has a fixed order and
fixed limits. It uses no random inputs. If it finds
nothing, the status is `UNKNOWN`, and there is no certificate.

Without `--certificate FILE`, the output contains the certificate in the field `certificate`. With
the option, the command writes the certificate to a new file. `gmir verify` writes the
certificate, the input and `report.json` to the output directory. The names of the files are the SHA-256
of the input.

A certificate is a JSON file with the format `NativeRewrite/v1`, or
`NativeEquivalence/v1` with `--equiv`.

| Field | Content |
| --- | --- |
| `rewrite`, `rewriteHash` | The exact text of the input and its SHA-256 |
| `binding` | The statement that the C++ driver made from the text |
| `claim` | The Lean source of the proof or the counterexample |
| `model` | The digests of the Lean sources of the model |
| `result` | The status, and for a counterexample the `witness` and the failing `output` |

With `--equiv`, the certificate has these fields in `forward` and `reverse`. A direction
without evidence is `null`.

`gmir replay CERTIFICATE` makes the binding and the claim again from the text, compares
them with the certificate, and gives the claim to Lean. Add `--rewrite FILE` to require that the
certificate is for that file. The comparison includes comments and line endings. A
rejection prints `REPLAY_REJECTED` and the reason on standard error.

A certificate is valid only for the same lean-gmir revision. To check it on another
computer, build the same revision there.
[What replay checks](supported.md#what-replay-checks) lists what a replay does not show.

### Evidence directories

`gmir diff`, `pass`, `offline`, `verify`, `review` and `validate` write an evidence directory. Use
`gmir replay --strict --evidence DIRECTORY` to check it. The replay reads the saved inputs again,
makes each statement and each report again, and gives each claim to Lean. For `gmir review`,
or a PR check with `--base-llc` or `--pr-tools`, give the same options again. Replay
rejects a directory with a missing, changed or additional file. A replay of `gmir pass` also runs the
pass again. A replay of `gmir verify --pr` needs the same LLVM objects and compilers.
If the directory contains `input.run`, replay also needs the same build of `mir-llc`. See
[What replay checks](supported.md#what-replay-checks).

The result `ACCEPTED` means that the evidence agrees with the inputs. Read the verdict in
`summary`.

## Check GlobalISel TableGen rewrites

[Install lean-gmir](install.md) and use a local llvm-project repository.
Once the LLVM commit is
available locally, run the check offline from the lean-gmir root.

```sh
LLVM="$HOME/llvm-project"
rev=a865d225344bf2d36c22aa4dded4e2d2ced9f073
work=$(mktemp -d)
python3 -S bot/review.py --llvm "$LLVM" --rev "$rev" \
  --rule canonicalize_icmp_bool --out "$work" > "$work/report.md"
cat "$work/report.md"
```

Use `--rule canonicalize_icmp_bool_sgt` for a single rule. Omit `--rev` to
check local edits. With a revision, the tool reads committed TableGen files
using `git archive` and leaves the LLVM working tree unchanged. Use trusted
LLVM sources. To inspect the expanded rules in a working tree without
proofs, use the driver directly.

```sh
gmir extract-combine "$LLVM/llvm/include" canonicalize_icmp_bool
```

The JSON array follows group order. Each entry has a `name` and either
`forward` and `reverse` MIR strings or a `reason` for skipping extraction.

Each member of the selected group supplies its own root, typed operands,
comparison predicate and replacement instructions. One `gmir verify` batch checks both
directions. The output directory keeps
both directions as `.mir` and `.gmir` files. Without `--out`, the tool prints the report and
discards the temporary files. A counterexample, an unknown direction or an unsupported member makes
the group check exit nonzero.

The supported subset is a single scalar `i1` `G_ICMP` with two distinct
input bindings, a predicate equality test, optional recognized legality
checks and a sequence of `G_AND`, `G_OR` and `G_XOR` instructions. The
proof covers all modeled inputs, even when a legality check would prevent
the rewrite. The translation, matcher, target legality and generated
C++ remain outside Lean's proof. Other C++ guards and actions, target
predicates and nested groups are unsupported.

# Research tools and historical results

The rest of this page is for work on the Lean library and for the reproduction of old
measurements. `gmir` does not use these tools. The Python programs in
[integration](../integration) read MIR with a separate reader, which is no longer a
part of the product. A number below is a result of the named revision and of that reader. It
says nothing about the inputs that `gmir` supports now.

## Additional Lean checks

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

## Checked results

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

The [ecfe343 checker](https://github.com/lialan/lean-gmir/tree/ecfe343)
rechecked the [318 candidate mappings](../results/ecfe343/candidate-proofs.json)
and the [2,366 historical mappings](../results/ecfe343/archive-proofs.json).
It preserved all 2,224 earlier successes and proved 50 more. The remaining
92 mappings are unresolved. This update covers those two populations only.
The compiler measurements and full research index above remain at b155276.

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
for 89 of them. The [opcode matrix](opcode-matrix.md) has the support in `gmir`. A probe checks concrete inputs. Registry entries record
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
