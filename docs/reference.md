# lean-gmir reference

This page describes the syntax and the output of each `gmir` command. Start
with the [quick start](../README.md#quick-start). Run all commands from the
repository root.

- [Supported inputs, verdicts and assumptions](supported.md)
- [How to get the opcode matrix](supported.md#opcodes)
- [Rewrite files](#standalone-mir-syntax), [scalar operations](#scalar-operations-and-limits),
  [fixed vectors](#fixed-integer-vectors), [scalable vectors](#scalable-integer-and-pointer-vectors)
  and [legalizer rewrites](#check-a-legalizer-rewrite)
- [Comparison of MIR files](#compare-two-llvm-mir-snapshots), [compiler
  passes](#check-one-compiler-pass), [two compilers](#compare-a-single-mir-combiner-pass)
  and [LLVM PRs](#live-llvm-prs) with a [PR reply template](#pr-reply-template)
- [MIR dump analysis](#mir-dump-analysis), [results and replay](#results-and-replay)
  and [TableGen rewrites](#check-globalisel-tablegen-rewrites)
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
  `s16` do not tell the tool if the value is `f16` or `bf16`. `bf16` has the
  arithmetic operations, for example `G_FADD`, `G_FMUL` and `G_FMA`, a copy, a bitcast and some
  [conversion patterns](#check-a-legalizer-rewrite).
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

The tool assumes the `pre` facts. See
[the assumptions](supported.md#assumptions-behind-a-proved-result).

#### Can the facts be true together?

A proof says nothing if its facts contradict each other. A result has the field `premises` if the
claim has a `pre` fact, known bits on an operand or a fact in an interface file. This is also so for
`TIMEOUT` and `UNKNOWN`. The field changes no verdict.

| `status` | Meaning | Other fields |
| --- | --- | --- |
| `satisfiable` | The Lean kernel checked one input that satisfies all facts. | `values` has the value of each input lane. For `REFUTED`, `basis` is `counterexample`: the witness satisfies the facts. |
| `contradictory` | The Lean kernel checked that no input with defined values satisfies the facts. The result says nothing about such an input. | `facts` has the lines that contradict each other, and `core` has their positions in the guard. |
| `undecided` | The tool has no answer. | `reason` has the cause. If the solver found a contradiction that Lean cannot prove, `facts` has the lines. |

```json
"premises": {
  "status": "contradictory",
  "core": [0, 2],
  "facts": ["line 2: pre urange(%x, 1, 5)", "line 4: pre urange(%x, 9, 12)"],
  "reason": "no input with defined values satisfies these facts: the result says nothing about such an input"
}
```

With `--strict-ci`, a result with `contradictory` gives exit code 10 and the diagnostic
`CONTRADICTORY_PREMISES` on standard error. An error, a counterexample and a replay that did not finish keep their
[exit codes](supported.md#exit-codes). `satisfiable` and `undecided` change no exit code. A strict replay of such evidence accepts it with exit code 0.

The check uses only inputs with defined values, because a poison input satisfies most facts. A solver
query gives the input or the facts, and Lean then checks a proof without a query. Each of the two steps has
one sixth of the time of `--lean-seconds`, but at least 10 seconds. The field `premises` of the summary
counts the results for each status. If no result of a command has a proof or a counterexample, the command
does not check the Lean library (`libraryChecks` is 0 and there is no `storedChecks`), so the field depends on the library as it was built.

### The two paths of a rewrite

`gmir verify`, `gmir prove` and `gmir export-lean` have two paths for a rewrite file:

1. The rewrite path decides first. If it gives `PROVED` or `REFUTED`, that is the result. It never gives `LICENSED`.
2. For `UNSUPPORTED`, `TIMEOUT` or `UNKNOWN`, and for a valid operation without semantics in the rewrite
   path, the driver writes the rewrite as two functions with the same inputs, facts and
   results. The path of [`gmir diff --interface`](#functions-with-a-virtual-interface) then
   tries them.

With `--equiv`, the second path tries only a direction without a verdict, and only if no direction is `REFUTED`.

| Field | Meaning |
| --- | --- |
| `path` | `"function"` if the second path gave the answer. The rewrite path adds no field. |
| `functionReason` | The reason of the second path, if both paths have no verdict and the rewrite path rejects the file. It is absent if the functions cannot state the file. |

The rewrite path rejects the flags `contract`, `reassoc`, `arcp` and `afn`. If the second path has a model of
the file, its verdict is the result, also for `TIMEOUT` and `UNKNOWN`. Such an open row has its reason in `licence.open`.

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

```sh
llc -global-isel -print-after-all test.ll -o /dev/null 2> trace.log
gmir analyze trace.log --pass ir-translator
```

A dump can have one of these forms:

| Form | First line | Name for `--pass` |
| --- | --- | --- |
| Legacy pass manager, the default of `llc -print-after=PASS`, `-print-before=PASS` and `-print-after-all` | `# *** IR Dump After IRTranslator (ir-translator) ***:` | `ir-translator` or `IRTranslator` |
| New pass manager | `; *** IR Dump After IRTranslatorPass on f ***` | `IRTranslatorPass` |
| No header of a pass | `# Machine code for function f: IsSSA` | None |

- In the first and the third form, the tool ignores LLVM IR dumps and other text between the functions. An
  incomplete function is an error. Only a single function without the header of a pass can omit its last
  line, and the tool cannot see if instructions are missing.
- The log of `-print-after-all` also has functions that are not in SSA form. Select a pass with `--pass`.
- `frameObjects` has `spOffset`, the printed distance from the stack pointer, and not the `offset` of YAML MIR.
- The MIR parser of LLVM reads the instructions, and a dump does not contain the LLVM IR. So the result is
  `INVALID_INPUT`, with the function and the cause, if a selected function names an IR value, for example
  `(load (i32) from %ir.p)`, a global or metadata other than a debug location. The parser also does not read the
  type `ppcf128` and the register mask of a call, although LLVM prints them. Use
  `llc -stop-after=PASS` to get YAML MIR with the LLVM IR for such a function.
- If the tool cannot find the target from the registers and opcodes, supply `--mtriple`.

With `--llc`, the value tracking of LLVM stops the process on `G_UNMERGE_VALUES` of a scalable vector and,
without `--integer-only`, on `G_TRUNC`, `G_SEXT` and `G_ZEXT` of a scalable vector. A function with such an
instruction has the status `UNSUPPORTED` and a `reason` with the instruction and the type. The other functions
have their facts. The status of the report is then also `UNSUPPORTED`, with exit code 3. Use `--function` to
select one function, or omit `--llc` to get the registers and the instructions of each function.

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
arithmetic, and `contract` and `arcp`, which permit a [rewrite](supported.md#fast-math-flags).
[supported.md](supported.md)
defines what each verdict in a function covers.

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
- The [opcode matrix](supported.md#opcodes) lists the opcodes. The integer operations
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
and the status is `PROVED`, as for a rewrite. The field
[`premises`](#can-the-facts-be-true-together) shows this. One file applies to all functions of the pair.
Memory, physical registers, effects and operations without a bit-exact meaning are outside the
interface.

An interface has no target. It accepts these opcodes of AMDGPU, because their meaning does not
depend on a mode of the target: `G_AMDGPU_FFBH_U32`, `G_AMDGPU_FFBL_B32`, `G_AMDGPU_CVT_F32_UBYTE0`
to `UBYTE3`, and the minimum, maximum and median of three integers. A function with another opcode
of AMDGPU is `UNSUPPORTED`.

LLVM needs a target to read a file. It reads both files as AMDGPU code if one of them contains the
text `G_AMDGPU_`, and as AArch64 code if not. An opcode or a register that this target does not have
stops the command with exit code 2. The choice does not change the answer for a generic function,
because no fact of the target reaches a claim:

| Fact of the target | In an interface |
| --- | --- |
| Triple, CPU, features, opcodes of the call frame | Replaced by fixed values |
| Data layout, also for the IR of the file | Replaced by little-endian order and 64-bit pointers. A layout in the file that contradicts the triple is `UNSUPPORTED`. |
| Width, index width and integral property of a pointer | Address space 0 always has 64 bits and is integral. A function with a pointer, or a vector of pointers, of a different address space is `UNSUPPORTED`. |
| Floating-point mode and denormal mode | Removed. The environment is the default one, as for a rewrite. |
| Wave size, preloaded registers, size of the local memory | Removed. An operation that reads them is `UNSUPPORTED`. |
| Value of a condition that is wider than `i1` | The function is `UNSUPPORTED` |
| Register classes, register banks and physical registers | The function is `UNSUPPORTED` |
| Alignment and alias rules of memory accesses | The function is `UNSUPPORTED`, because an interface has no memory |
| Legal types | Not recorded |

The file `binding-N.json` of each function has these fixed values in the field `interfaceTarget`. The command
`gmir replay --strict` rejects evidence whose values are different from the values of the installed version, and
evidence that does not have this field. Run `gmir diff --interface` again in these cases.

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
| `functions[].licence` | Only with the status `LICENSED`: `flags` lists the [fast-math flags](supported.md#fast-math-flags) that the proof uses, for example `["contract"]` or `["reassoc", "nsz"]`. An exchange of the operands of a commutative operation uses no flag, so it is `PROVED` and has no such field. The statement `programVerified` in the generated Lean file has the same flags without `nsz`, which is a condition of `reassoc` there. Its theorem `rewritesPermitted` shows that they permit each rewrite that the proof uses. In an equivalence check, `reverse` has its own field. |
| `functions[].conclusion` | `behavioral_refinement`, `behavioral_equivalence`, `licensed_refinement`, `licensed_equivalence`, `counterexample` or `unresolved`. With `--total` it is `total_on_admissible_inputs`. |
| `functions[].reason` | Why there is no verdict |
| `functions[].forwardStatus`, `reverse` | The two directions of an equivalence check |
| `functions[].entryPolicy` | `gmir-entry-v2` if the result uses the [entry contract](supported.md#poison): each physical live-in register has a defined value. The `reverse` row has its own field. A proof without the field also holds for poison live-ins, with the exceptions in that section. If `inputPremises` is in the row, the claim has a premise more. |
| `functions[].inputPremises` | Only for a counterexample: what its statement says about the inputs, in addition to `entryPolicy`. `{"notNull": {"units": "words", "offsets": ["8"]}}` says that [no pointer in the inputs is null](supported.md#loads-and-the-objects-of-the-llvm-ir), and that no pointer plus one of the offsets is zero. `units` is `words` for registers of 32 bits (AMDGPU) and `whole` for registers of 64 bits (AArch64). An offset is a number modulo 2^64. `{"objects": [{"pointer": "VGPR0_VGPR1", "start": "1", "end": "5"}]}` says that the pointer names [an object](supported.md#split-and-merged-accesses) with the addresses from `start` to the address before `end`. The last two registers of `witness` have the same two numbers. `gmir replay --strict` compares the field with the claim. |
| `functions[].regions` | The local statements. `REGION_PROVED` and `REGION_REFUTED` are not verdicts for the function. |
| `functions[].valueSlice` | A proof of one returned value in a function that is `UNSUPPORTED` because of its other effects |
| `unchangedFunctions` | Functions that are the same on both sides. They give no proof. |

A refuted region does not refute the function. The surrounding code might not
produce these inputs, or it might not use the wrong bits.

The function rows can contain more fields for a specific model, for example `memory`,
`wave` or `environment`.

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

The tool finds the same `RUN` lines as lit: the text after the first `RUN:` in a line is a command, with any text before it,
so `; RUN:`, `;; RUN:`, `# RUN:` and `// RUN:` are equal. A `\` at its end joins the next `RUN` line to it, and a line with
`END.` at its end stops the search. The tool skips a command that does not start with `llc`; only
[the replay](#the-output-of-a-replay) shows the number of these lines. It does not read `REQUIRES`, `UNSUPPORTED` and `XFAIL`,
so it also compares a test that lit does not run on your host. It does not expand a substitution that the test defines: a
command `llc ... %{name}` stops `gmir pass` with exit code 2.

The content of an input file decides if the tool reads it as MIR or as LLVM IR. The name of the file, for example `.mir` or
`.ll`, has no effect on this, in the first run and in a replay.

Each GlobalISel `RUN` line selects one configuration. Without `RUN` lines,
a `.ll` file supplies its target triple in the IR. Use `--run "llc ..."`
to give one command. A `.mir` input usually names its
pipeline with `-run-pass` in the command. If a command has no `-run-pass`, give the pass with `--pass`. That
option is for all runs, so a command with another `-run-pass` is then an error. If a run changes no function,
the verdict is `EMPTY`.

`gmir pass` cannot use a different `llc`. To check your own compiler, use
[`gmir review`](#compare-a-single-mir-combiner-pass), or make the two MIR files
and use `gmir diff`.

`gmir offline DIRECTORY` reads a directory with a `capture.json` and saved MIR snapshots. It
needs no compiler run and no network. The directory can also have the log of the pass. Then the two
dumps of the pass in the log must have the same text as the snapshots. If a snapshot has a register with
a name, such as `%k`, the compiler can print a number in the log that the snapshot does not have. The command then
stops with the text `snapshot differs from its dump frame`, the diagnostic `INVALID_REQUEST` and exit code 2. Without the
log, the same snapshots can get their verdicts.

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
   command stops with the diagnostic `PATCH_CONFLICT` and exit code 2. This is also the answer for a PR that `main`
   has already.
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
proved**. Report `TIMEOUT`, `UNKNOWN`, `UNSUPPORTED`, `NO_GMIR_CHANGE` and `EXPECTATION_REFUTED`
separately. They do not show that the change is correct.

## Results and replay

### Scope summary and strict CI

Each command that makes proofs returns a `summary`.

| Field | Meaning |
| --- | --- |
| `verdict` | The verdict for the full request |
| `proven`, `refuted`, `unknown`, `unsupported` | The number of units with each result |
| `licensed` | The number of `LICENSED` units. The field is absent if there are none. |
| `timeout` | The number of `TIMEOUT` units. They are not in `unknown`. The field is absent if there are none. |
| `skipped` | Units without a comparison, for example unchanged functions in a PR |
| `attempted` | `proven` + `licensed` + `refuted` + `timeout` + `unknown` |
| `discovered` | All units |

A unit is a rewrite or a changed function. The numbers do not tell you which part of a PR is
checked.

Add `--strict-ci` to get an exit code from the verdict. Without it, exit code 0 does not mean
`PROVED`. The page [What lean-gmir supports](supported.md#exit-codes) has the exit codes of each
command.

### The output of a replay

`gmir replay --strict --evidence DIR` prints one line of JSON if it accepts the evidence. These fields come after `status` and
`summary`. They do not change the answer. [What accepted evidence means](supported.md#what-accepted-evidence-means) tells you why you
must read them.

| Field | Meaning |
| --- | --- |
| `counts` | The number of rows with each status word |
| `checked.total` | The number of `PROVED`, `LICENSED` and `REFUTED` rows. Lean checked their claims again. |
| `checked.new_refines_old`, `checked.old_refines_new` | The number of rows with such a verdict in this direction. A field is absent if there are none. An `UNKNOWN` row can have a verdict in one direction, and a `REFUTED` row can have one direction without a verdict. |
| `notChecked.total` | The number of all other rows, for example `UNKNOWN`, `TIMEOUT` and `UNSUPPORTED`. For a PR or a review, it also has the tests and the functions without a comparison. |
| `notChecked.names` | The names of these functions or files. The field is absent if there are more than 50 names. |
| `question.command` | The command that makes this evidence: `diff`, `pass`, `offline`, `verify`, `validate` or `review` |
| `question.request` | The request of the complete evidence. For rewrites and `gmir validate`, it has the SHA-256 digests of the files. For a PR, it has the commits. For several runs of `gmir pass` with `--run`, it has the command in `run`. The field is absent if there is only one comparison. |
| `question.runs` | One object for each comparison of functions: the fields of its request and the fields below |
| `question.runsNotInEvidence` | For `gmir pass`: the `RUN` lines that start with `llc` in a saved input file and that no comparison in the evidence has. Each object has the SHA-256 digest of the file in `input` and the line in `run`. The field is absent if there are none. It is there after a command with `--run`. |
| `question.skippedRunLines` | For `gmir pass`: the number of `RUN` lines in the saved input files that do not start with `llc`, for example `not llc ...` or `opt ... \| llc ...`. The tool does not run them, and they are not in `question.runsNotInEvidence`. The field is absent if there are none. |
| `direction` | `both` or `new_refines_old`: the directions that the request asks for. It is in `question` for rewrites and `gmir validate`, and in each object of `question.runs` for functions. |
| `inputs` | In `question.runs`: the SHA-256 digests of the saved input files and of the file of `--interface`. For `gmir diff`, `input.mir` is a copy of the old file and `right.mir` is a copy of the new file. |
| `targets` | In `question.runs`: each triple with its CPU. The field is absent with `--interface`, because an interface has no target. |

`gmir replay CERTIFICATE` prints the complete result of its one rewrite and has no such fields. Use `--rewrite FILE` to compare the
certificate with your file.

### Checking several functions and rewrites

The driver can import two independent MIR files in parallel. If it must make both parts of
[the library check](#the-check-of-the-lean-library), the check of the library and the model trust
check, it can also run them in parallel. Both must have a success, from a real check or from the
store, before the driver distributes independent functions or rewrites among workers. These workers
do not make the two checks and do not use the store. Before that, one worker at a time checks the functions of a comparison, and its
first accepted claim starts the two checks. With `GMIR_JOBS=1`, each function also has its own worker, so that
[an error in one function](supported.md#an-error-in-one-function) does not stop the command. Each distinct rewrite in a batch is checked
once. Results follow input order, including repeated files. Set `GMIR_JOBS` to a number from 1 to 4
to choose the worker limit. The default is up to four workers.
With N workers, up to N Lean processes run at the same time. This is also true for a comparison with `--interface`
and no entry fact. Each process then has less computing time in its `--lean-seconds`, so a claim near this limit can
become `TIMEOUT` where a serial run has an answer.
Use `GMIR_JOBS=1` for serial imports and checks, for example when running many commands at once.
A comparison with `--interface` checks its functions serially if the interface file has at least one entry fact
(a `pre` line), because these functions share the check of the facts and the file `premises.lean`.

Each search and each check of a claim is one fresh Lean process that loads its imports from the compiled
library. No state of an earlier process is used. `GMIR_JOBS` also applies to strict replay.

### When a run ends early

If a signal stops `gmir`, the processes that it started also stop: the workers, Lean, the solver and the compilers. This is true for
`SIGINT` (Ctrl-C), `SIGTERM`, `SIGHUP` and `SIGKILL`, for a signal to the process group of `gmir`, and if only one of these processes
stops. A stopped run gives no report. It can leave temporary files with the names `gmir-native-*` and `lean-gmir-*` in `TMPDIR`, and an
incomplete `--output` directory.

This needs Linux, where a process can ask for a signal when its parent ends. On other systems, a signal to `gmir` does not stop the
other processes. There, only Lean and the solver stop early, when the process that started Lean ends. In all other cases, each process
ends at its own time limit.

### Results that depend on an undefined value

LLVM has two readings for the result of an instruction with an undefined operand, and for the high bits of a `G_ANYEXT`
([the rule](supported.md#a-value-that-depends-on-an-undefined-value)). If they differ for a pair of functions, the
row has the field `undefinedUses`:

```json
"undefinedUses": {"equalFunctions": false,
 "value": "new G_ADD: %3 depends on a register without a value, and it has more than one use"}
```

`value` names the side, the instruction and the register. If `equalFunctions` is `true`, the two functions are equal, and the proof is about one of
the readings. The file `binding-N.json` has the programs of the proof, and in `refutation` the programs of a counterexample.
Replay makes both again. A rewrite that this rule leaves open has only a reason.

### Limits of a search

`prove`, `verify`, `diff`, `pass`, `offline`, `review` and `validate` search for a proof and for a
counterexample. These options change the limits of the search:

| Option | Default | Limit |
| --- | --- | --- |
| `--lean-seconds N` | `90` | The time in seconds for each Lean process, from 1 to 1000000. One claim can use more than one process. `replay` also accepts this option. |
| `--witness-queries N` | At most `400`, fewer for a large query | The number of solver queries that make a counterexample smaller, from 0 to 1000000. With `0`, the result has the first counterexample. Without this option, the search also stops after 8 queries that the solver did not decide. |

The result is `REFUTED` when the search has a counterexample and the Lean kernel accepts it. It does
not need the least one. If a limit stops the search, the result has the last counterexample that the
search found. So the `witness` can be different on a slow computer, but it is always a
counterexample. The time limit gives `TIMEOUT` only if it ends before the first counterexample, or
before the kernel accepts it. It never changes `PROVED` into `REFUTED` or `REFUTED` into `PROVED`.

A row with a `witness` from this search has the field `witnessSearch`:

| Value | Meaning |
| --- | --- |
| `least` | The search is complete. The witness is the least one in the order that the search uses. |
| `not proved least: time limit` | More time can make the witness smaller. Increase `--lean-seconds`. |
| `not proved least: query limit` | More queries can make the witness smaller. Increase `--witness-queries`, and `--lean-seconds` if necessary. |
| `not proved least: conflict limit` | The solver did not decide one or more queries in its fixed limit of 4000 conflicts. No option changes this limit. If you give `--witness-queries`, the search does not stop after 8 such queries, so the witness can become smaller. |
| `not proved least: solver failure` | The solver stopped with an error after it found the witness. |

A witness without the field does not come from this search. Replay gives the recorded witness to the
Lean kernel. It makes no search, so it does not check that a witness is the least one.

If a proof needs more than 90 seconds, use the same `--lean-seconds` for its replay. The evidence
of `gmir verify --pr` and `gmir review` records the limit, and replay uses the recorded one.

A row with the status `TIMEOUT` has the reason
`time limit of a Lean process: increase it with --lean-seconds`, or it names a limit that no option
changes. If the solver is also not installed, the reason has this cause after a semicolon. The
evidence records the row without a claim. Replay does not search again. It checks that the status
agrees with the reason, it accepts the evidence, and the status stays `TIMEOUT`. This shows nothing about
the change. Replay rejects the evidence if the status or the reason of the row is different.

### The check of the Lean library

A result depends on the compiled Lean library. Before a command accepts a claim, it makes two checks:

| Check | Program | What it reads |
| --- | --- | --- |
| `library` | `leanchecker GMIR RegionCore AMDGCN` | Each proof of the compiled library, again with the Lean kernel |
| `trust` | `lean tests/Trust.lean` | The axioms of the theorems that the claims use |

`gmir` makes each check one time for the same content and remembers a success. A later command with the
same content uses the stored success and does not start the program. Lean still checks each claim in each command, also in a
replay. `gmir` never stores a failure.

| Command | Library check |
| --- | --- |
| `prove`, `verify`, `diff`, `pass`, `offline`, `review`, `validate`, `export-lean` | A stored success or a real check, if the command has a proof or a counterexample |
| `replay`, with a certificate or with `--evidence` | The same. Replay looks for a stored success itself, and it does not use the entry in the evidence. |
| `check`, `eval`, `analyze`, `extract-combine`, and each command with `--diff-only` | None |

The JSON of a command shows which of the two occurred:

| Field | Meaning |
| --- | --- |
| `libraryChecks` | The number of times that this command started the program of the check `library`. If the first `leanchecker` that `lake env` finds is a script with its own memory, for example the one of the CI, the script can give a remembered answer. The number counts this start too. |
| `storedChecks` | The keys of the stored successes that this command used, with the names `library` and `trust`. The field is absent if the command used none. |

If `libraryChecks` is 0 and `storedChecks` is absent, the command had no claim to accept. The output of `gmir prove` and
`gmir replay CERTIFICATE` has only `storedChecks`. The output of `gmir export-lean` is a Lean file and has no field. The command prints one line with the content of
`storedChecks` on standard error if it used a stored success.
The file `report.json` of the evidence has the two fields of the run that made it. Replay checks only the form of
`storedChecks` in this file and shows its own fields in its output.

The key of a success is a BLAKE3 digest of these contents:

- each file of a compiled module (`.olean`, `.olean.server`, `.olean.private`, `.ir`, `.ir.sig`) in each directory
  where Lean looks for modules, and the order of these directories. This includes the modules of the toolchain and
  modules that the library does not import.
- the programs `leanchecker` and `lean`, and the shared libraries of the toolchain.
- the arguments of the check, and the version of the key format.
- for `trust`, the key of the library and the file `tests/Trust.lean`.

`gmir` reads all these files for each key. It does not use the time, the size or a recorded digest of a file. It then
starts the same programs whose content is in the key. After the check, it makes the key again, and it stores the success only if
the key is the same. It stores a success of the trust check only after a success of the library check for the same
library. The key does not include the C library and the kernel of the operating system.

A success is a file in `lean-gmir/library-checks` below `XDG_CACHE_HOME`, or below `~/.cache` without this variable. The
directory has the mode 0700, and it can also have the setgid bit of its parent directory. `gmir` makes a real check, without an error, in each of these cases:

- It cannot read the store, or the store has a different owner or mode, or the file has unexpected content.
- The store is in the directory of `--output` or `--evidence`. `gmir` then writes nothing there, because replay
  rejects evidence that contains other files.
- The directory of a module contains a symbolic link.
- The first `leanchecker` or `lean` that `lake env` finds is not the program of the toolchain. In this case `gmir` also
  stores nothing.

If two commands need the same check at the same time, the second one waits for the first one for up to 240 seconds.

| Setting | Effect |
| --- | --- |
| `--check-library` | Make the real checks, also if there is a stored success. A new success is stored. |
| `--no-cache` | Make the real checks. Do not read or write the store. Check repeated proofs again across RUN lines. Also give each proof and each counterexample to Lean again in [the replay of a new certificate](#certificates-of-rewrite-files). |
| `GMIR_LIBRARY_STORE=0` in the environment | Make the real checks. Do not read or write the store. |

### Repeated proofs in a batch

When several RUN lines produce the same Lean claim, a later run can reuse a successful proof
from a completed run in the same batch. The full claim text, model, check mode and time limit
must match. Each run still writes its own evidence. Failed attempts and counterexample searches
are never reused across runs. The batch keeps up to 16 MiB of claim and response text in memory.

Use `--no-cache` to repeat the checks. Strict replay always checks each run independently.
`GMIR_LIBRARY_STORE=0` only disables the library store.

### Certificates of rewrite files

`gmir prove` searches for a proof and for a counterexample. The search has a fixed order and
fixed limits. It uses no random inputs. If it finds
nothing, the status is `UNKNOWN` or `TIMEOUT`, and there is no certificate.

Without `--certificate FILE`, the output contains the certificate in the field `certificate`. With
the option, the command writes the certificate to a new file. `gmir verify` writes the
certificate, the input and `report.json` to the output directory. The names of the files are the SHA-256
of the input.

A certificate is a JSON file with the format `NativeRewrite/v1`, or
`NativeEquivalence/v1` with `--equiv`.

| Field | Content |
| --- | --- |
| `rewrite`, `rewriteHash` | The exact text of the input and its SHA-256 |
| `binding` | The statement that the C++ driver made from the text. If the driver decided the rewrite as two functions, the field `interfaceTarget` has the fixed values of [the target facts](#programs-with-a-virtual-interface), and replay rejects a certificate with other values or without this field. |
| `claim` | The Lean source of the proof or the counterexample |
| `model` | The digests of the Lean sources of the model |
| `result` | The status, for `LICENSED` the field `licence`, and for a counterexample the `witness` and the failing `output`. An input of the `witness` that is poison is `["poison", knownZero, knownOne]`, and not a number. |

If the claim has facts, the certificate has the field `premises` with the answer and its Lean proof in `claim`. An
evidence directory of `gmir diff --interface` has this proof in `premises.lean`. Replay makes the proof
again from the facts and the recorded answer, compares it, and gives it to Lean. An `undecided` answer has no
proof, so `gmir replay` makes the check again. It rejects the evidence if the facts contradict each other, or if
the check names other lines than the evidence. If the check in the replay also reaches its time limit,
replay accepts the answer `undecided`. A row for `TIMEOUT` or `UNKNOWN` has no certificate: replay makes the
proof from the facts and the answer in the row.

With `--equiv`, the certificate has these fields in `forward` and `reverse`. A direction
without evidence is `null`. If a time limit ended a direction, the field `open` has the reason. Replay does
not check that the time limit occurred.

`gmir replay CERTIFICATE` makes the binding and the claim again from the text, compares
them with the certificate, and gives the claim to Lean. Add `--rewrite FILE` to require that the
certificate is for that file. The comparison includes comments and line endings. A
rejection prints `REPLAY_REJECTED` and the reason on standard error.

A replay that does not finish is not a rejection. It prints `REPLAY_INCOMPLETE` with the cause and
gives exit code 9. If the cause is the time limit of a Lean process, increase it with `--lean-seconds`.

`gmir prove`, `gmir verify`, `gmir validate` and `gmir review` replay each new certificate in the same command. This replay
reads the certificate, makes the binding and the claim again, and compares them with the certificate. If the
complete text of the claim is equal to a text that Lean accepted for this rewrite in the same command, with
the same limit and the same model, the replay uses that answer and does not start Lean. For each other text it
starts Lean. `gmir` keeps these answers only in memory and only for this replay.

So this replay usually does not check the same text with Lean a second time. A second run could show that Lean is not
deterministic, or that a program or a library file changed between the two runs. To make the second run, use
`--no-cache`, or use the command `gmir replay` on the certificate. Each of them gives each claim of a proof or of a
counterexample to Lean.

The claims about the facts of a rewrite (the field `premises`) are an exception, also with `--no-cache` and in
`gmir replay`. One process checks the same claim about facts only one time, so the replay of a new certificate
does not repeat this check. This is also true for the answer `undecided`. When a command makes a certificate, the time limit
of this check is one sixth of `--lean-seconds`, but at least 10 seconds.

If the replay of a new certificate does not finish, the result keeps its verdict and has
`"replay": "NOT_FINISHED"`. See [the states of a replay](supported.md#exit-codes). A report keeps this state, and
`gmir replay --strict --evidence` accepts the report if it can check each certificate. It rejects a
report with the state `REJECTED`.
`gmir validate` and `gmir review` also save the state in `NAME.replay.json` next to the certificate.
Do not run `lake build` in the same directory during a replay. Lake removes the compiled file of a
module while it builds the module, so Lean cannot load the library at that time.

A new proof also needs the library. If Lean cannot load it, `gmir` stops with the diagnostic `LEAN_LIBRARY` and
exit code 2. It then writes no report, also if other files of the batch had an answer. Start the command again
after the build.

#### Programs that do not start

If one of these programs is missing or is not executable, `gmir` stops with exit code 2. It gives no verdict and writes no
report, also if other files of the batch had an answer.

| Program | Used for | Diagnostic |
| --- | --- | --- |
| `lake` | Starts `lean` | `LEAN_START` with the name of the program |
| `lean` | Checks each claim | `LEAN_START` with the exit status of `lake env lean --version` |
| `cadical` | Finds counterexamples, and checks if facts can be true together | `SOLVER_START` with the path of the program |
| `python3` | Starts `lake` | `LEAN_BRIDGE` with the name of the program |
| `mir-llc` | Reads the MIR files | `LLVM_CAPTURE` with the error of the system |
| Compiler of `--base-llc` or `--head-llc` | Compiles the tests of a PR | `missing trusted compiler`, without a code. A file that is not executable does not stop `gmir`: the test gets the status `COMPILATION_FAILURE` |

`gmir` looks for `cadical` one time in each command, before the first new claim, next to the `lean` program of
the toolchain. It does this also if no claim needs a counterexample.

If `lake`, `lean` or `cadical` does not start in a replay, the replay gives `REPLAY_INCOMPLETE` and exit code 9. A
replay uses `cadical` only for facts with the answer `undecided`. A solver that starts and then fails is not such an
error: the claim keeps the verdict `UNKNOWN`, or `witnessSearch` names the cause.

An earlier version gave `UNKNOWN` with the reason `solver cadical not found at` if the solver was missing. A replay of
such evidence is never accepted. Make the evidence again.

A certificate or an evidence directory is valid only for the same lean-gmir revision. To check it on another
computer, build the same revision there.
[Evidence directories](#evidence-directories) lists the reasons for evidence of another revision.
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

Replay rejects evidence from another revision of lean-gmir with exit code 2. In these three cases the reason names the
cause. Run the command again to make the evidence again.

| What is different | Reason |
| --- | --- |
| The build of `mir-llc`, which `input.run` and `right.run` name | `the evidence was made with another build of mir-llc` |
| The form of the memory accesses of a function with loads or stores (`accessFormat` in `binding-N.json`) | `the evidence is from another version of gmir, with a different form of the memory accesses` |
| The [model identity](supported.md#what-replay-checks) in `model.json`, for example a Lean source or `lean_bridge.py` | `the evidence is from another revision of lean-gmir` |

Replay stops at the first difference that it finds. If another revision makes a different file in another way, the
reason is `mismatched` with the name of the file, as for a changed file.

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
measurements. `gmir` does not use these tools. The Python programs that made many of these
measurements read MIR with a separate reader. They are deleted, and the revision
[029a2012](https://github.com/lialan/lean-gmir/tree/029a2012/integration) is the last one that has them. A number below is a result of the named revision and of that reader. It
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

## Run the library

Use Linux, Git, Bash, Python 3.13 and elan with the toolchain in
[lean-toolchain](../lean-toolchain). Run commands from the repository root.

```sh
lake build
lake env lean tests/TrustProbe.lean
PYTHONPATH=tests python3 -B -S -m unittest test_worker
```

The last command exercises the worker of the compiled `gmir`. The opcode inventory covers the 283
declarations at the LLVM pin. The scalar DAG currently has executable probes
for 89 of them. See [Opcodes](supported.md#opcodes) for the support matrix.
A probe checks concrete inputs. Registry entries record
specific proved statements.

[Decode.lean](../GMIR/Decode.lean) validates the DAG. [Main.lean](../Main.lean)
handles length-prefixed JSON. [test_worker.py](../tests/test_worker.py) has
examples of the requests, including malformed ones. [The library check](#the-check-of-the-lean-library) of `gmir`
runs `leanchecker GMIR RegionCore AMDGCN`. The axiom allowlist contains
`propext`, `Classical.choice` and `Quot.sound`. The Lean kernel, toolchain,
decoder, translation from the consumer and the correspondence with LLVM
remain part of the trust or review boundary.

[Context.lean](../tests/Context.lean) proves substitution for pure
scalar contexts satisfying `Expr.noWithin`. For unequal addresses,
`within` can return false for a poison bound and true after refining
that bound, so the check excludes this operation at any depth. Under a
valid rule's guard and sound input facts, the proof binds all outputs by
index and width in one environment on each side. Repeated reads share the
same binding. Other reads use a common frame. The new environment discards
analysis facts, so another rewrite must establish its guard afresh. The result
does not cover per-use choices or establish that a compiler edit
preserved the frame. Run `lake env lean tests/Context.lean` after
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

Run `bash tests/reflection.sh` to compare search, LRAT replay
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

## Retired research workflow

The programs that compared the Lean library with the rule synthesizer
[gisel-egraph-synth](https://github.com/lialan/gisel-egraph-synth/tree/a7472983dd51748e8c1a8669f1335991f7c5cd4b)
and with a compiler plugin are no longer in this repository. The revision
[463b4c95](https://github.com/lialan/lean-gmir/tree/463b4c95) is the last one
that has them. Its reference page tells how to run them, and its directory
[results](https://github.com/lialan/lean-gmir/tree/463b4c95/results) has the
saved reports.

[Intrinsic.lean](../tests/Intrinsic.lean) relates the gfx1100 adapter
to the generic Lean operations for defined inputs. It checks 24-bit
multiplication, signed and unsigned field extraction with masked controls,
floating classification and conversion of the low signed nibble to
binary32 scaled by 1/16. The scaling step raises no exception.
The paired `frexp` proof checks mantissa and exponent against the exact
magnitude in least-subnormal units for binary16, binary32 and binary64.
It covers signed zero, infinities, NaN quieting and exponent storage.
Run `lake env lean tests/Intrinsic.lean` after building.

[VectorIndex.lean](../tests/VectorIndex.lean) proves the bounds of a
dynamic vector index, the unchanged lanes for a defined narrow index and the
elimination of unreachable fallbacks. For two lanes, Lean also proves that
reading back at the same index refines to the inserted value. Run
`lake env lean tests/VectorIndex.lean` after building.
