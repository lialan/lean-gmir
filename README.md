# lean-gmir

lean-gmir uses Lean 4 to check rewrites of LLVM GlobalISel's generic machine
IR (GMIR). Give it the original instructions, a replacement and any input
assumptions. It tries to prove the rewrite correct or find a counterexample.
It can also compare the MIR before and after a GlobalISel pass, or the output of two
LLVM builds.

- [What lean-gmir supports](docs/supported.md): the meaning of each verdict, the trusted
  parts, the assumptions and the limits
- [Opcode matrix](docs/opcode-matrix.md): the status of each generic opcode

[Project website](https://alanli.org/lean-gmir/) · [Proving equivalence across a compiler diff](https://alanli.org/lean-gmir/framework.html)

## Quick start

[Install lean-gmir](docs/install.md), then run this example in the same shell.

```sh
gmir verify examples/xor.mir
```

Expect `PROVED`. [xor.mir](examples/xor.mir) replaces `x XOR y` with `x`
under the assumption `pre zero(%y)`. The JSON field `output` points to a
directory with `report.json`, the inputs and any proof certificates.

Try `gmir verify examples/weak.mir`. It leaves the lowest bit of `y`
unconstrained. For example, with `x = 0` and `y = 1`, the original
returns `1` and the replacement returns `0`.

## LLVM Machine IR workflows

| Command | What it compares |
| --- | --- |
| `gmir diff OLD.mir NEW.mir` | Two MIR files with the same functions |
| `gmir pass TEST --pass NAME` | The MIR before and after one GlobalISel pass of the LLVM that is built with lean-gmir |
| `gmir verify --mir-checks TEST.mir` | The input of a MIR test and the output that its `CHECK` lines expect |
| `gmir review TEST --base-llc A --head-llc B` | The outputs of two compilers that you built |
| `gmir verify --pr NUMBER` | The outputs of LLVM `main` and of an LLVM PR for the CodeGen tests that the PR changes |

For example, compare the functions of a test before and after the legalizer.

```sh
gmir pass tests/gmir/legalize-i8.ll --pass legalizer --strict-ci
```

A function gets a verdict only if lean-gmir has a model for the complete function.
Many real functions get `UNSUPPORTED`. See the [limits](docs/supported.md#input-form-2-real-llvm-mir).

All `gmir` commands require the [C++ backend](docs/install.md), which reads MIR with
a pinned LLVM revision. A `gmir` command that makes a proof also needs Lean and Python 3.13.

## Equivalence and refinement

Each file describes one rewrite. Write the original code above `=>` and
the replacement below. Both sides share the same `inputs` and optional
`pre` conditions. Each `ret` lists the results to compare, in order.

**Refinement** means every defined result keeps exactly the same bits.
Where the original produces poison, the replacement may return poison
or a defined value. **Equivalence** means refinement holds in both
directions under the same assumptions.

### Equivalence — adding zero

[add-zero.mir](examples/add-zero.mir) replaces `x + 0` with `x`.

```text
inputs %x:_(i8)

%r:_(i8) = G_ADD %x, i8 0
ret %r

=>

ret %x
```

Use `--equiv` to check both directions from one file. Read the `forward`
and `reverse` records for the individual verdicts and replay results.

```sh
gmir prove examples/add-zero.mir --equiv
```

Both directions are `PROVED`. Adding zero preserves every 8-bit value
and propagates poison when `x` is poison.

### One-way refinement — dropping `nuw`

[drop-nuw.mir](examples/drop-nuw.mir) removes the no-unsigned-wrap flag.

```text
inputs %x:_(i8)

%r:_(i8) = nuw G_ADD %x, i8 1
ret %r

=>

%r:_(i8) = G_ADD %x, i8 1
ret %r
```

```sh
gmir prove examples/drop-nuw.mir --equiv
```

The overall status is `REFUTED` because the reverse direction fails.
At `x = 255`, the plain addition wraps to zero and `nuw` produces poison.

| Direction | Original at 255 | Replacement at 255 | Verdict |
| --- | --- | --- | --- |
| Drop `nuw` | poison | `0` | `PROVED` |
| [Add `nuw`](examples/add-nuw.mir) | `0` | poison | `REFUTED` |

## Using KnownBits

[knownbits.mir](examples/knownbits.mir) specifies input bits directly on
the first use of `%0`. Read the pattern from high bit to low bit.
Each `?` stands for an unknown bit.

```text
%1:_(i8) = G_AND %0(i8) KnownBits:01??10??, i8 0xcc
ret %1
=>
ret i8 0x48
```

```sh
gmir verify examples/knownbits.mir
```

Expect `PROVED`. The mask `0xcc` (`11001100`) clears all four unknown bits,
leaving `01001000` (`0x48`) for every defined input. KnownBits still allows
poison, so replacing the result with a constant is a one-way refinement.

## Command-line guide

| Command | When to use it |
| --- | --- |
| [`gmir prove`](#gmir-prove) | Check one rewrite and save a certificate for independent replay. |
| [`gmir analyze`](#gmir-analyze) | Inspect a MIR dump or add LLVM facts to a rewrite. |
| [`gmir verify`](#gmir-verify) | Check one or more rewrites or an LLVM PR, replay certificates and collect a report. |
| [`gmir diff`, `pass` and `review`](#llvm-machine-ir-workflows) | Compare real MIR functions. |

### `gmir prove`

Run `gmir prove` on a single rewrite to search for a proof or a
counterexample. Use `--certificate` to save the evidence to a new file,
then replay it against the original rewrite.

```sh
work=$(mktemp -d)
gmir prove examples/xor.mir --certificate "$work/xor.gmir"
gmir replay "$work/xor.gmir" --rewrite examples/xor.mir
```

Expect `PROVED` for `x XOR y = x` under `pre zero(%y)` and
`"replay": "ACCEPTED"` on replay. If the result is `UNKNOWN`, there is
no certificate to replay. See [Results and replay](docs/reference.md#results-and-replay).

### `gmir analyze`

Use `gmir analyze` to inspect a MIR dump or import LLVM's analysis results
as preconditions for a rewrite. Run `gmir verify` to check the rewrite.

#### Inspect a register

Start with the function `test` in [value-tracking.mir](examples/value-tracking.mir).
The first command writes a JSON report. The optional `jq` query follows
the first definition of `%5` to its instruction in the function body.

```sh
work=$(mktemp -d)
gmir analyze examples/value-tracking.mir --function test > "$work/dump.json"
jq '.functions.test | .body[.registers["%5"].definitions[0]] | {opcode, uses}' "$work/dump.json"
```

Expect `G_SHL` with operands `%2` and `%4`. The instruction shifts `1` left
by a count masked to the range 0–31. The result has exactly one set bit
whenever it is defined, even though the position of that bit can vary.

#### Import LLVM facts and verify a rewrite

Add `--llc` to see what LLVM knows about `%5`. The commands below use the `llc` that is
built with lean-gmir. A different `llc` must print the same canonical MIR.

```sh
gmir analyze examples/value-tracking.mir --llc .build/mir/mir-llc --mtriple aarch64 --function test |
  jq '.functions.test.registers["%5"] | {KnownBits, IsKnownNeverZero}'
```

`KnownBits` shows 32 question marks, but `IsKnownNeverZero` is `"1"`.
Use `--rewrite` to add the facts for matching input registers to the
[count-leading-zeros rewrite](examples/ctlz-nonzero.mir). This writes
MIR with a `pre` line to standard output. In the same shell, run

```sh
gmir analyze examples/value-tracking.mir --llc .build/mir/mir-llc --mtriple aarch64 \
  --function test --rewrite examples/ctlz-nonzero.mir > "$work/guarded.mir"
head -n 1 "$work/guarded.mir"
gmir verify "$work/guarded.mir" --output "$work/proof"
gmir verify examples/ctlz-nonzero.mir --output "$work/control"
```

Expect `PROVED` with the imported facts and `REFUTED` without them.
At `%5 = 0`, `G_CTLZ` returns 32 while `G_CTLZ_ZERO_POISON` produces poison.
Lean assumes the imported facts. Check that they hold where LLVM applies
the rewrite. See [MIR dump analysis](docs/reference.md#mir-dump-analysis)
for saved printer reports, `--pass` selection and the JSON fields.

### `gmir verify`

Pass one or more rewrite files to get a single report with a verdict
for each file. The JSON field `output` points to the report directory.

```sh
gmir verify examples/xor.mir examples/weak.mir
```

Expect `PROVED` for the first file and `REFUTED` for the second in
`results`. The overall status is `REFUTED`.

For each file, `gmir verify` uses the same proof search as `gmir prove`.
It checks each certificate again before it
reports a proof or a counterexample. No manual replay is needed.

| Status | Meaning |
| --- | --- |
| `PROVED` | Lean checked a proof for all inputs that satisfy the assumptions. |
| `REFUTED` | Lean checked a counterexample that satisfies the assumptions. |
| `UNKNOWN` | The checker found neither a proof nor a counterexample. |
| `UNSUPPORTED` | The checker has no complete model for this input. |

By default, the exit code is 0 for `PROVED`, `REFUTED` and `UNKNOWN`. Read the JSON
`status`, or add `--strict-ci`. With `--strict-ci`, only `PROVED` gives exit code 0. See
[all verdicts and exit codes](docs/supported.md#verdicts-and-exit-codes).

With an authenticated GitHub CLI, run `gmir verify --pr <number>` to
[analyze a live LLVM PR](docs/reference.md#live-llvm-prs). The checker
applies the full patch and compares only the changed CodeGen
MIR and IR tests. A PR that changes only the implementation gives `UNSUPPORTED`.
Each target needs two isolated LLVM builds on Linux.
Inspect the scope and gaps in `report.json` before drawing conclusions.

**Research only.** A proof covers the modeled rewrite. You still need to
check that LLVM applies it only when the assumptions hold.

## Semantic cross-checks against LLVM

### Where the semantics come from

The Lean model is handwritten. LLVM's [Generic Opcodes guide][opcodes]
describes instruction behavior, and [`GenericOpcodes.td`][types] specifies
operand and result types. The `G_ADD` example above follows the
[LangRef rule for integer addition][add]. On unsigned overflow, the sum
wraps without `nuw` and becomes poison with it.

[Scalar.lean](GMIR/Scalar.lean) defines values, poison and refinement.
[Region.lean](GMIR/Region.lean) defines how expressions evaluate and what
makes a rewrite valid. Some checks model a specific compiler implementation.
For example, [FloatingFold.lean](GMIR/FloatingFold.lean) models LLVM's
`APFloat` results and exception flags.

For AMDGPU, [`IntrinsicsAMDGPU.td`][intrinsics] declares the signatures.
[AMDGCN.lean](AMDGCN.lean) models their behavior for `gfx1100` in
`ieee-preserve` mode. The tests compare results with LLVM's
[InstCombine folds][folds] and [KnownBits analysis][knownbits].

[opcodes]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/docs/GlobalISel/GenericOpcode.md
[types]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/include/llvm/Target/GenericOpcodes.td
[add]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/docs/LangRef.md#L11190-L11200
[intrinsics]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/include/llvm/IR/IntrinsicsAMDGPU.td
[folds]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/lib/Target/AMDGPU/AMDGPUInstCombineIntrinsic.cpp#L1367-L1541
[knownbits]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/lib/Target/AMDGPU/SIISelLowering.cpp#L20721-L20741

### Generic MIR coverage

The [opcode matrix](docs/opcode-matrix.md) lists the generic opcodes of the pinned LLVM and
the support in the current `gmir`.

An older [semantic audit](docs/audits/generic-mir-2026-12.md) of December 2026 covers
revision [7614052](https://github.com/lialan/lean-gmir/tree/7614052deb8cb9c9ed211fbf33771fb4b88632be). It
tested the Python reader of that revision, which is no longer a part of `gmir`. Do not use its counts
for the current tool.

### Historical compiler samples and Lean checks

These numbers are from retired collection tools at revision
[b155276](https://github.com/lialan/lean-gmir/tree/b155276). They compare the Lean models of the
operations with LLVM. They do not test the C++ driver that reads MIR. Lean checked **152,527 samples**
against [LLVM `37a1706d0`](https://github.com/llvm/llvm-project/tree/37a1706d0eac1774701a0a44d9fb4fa542f56fde)
across [120 generic opcodes](integration/opcheck.py) and
[10 AMDGPU intrinsics](integration/intrinsics.py).

| Check | Operations | Samples | Examples |
| --- | ---: | ---: | --- |
| Scalar expressions | 52 | 23,075 | Arithmetic, shifts, poison on overshifts |
| Integer folds | 25 | 2,524 | Bit counts, division by zero with no fold |
| Conversions | 4 | 2,004 | Float extension and truncation, saturating casts |
| Strict floating point | 9 | 92,394 | Rounding modes, 58,320 exception masks |
| Non-strict floating point | 16 | 25,116 | Fused multiply-add, min/max with NaNs |
| Unary floating point | 14 | 5,010 | Rounding, conversion to integers |
| **Generic GMIR subtotal** | **120** | **150,123** | [Per-opcode counts](results/b155276/ledger.json) |
| AMDGPU intrinsics | 10 | 2,404 | 24-bit multiplication, bit extraction, `frexp` |

The Lean kernel verified that the models of LLVM's constant folds and
KnownBits matched the recorded results on these inputs. These checks
do not prove a rewrite correct for all inputs.
Current [compiler experiments](docs/reference.md#reproduce-the-compiler-experiments) use explicit regressions and proof obligations.

### When the generic rule and the compiler disagree

When one operand is a signaling NaN and the other is a number,
[the generic rule][opcodes] for `G_FMINNUM` and `G_FMAXNUM` returns the
number. The pinned compiler fold returns a quiet NaN. The two results
differed on **66 of 588 samples per opcode** in the table above.

[The fold checker](GMIR/FoldRequest.lean) uses `evalFold` for the generic
rule and `evalPinnedFold` to replay compiler samples.
A [Lean proof](tests/Trust.lean) checks that the generic model returns
the number for either operand order when exactly one input is NaN.
[Regression tests](tests/test_opcheck.py) cover the distinct `_IEEE`
rules at 16, 32 and 64 bits.

Separately, the [audit at 7614052](docs/audits/generic-mir-2026-12.md) paired all 2,046 binary16 NaN encodings with
six values (+0, −0, 1, +∞, −∞ and the negative subnormal `0x8001`).
Both operand orders passed for all four opcodes. These **98,208 checks**
are outside the compiler sample total.

## Further reading

See the [examples](examples/), [MIR syntax](docs/reference.md#standalone-mir-syntax),
[certificate replay](docs/reference.md#results-and-replay) and
[full reference](docs/reference.md) for more.
[Verification scope](docs/verification-scope.md) says what a verdict covers: one
execution context, and no claim about concurrent waves.

The optional [five-library proof check](tests/unified/) tests GMIR alongside
RjArith, RjIsa, Nano LLVM and LLVM TV in a separate Lake workspace.

## License

This project is under the [MIT license](LICENSE). Content that is copied or
derived from LLVM stays under the Apache License v2.0 with LLVM Exceptions.
[THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md) lists that content.
