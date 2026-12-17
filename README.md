# lean-gmir

lean-gmir uses Lean 4 to check rewrites of LLVM GlobalISel's generic machine
IR (GMIR). Give it the original instructions, a replacement and any input
assumptions. It tries to prove the rewrite correct or find a counterexample.

## Quick start

[Install lean-gmir](docs/install.md), then run this example in the same shell.

```sh
gmir verify examples/xor.mir
```

Expect `PROVED`. [xor.mir](examples/xor.mir) replaces `x XOR y` with `x`
under the assumption `pre zero(%y)`. The JSON field `output` points to a
directory with `report.json`, the inputs and any proof certificates.

Try `gmir verify examples/weak.mir`. It leaves the lowest bit of `y`
unconstrained. Lean refutes the rewrite with `x = y = 1`. The original
returns `0` and the replacement returns `1`.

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

The [reverse file](examples/add-zero-reverse.mir) swaps the two sides.
Pass both files to `gmir verify` and read the per-file verdicts in `results`.

```sh
gmir verify examples/add-zero.mir examples/add-zero-reverse.mir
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
gmir verify examples/drop-nuw.mir examples/add-nuw.mir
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

## How `gmir verify` works

For each file, `gmir verify` runs `gmir prove` to turn the two fragments into
typed expressions and search for a proof or counterexample. It replays any
certificate against the original file. If the result is `UNKNOWN`, it tries
an extra bitwise proof for supported scalar rewrites.

Read the JSON `status` even when the command exits successfully.

| Status | Meaning |
| --- | --- |
| `PROVED` | Lean checked a proof for all allowed inputs. |
| `REFUTED` | Lean checked a counterexample that satisfies the assumptions. |
| `UNKNOWN` | The checker found neither a proof nor a counterexample. |

You can also check [bundled PR models](docs/reference.md#bundled-llvm-prs)
offline. This command checks eight shift rewrites from a fixed snapshot.

```sh
gmir verify --pr 215500
```

Expect `"proved": 8`. The deliberately incorrect `bad-sign-fill` control
should be `REFUTED`.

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

### What we checked

These tests run separately from `gmir verify`. Lean checked **152,527 samples**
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
[Reproduce the checks](docs/reference.md#reproduce-the-compiler-experiments).

## Further reading

See the [examples](examples/), [MIR syntax](docs/reference.md#standalone-mir-syntax),
[certificate replay](docs/reference.md#results-and-replay) and
[full reference](docs/reference.md) for more.
