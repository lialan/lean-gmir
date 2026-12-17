# lean-gmir

lean-gmir uses Lean 4 to check rewrites of LLVM GlobalISel's generic machine
IR (GMIR). Give it the original instructions, a replacement and any input
assumptions. It tries to prove the rewrite correct or find a counterexample.

## Quick start

Install [elan](https://github.com/leanprover/elan) for the
[pinned Lean toolchain](lean-toolchain) and make sure `python3` runs Python
3.13. The standalone examples need no LLVM installation.

From the repository root, run these commands in the same shell.

```sh
lake build
export PATH="$PWD/.lake/build/bin:$PATH"
gmir verify examples/xor.mir
```

Expect `"status": "PROVED"`. The JSON field `output` points to a directory
with `report.json`, the input and any proof certificates.

## Check your own rewrite

[examples/xor.mir](examples/xor.mir) asks whether we can replace `x XOR y`
with `x` when every bit of `y` is known to be zero.

```text
inputs %x:_(i8), %y:_(i8)
pre zero(%y)

%r:_(i8) = G_XOR %x, %y
ret %r

=>

ret %x
```

Both sides share the 8-bit `inputs`. The optional `pre` line states the
assumption. Write the original code above `=>` and its replacement below.
Each `ret` lists the values to compare, in order. Save one rewrite per file
and pass its path to `gmir verify`.

Now try [examples/weak.mir](examples/weak.mir). It changes only the assumption
to `pre required(%y, 0xfe)`, leaving the lowest bit of `y` unconstrained.

```sh
gmir verify examples/weak.mir
```

Expect `REFUTED`. When `x = y = 1`, the original returns `0` and the
replacement returns `1`.

## How it works

The checker turns both fragments into typed expressions and tries to prove
**refinement**. For every input that meets the assumptions, the replacement
must preserve the bits of each defined result. Where the original produces
poison, the replacement may produce poison or a defined value.

Lean checks the proof or a concrete counterexample. Passing sample inputs
alone cannot establish correctness.

Read the JSON `status` even when the command exits successfully.

| Status | Meaning |
| --- | --- |
| `PROVED` | Lean checked a proof for all allowed inputs. |
| `REFUTED` | Lean checked a counterexample that satisfies the assumptions. |
| `UNKNOWN` | The checker found neither a proof nor a counterexample. |

**Research only.** A proof covers the modeled rewrite. You still need to
check that LLVM applies it only when the assumptions hold.

See the [examples](examples/), [MIR syntax](docs/reference.md#standalone-mir-syntax),
[certificate replay](docs/reference.md#results-and-replay) and
[full reference](docs/reference.md) for more.
