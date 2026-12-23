# Fast-math flags, poison and the refusal boundary

This document gives the flags on floating-point operations in the GMIR program
model (Phase 2.9, C2, 29C08 to 29C15), and the operations that have no model
(section E). [Conversions](conversions.md) has 29C01 to 29C07.

| Part | File |
| --- | --- |
| Legal pairs of a flag and an operation, instructions of a value flag, licences | [float_flags.py](../../integration/float_flags.py) |
| Meaning of the value flags | [FPFlags.lean](../../GMIR/FPFlags.lean), [FPFlip.lean](../../GMIR/FPFlip.lean) |
| Copy of a computation, claims for the rewrite flags | [FPCopy.lean](../../GMIR/FPCopy.lean), [FPLicence.lean](../../GMIR/FPLicence.lean) |
| Proof tactic of the production path | [FPFold.lean](../../GMIR/FPFold.lean), [float_proof.py](../../integration/float_proof.py) |
| Classes of the operations without a model | [float_boundary.py](../../integration/float_boundary.py) |
| Cases, written before the first run | [fastmath_cases.py](../../tests/fastmath_cases.py) |
| Function theorems | [RegionFastMath.lean](../../tests/RegionFastMath.lean), [RegionLicence.lean](../../tests/RegionLicence.lean), [RegionTripFact.lean](../../tests/RegionTripFact.lean) |
| Evidence for each ID | [flag_ledger.py](../../tests/flag_ledger.py) |

**Status.**

| Function | `gmir diff` and strict replay |
| --- | --- |
| It has `nnan` or `ninf` on `G_FCMP`, `G_SELECT`, `G_FNEG`, `G_FABS`, `G_FCOPYSIGN`, `G_SITOFP` or `G_UITOFP`, or `nneg` on `G_UITOFP` | `PROVED` or `REFUTED`, by the function theorem |
| It has `nsz`, `contract`, `arcp` or `afn` on `G_FCMP` | the flag has no effect. The other instructions decide |
| It has `nsz` on another operation, or a flag on arithmetic, `G_FPEXT`, `G_FPTRUNC`, a minimum or a maximum | no function verdict: WAITS FOR 2.6 C2. The theorems are about `FPProgram` |
| It has `contract`, `reassoc`, `arcp` or `afn` on another operation | no function verdict: WAITS FOR 2.6 C2. The theorems are about `Licence.Permitted` and `Licence.Forbidden` |
| It has another flag, or an operation of the section Refusal boundary | no function verdict |

## Two kinds of flags

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The source is
`LangRef.md`, "Fast-Math Flags". MIR prints each flag alone. `fast` is a
shorthand of LLVM IR for the seven flags, and it has no meaning of its own.

**A value flag changes the result of its own instruction.**

| Flag | Meaning |
| --- | --- |
| `nnan`, `ninf` | The result is poison if an operand or the result is a NaN, or an infinity. For `G_SELECT` only the selected value counts. |
| `nneg` on `G_UITOFP` | The result is poison if the operand is negative. |
| `nsz` | Each zero operand can have the other sign. For `G_SITOFP` and `G_UITOFP` the zero result can have it. |

`float_flags.expanded` writes these flags as instructions that the model has, so
the production path, strict replay and `FPProgram` read one graph. The poison is
`nuw G_ADD b, b` on `i1`, where `b` is the forbidden bit. `guard_select` states its
meaning. `nsz` is a choice of the one execution (`flipRun`): each user of the
result sees the same sign.

**A rewrite flag changes no result.** It permits another expression, and only if
each instruction of the expression has the flag. `FPProgram.licences` gives the
flags of each instruction. There are two claims:

- `Licence.Permitted`: the old function or a permitted program of it, then an
  ordinary refinement. The flags of the new function permit nothing more.
- `Licence.Forbidden`: the flags of the old function permit nothing, and the new
  function is wrong.

A pair with neither claim is undecided. `Permitted.not_forbidden` proves that no
pair has both claims.

**A rewrite does not move a value flag.** The pin says that `nnan` is on a
rewritten instruction only if that instruction cannot have a NaN, "given the
original flags". So `nnan` and `ninf` stay conditions of the original values:

| Old function | Original value | Permitted new value | The flag on the new instruction |
| --- | --- | --- | --- |
| `arcp nnan` +0 / 2⁻¹⁴⁹ | +0 | +0 * (1 / 2⁻¹⁴⁹), a NaN | poison, not permitted |
| `reassoc`, then `reassoc ninf`: (−M + M) + M, with the largest number M | M | −M + (M + M), an infinity | poison, not permitted |
| `reassoc` three times, the last one with `ninf`: t + x with t = (x + y) + y, x = −M and y = M | +0 | the operand t as −M + (M + M), an infinity | poison, not permitted |

A permitted program (`Licence.Allowed`) has three parts, so that no test can read
a rewritten value:

1. A copy of the computation, with new registers and without tests
   (`Licence.copy`). The rewrites change only the copy.
2. The complete original function, without a change. It is the only source of
   poison.
3. One instruction that gives the result: poison if the original result is
   poison, else the value of the copy.

| Theorem | Statement |
| --- | --- |
| `Steps.apart` | No sequence of rewrites writes a register that the original function reads or writes. |
| `Allowed.poison`, `Allowed.keeps_poison` | For each sequence of rewrites, the result is poison in the same executions as the original result. |
| `copy_allowed` | A copy without a rewrite gives only results of the original function. |
| `not_permitted_of_poison` | If the original result is a number, a new function with a poison result is not permitted. |

`nnan_not_moved`, `ninf_not_moved`, `ninf_not_moved_twice` and
`three_steps_not_moved` in `RegionLicence.lean` are the regression theorems for
the three rows above. The first three theorems cover each sequence of rewrites.

This set of programs is smaller than the text of the pin permits. There is no
claim after a rewrite in these conditions:

- The function has more than one observed register. The tests of one result could
  go with the value of another execution for the other result.
- The result depends on an instruction that is not a floating-point operation, a
  constant or a COPY. Examples are `G_FNEG`, `G_FCMP` with `G_SELECT`, and `freeze`.

A value flag of a later instruction also tests its original operand, not the
rewritten one.

## Cases of each flag

Each result was written from `LangRef.md` before the first run.

| Flag | Permitted | Refused | Undecided |
| --- | --- | --- | --- |
| `nnan` | `x == x` is true. Drop the flag. ∞ − ∞ can give 0 | Add the flag. Use it for another user of the value. Use it for an infinity | `G_FMAD` |
| `ninf` | `x == ∞` is false. An `f16` overflow from a finite integer is poison | Use finite operands as a proof that the result is finite. Use it for a NaN | `G_FMAD` |
| `nsz` | `x + +0` is `x`. The inverse of that sum has the free sign too | `x * +0` is +0. Two signs for one result. Change a comparison | a minimum, a maximum, `G_SELECT`, `G_FCOPYSIGN`, `G_FMAD` |
| `nneg` | `G_UITOFP` to `G_SITOFP` | the same without the flag. Add the flag | `G_SITOFP` |
| `contract` | multiply and add to `G_FMA`, if both have the flag. Keep the two operations | only one flag. A new flag. Reassociation | `G_FMA` in `bf16` |
| `reassoc` | (2²⁴ + 1) − 2²⁴ to 2²⁴ + (1 − 2²⁴), if both have the flag: 0 and 1 | the same without a flag | one flag, `G_FCMP`, each other algebraic transformation |
| `arcp` | `a / b` to `a * (1 / b)` | the same without the flag: 5 / 3 | a product with an approximate inverse |
| `afn` | ignore the flag | – | each other value, because the pin gives no accuracy |

- The flags of two instructions do not add up: `contract` on the product and `arcp`
  on the sum permit nothing (`no_union`). The new instruction has the
  intersection (`intersection`).
- Two value flags can permit more than each one: `x * +0` to +0 needs `nnan` and
  `nsz` (`nnan_nsz_mul_zero`).
- `fast` on a product and on a sum permits the fused operation (`fuse_fast`). The
  tests of both original instructions stay in the original function.
- A value flag on an instruction with an undefined operand is a gap. All operands
  with one undefined register share a value, and the tests of the flag would each
  have a value of their own.
- A flag does not replace the environment. `strictfp`, a fast-math attribute and
  another denormal mode stay gaps (`Import.test_the_environment`). The flags are in
  the graph, and the graph is in each evidence file. So evidence for one set of
  flags does not decide another one.

**29C07.** `guarded_trip` has the bound 2²⁴ on an edge, and its theorem uses the
edge fact of [Facts.lean](../../GMIR/Facts.lean) with `trip_bounded`. With the bound
2²⁵ it is refuted at 2²⁴ + 1. `Facts.lean` is a copy of the 2.7 A draft. There is
no second analysis of known bits. The search for the fact WAITS FOR 2.7 A.

## Refusal boundary (section E)

`float_boundary.py` gives one class to each floating-point operation of
`integration/opcodes.txt` that has no model, and to some AMDGPU operations. A class
is not a semantics. `gmir diff` shows the classes in `floatBoundary`.

| Class | Operations | Why there is no verdict |
| --- | --- | --- |
| `approximate` | sine, exponential, logarithm, power, `llvm.amdgcn.rcp`, `llvm.amdgcn.rsq` and others | The pin gives no accuracy limit. With `afn` it permits "a less accurate calculation" without a limit |
| `strict` | `G_STRICT_*`, `G_INTRINSIC_FPTRUNC_ROUND` | The result depends on a rounding mode or an exception state |
| `environment` | `G_GET_FPENV`, `G_SET_FPMODE` and others | They read or write the environment. An unused one stays an effect |
| `exact` | `G_FREM`, `G_FLDEXP`, `G_FFLOOR` and others | The pin defines one value. No stage has a model |
| `vector` | `G_VECREDUCE_F*` | A reduction has no model. Lane-wise operations: [vectors-memory.md](vectors-memory.md) |
| `memory` | `G_FPEXTLOAD` or `G_FPTRUNCSTORE` on a vector | No source says that it converts each lane. Scalar accesses: [vectors-memory.md](vectors-memory.md) |
| `memory` | `G_ATOMICRMW_F*` | No model of concurrent atomics. [Deferred to multi-wave verification](../verification-scope.md#deferred-to-multi-wave-verification) |
| `target` | `G_AMDGPU_FMED3`, `llvm.amdgcn.div.fixup` and others | AMDGPU rules |

A later stage needs a formal source for the accuracy of each function. A sample
from a device is not a source.

## Limits

- Function verdicts for a choice or a rewrite flag: WAITS FOR 2.6 C2.
- The search for an edge fact: WAITS FOR 2.7 A. Vectors: [vectors-memory.md](vectors-memory.md).
- `Licence` has functions with one block and one observed register, and only the
  rewrites of the table.
- The composition of a function can fail if a changed region has other code between
  its instructions. The result is then `REGIONS_PROVED`, not `PROVED`.

## Commands

```sh
lake build
lake env lean tests/RegionFastMath.lean
lake env lean tests/RegionLicence.lean
lake env lean tests/RegionTripFact.lean
python3 -B -S -m unittest discover -s tests -p test_region_fastmath.py
```
