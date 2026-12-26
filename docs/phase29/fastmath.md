# Fast-math flags, and the boundary to approximate arithmetic (29C08 to 29C15, section E)

Declaration: [floats.py](../../integration/families/floats.py). Family page: [floats.md](../families/floats.md).
Expected results and status: [ledger.json](ledger.json). Cases: [fastmath_cases.py](../../tests/fastmath_cases.py), and more pairs in
[region_fastmath_cases.py](../../tests/region_fastmath_cases.py). Evidence for each ID: [flag_ledger.py](../../tests/flag_ledger.py).
The conversions of batch C (29C01 to 29C07) are in [conversions.md](../families/conversions.md) and [floats.md](../families/floats.md).

Source: LangRef.md at the model pin, "Fast-Math Flags" and "Rewrite-based flags", and the text of each operation.

## Meaning

[float_flags.py](../../integration/float_flags.py) writes a flag as other instructions of the program. Thus each flag is a part of the program,
of the claim and of the evidence. No flag is dropped to get a verdict.

| Flag | Meaning | In the program |
| --- | --- | --- |
| `nnan`, `ninf` | Poison if an operand or the result is a NaN, or an infinity. For `G_SELECT` only the result counts | A class test, and a `G_SELECT` with a condition that is poison (`guard_select`) |
| `nneg` on `G_UITOFP` | Poison if the operand is negative | A comparison, and the same `G_SELECT` |
| Ordinary arithmetic with `nsz` | Each zero operand may change sign. For `G_SITOFP` and `G_UITOFP` the permission applies to a zero result | `FP_FLIP` (`flipRun`) |
| IEEE 754-2019 extrema with `nsz` | Opposite zeros permit either operand. Equal zeros retain their sign | One `FP_PICK` selects the ordering for this execution |
| `contract` | `a * b + c`, `a * b - c` and `c - a * b` with one rounding | The rewritten form, and `FP_PICK` |
| `reassoc` | `(a + b) + c` as `a + (b + c)` and as `b + (a + c)`. The same for products | The rewritten form, and `FP_PICK` |
| `arcp` | `a / b` as `a * (1 / b)`, `a / (b / c)` as `a * (c / b)`, and the other direction of both | The rewritten form, and `FP_PICK` |
| `afn` | The pin gives no accuracy | `FP_REWRITE`, and `FP_PICK` |
| Each other rewrite of the last four flags | The pin permits it and does not list it | `FP_REWRITE`, and `FP_PICK` |
| The four flags of one instruction, for a later pass | Alone they permit nothing | `FP_HOLE` (`holeRun`) |

- A rewrite needs the flag on **each** instruction of its expression. A flag on one of two instructions permits nothing.
- The result of a rewrite has the flags that all instructions of the expression have. Different flags do not add up: `contract arcp` and
  `contract reassoc` give `contract`.
- A rewrite changes the result of its own expression only. Each other user of an intermediate value sees the ordinary value.
- A value flag is a condition of the original value. Each result with a rewrite flag can be another value, also if only `FP_REWRITE` stands
  for the rewrite. The same is true for each value that depends on it (`Flags.reached`). If a test needs such a value, the program
  calculates the original value again. Thus a NaN or an infinity that only a rewrite makes gives no poison.
- One execution has one choice for each instruction: the bits of a NaN, the sign of a zero, the value of an undefined register. A second
  calculation would have a choice of its own. So only the class test of a value flag, and a `COPY` for it, can read the result of a second
  calculation with a choice (`Flags.loose`). The choice changes no NaN and no infinity, so it does not change the test. Each other
  reader is a gap. The table below has the operations.
- One execution of a flagged instruction makes one choice. All users of its result see the same sign and the same rewrite.

A second calculation occurs only if a rewrite can change an operand.

| Operation in a second calculation | Choice in the default denormal modes |
| --- | --- |
| `G_FADD`, `G_FSUB`, `G_FMUL`, `G_FDIV`, `G_FSQRT`, `G_FMA`, `G_FPEXT`, `G_FPTRUNC` | The sign and the payload of a NaN result. With `nnan` there is none, because a NaN is poison |
| A minimum or maximum operation with `nnan` | The sign of a zero |
| Each operation with `nsz` | The sign of a zero. The class test reads a calculation without `FP_FLIP` |
| `G_FNEG`, `G_FABS`, `G_FCOPYSIGN`, `G_SITOFP`, `G_UITOFP`, `G_SELECT`, `COPY` | None. An operand from `IMPLICIT_DEF` is a gap, because each use has a value of its own. All users of a `G_IMPLICIT_DEF` read one register, and several uses of it have no function verdict |

In another denormal mode, arithmetic, `G_FPEXT`, `G_FPTRUNC` and a minimum or maximum operation can also replace a subnormal number by a zero. This
is a choice too, with and without `nnan`. The readings of `bf16` and of `G_FMINNUM` are constants of `FPEnv` and no choices.

### Signed zeros in extrema

The [pinned LangRef](https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/docs/LangRef.md#L17931-L17944)
specifies an exception to the ordinary `nsz` rule.
The matching [GenericOpcodes.td definitions](https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/include/llvm/Target/GenericOpcodes.td#L915-L991)
are `G_FMINIMUM` and `G_FMAXIMUM` (propagate a NaN) and `G_FMINIMUMNUM` and `G_FMAXIMUMNUM`
(return the number for one NaN, including a signaling NaN).
Both NaNs still give a NaN. Without the flag, −0 orders below +0.

`Expansion.extreme` keeps the [ordinary Lean operation](../../GMIR/FPExtreme.lean) on the original operands.
One arm returns that result. The other returns it too unless both operands match the zero class mask 96.
In that case it prefers +0 for minimum or −0 for maximum, selecting an actual operand.
This preserves single zeros, infinities and NaN choices. Poison propagates through the operation and the class tests.
All consumers read one SSA result. Separate executions have independent choices.
Removing `nsz` therefore refines the flagged operation. Adding it can change the observed bits for opposite zeros.

The production importer accepts the existing scalar formats (`f16`, `bf16`, `f32`, `f64`) and applies the same rule to
each supported scalarized lane. It requires the default IEEE denormal modes for both the base and `f32` pairs.
The existing format, environment, undefined operand, rewrite and memory restrictions still apply.
In particular, the memory path refuses `FP_PICK`.
The [Lean checks](../../tests/RegionFastMath.lean) cover both orderings and the general case outside a zero pair.
[`ExtremeNSZ`](../../tests/test_fastmath.py) checks whole functions, the compiler inputs and strict replay separately from the frozen ledger.

### Rewrites without a rule

`FP_REWRITE` stands for each permitted rewrite of one expression that the table above does not list (`FPRewrite`). Its result is the field
`active` of `FPEnv`. A proof holds for each value of this field. The arguments of `active` are the identity of the set of results:

| Argument | Content |
| --- | --- |
| Text | The operation, its type, all its flags, the type of each operand, the bits of each constant operand, and the operands that are one register |
| Flag | One of the flags that permit a rewrite in this function (`Flags.active`) |
| Values | The ordinary result, and each operand of the expression |

- The step `rewrite` needs one text on both sides, and an equal value for the ordinary result **and for each operand**
  (`FPSim.rewrite`). Equal ordinary results are not sufficient: 0 / 1 and 0 / 2^-128 are both +0, but 0 × (1 / 2^-128) is a NaN.
- Only an expression of one instruction with one or two operands of the type of its result has a text. For each other expression the text
  starts with `?` and names the instruction. The checker has no step for such a text on both sides (`region_float.described`). So a
  function that keeps an expression of two flagged instructions has no proof if a result needs its rewrites.
- A refutation has no result for an `FP_REWRITE`. So it cannot use one of the new side, and one of the old side excludes a refutation.

`FP_HOLE` has the operation and the flags of one instruction (`Licence`). A flag alone permits nothing in the function, so in each real
execution its result is its operand. A later pass could use the flag together with another one. Thus a proof holds for each value of the field `passive`,
and the new function cannot have a flag that the old one does not have (`Licence.covers`). A refutation is about the environments in which
the flag does nothing (`FPEnv.Idle`).

## Proofs

The old side has a set of results, and a proof selects one of them. The composition has the entry `selection`: one number for each selected
choice. `FPProgram.choose_refines` proves that the old program refines to the program with these results, and
`FPProgram.Refines.chosen` joins this with the rest of the proof. So a wrong selection cannot give a wrong proof. It gives a
statement that is false.

| Rule | Use | Theorem |
| --- | --- | --- |
| `mark` | A flagged instruction on both sides. The old licence covers the new one | `FPSim.mark` |
| `rewrite` | An `FP_REWRITE` on both sides with one text and equal operands | `FPSim.rewrite` |
| `constantMark` | A `FP_FLIP` of a constant zero with the sign that the new side needs | `FPSim.constantMark` |
| `arm` | A selected rewrite or the ordinary result | `FPSim.arm`, `FPSim.arms` |
| `old`, `new` | No later instruction needs the result | `FPSim.newMark`, `FPSim.oldRewrite`, `FPSim.newRewrite` |

`fpGuard` ([FPGuard.lean](../../GMIR/FPGuard.lean)) splits a statement at the poison condition of a value flag.

## Evidence

A pair can belong to two IDs. Strict replay repeats each verdict.

| ID | Proofs | Refutations | No verdict | Examples of refutations |
| --- | --- | --- | --- | --- |
| 29C08 `nnan` | 5 | 6 | 4 | `x == x` as true without the flag, at a NaN. A new `nnan` |
| 29C09 `ninf` | 6 | 6 | 4 | A finite sum without the flag, at an overflow |
| 29C10 `nsz` | 7 | 13 | 0 | `x + +0` as `x` without the flag, at −0. The two signs for two users of one result |
| 29C11 `contract` | 6 | 9 | 4 | `G_FMA` with the flag on one of the two operations, or on none |
| 29C12 `reassoc` | 6 | 7 | 4 | `(2^24 + 1) - 2^24` as 1 without the flag. A second user of the first sum |
| 29C13 `arcp` | 26 | 11 | 4 | `a * (1 / b)` without the flag, in `f16`, `f32` and `f64` |
| 29C14 `afn` | 1 | 1 | 2 | A new value without the flag |
| 29C15 | 22 | 3 | 58 | `contract` on one operation and `arcp` on the other one |

| Test | Content |
| --- | --- |
| `Semantics` | [fastmath_model.py](../../tests/fastmath_model.py) executes the text and enumerates the permitted results. It has no code of the product. It agrees with each expected verdict |
| `Import` | No condition of a value flag depends on `FP_HOLE`, `FP_REWRITE` or `FP_PICK`: each rewrite flag, on each operation with a second calculation, and all pairs. The identity of an `FP_REWRITE` |
| `test_fastmath.Regressions` | Named pairs with flags on both sides and chains exceeding the rewrite limit. The earlier generated run is archived separately (316 replayed decisions). |
| `test_the_fixed_numbers` | The numbers of the ledger as constants of the functions, for example 5 / 3 as `0x3fd55555` and `0x3fd55556`. These refutations have no input |
| `Snapshots` | The MachineVerifier of LLVM accepts both sides of each pair |
| `Forgery` | A changed selection, sign, condition or input of a refutation. Strict replay rejects it, and Lean also rejects it without the first checks. The proof about 0 / a is no proof for a new side with 0 / b |
| `OtherEvidence`, `Environments` | Evidence with one flag less, another denormal mode or one more observed register is rejected |

### Demonstrations

`Combiner` runs `amdgpu-prelegalizer-combiner` of the capture compiler `57ec09d1ec11`. See [compiler identity](README.md) for its relation to model pin `37a1706d0eac`.

| Input | Output of the pass | Result |
| --- | --- | --- |
| `contract G_FMUL`, `contract G_FADD` | `contract G_FMA` | `PROVED`, `f32` and `f16`, replay `ACCEPTED` |
| The same input without the flags, with this output | - | `REFUTED`. The operands give two results for one rounding and for two |
| No flag, or the flag on the sum only | No change | `NO_GMIR_CHANGE` |

Signed zero: `nsz G_FADD %a, +0` to `%a` is `PROVED` (`nsz_plus_zero`). Without `nsz` it is `REFUTED`, with the input `0x80000000`. In
`1 / (a + +0)` the flag on the sum permits both infinities (`nsz_division`), and it permits nothing for another zero
(`nsz_other_zero`).

## Facts of branches (29C07)

[FPFacts.lean](../../GMIR/FPFacts.lean) has the function theorem with facts for a function with floating-point operations
(`FPProgram.refines_of_factBlocks`). A fact is an equation about the old side ([facts.md](../phase27/facts.md)). It is never a fact
about the result of a floating-point choice. The entry block has no fact, so the inputs stay free.

- `guarded_trip`: an integer below 2^24 on an edge goes to `f32` and back. `PROVED`.
- `guarded_trip_wide` and `guarded_phi_wide` use the bound 2^25. Both have function refutations.
  The archived D witnesses use 33,554,429. The narrow `guarded_phi` remains unsupported due to a route mismatch.
- [RegionTripFact.lean](../../tests/RegionTripFact.lean): the same two pairs as function theorems with the edge fact of
  [Facts.lean](../../GMIR/Facts.lean) and `trip_bounded`. With the bound 2^25 the pair is false at 2^24 + 1.
- `test_joins.Floats`: a fact of a join or of a loop, in a function that also has a conversion or a sum.

## Approximate operations (section E)

These operations have no meaning here, so there is no verdict. `afn` changes nothing, and an equal operation on both sides changes
nothing. A region that does not contain the operation keeps its own answer.

| Class | Operations | Reason |
| --- | --- | --- |
| Functions without an error bound | `G_FSIN`, `G_FCOS`, `G_FTAN`, `G_FASIN`, `G_FACOS`, `G_FATAN`, `G_FATAN2`, `G_FSINH`, `G_FCOSH`, `G_FTANH`, `G_FSINCOS`, `G_FEXP`, `G_FEXP2`, `G_FEXP10`, `G_FLOG`, `G_FLOG2`, `G_FLOG10`, `G_FPOW`, `G_FPOWI` | `fp-approximate: OPCODE` |
| Instructions of AMDGPU with an error in ULP | `llvm.amdgcn.rcp`, `rsq`, `sqrt`, `sin`, `cos`, `log`, `exp2` | `fp-approximate: INTRINSIC` |
| Deferred operations | `G_FREM`, `G_FMODF`, `G_FLDEXP`, `llvm.amdgcn.div.fixup` | `unmodeled-opcode` |

`APPROXIMATE` in `fastmath_cases.py` has 38 pairs for these operations. Each one is valid MIR, and each one is refused. Phase 2.9 defines
no error bound and no interval arithmetic.

[float_boundary.py](../../integration/float_boundary.py) gives one class to each floating-point operation of
`integration/opcodes.txt` that has no model, and to some AMDGPU operations. A class is not a semantics. `gmir diff` shows the
classes in `floatBoundary`.

| Class | Operations | Why there is no verdict |
| --- | --- | --- |
| `approximate` | The first two rows of the table above, and others | The pin gives no accuracy limit |
| `strict` | `G_STRICT_*`, `G_INTRINSIC_FPTRUNC_ROUND` | The result depends on a rounding mode or an exception state |
| `environment` | `G_GET_FPENV`, `G_SET_FPMODE` and others | They read or write the environment. An unused one stays an effect |
| `exact` | `G_FREM`, `G_FLDEXP`, `G_FFLOOR` and others | The pin defines one value. No stage has a model |
| `vector` | `G_VECREDUCE_F*` | A reduction has no model. Lane-wise operations: [vectors-memory.md](vectors-memory.md) |
| `memory` | `G_FPEXTLOAD` or `G_FPTRUNCSTORE` on a vector | No source says that it converts each lane. Scalar accesses: [vectors-memory.md](vectors-memory.md) |
| `memory` | `G_ATOMICRMW_F*` | No model of concurrent atomics. [Deferred to multi-wave verification](../verification-scope.md#deferred-to-multi-wave-verification) |
| `target` | `G_AMDGPU_FMED3`, `llvm.amdgcn.div.fixup` and others | AMDGPU rules |

## Limits

These forms have no meaning, and the reason starts with `fp-flags`:

| Form | Cause |
| --- | --- |
| `reassoc` on `G_FCMP` | The pin says that the flag has an effect, and it does not say which one |
| `nsz` on `G_FMINNUM`, `G_FMAXNUM` | The sources disagree about zero ordering and signaling NaNs. See [open points](fused.md#open-points-of-the-pin) |
| `nsz` on `G_FMINNUM_IEEE`, `G_FMAXNUM_IEEE` | No matching LangRef intrinsic specifies this combination of signaling NaN and zero rules |
| `nsz` on `G_SELECT` or `G_FCOPYSIGN` | The operand and result permissions are ambiguous |
| `nnan`, `ninf` or `nsz` on `G_FMAD` | No text says if the flag applies to the intermediate result |
| `nofpexcept`, and each unknown word | It is no flag of LangRef.md |
| `nnan` or `ninf` on a value that a rewrite can change, if the value comes from a load, from a PHI or a location, from a selection by a test of such a value, or from a minimum or maximum without `nnan` | There is no second calculation of the original value |
| `nnan` or `ninf` on a value that needs a second calculation, if that one reads a second calculation with a choice | The two calculations can have different signs, for example in `G_FCOPYSIGN` or as the divisor of `G_FDIV` |
| A flag or a second calculation with an undefined operand | Several instructions read the operand, and one execution must have one value |

These correct pairs have no verdict. `OPEN` in `fastmath_cases.py` has the reason for each one:

- `contract` in `bf16`. The pin does not name the rounding of a fused `bf16` operation.
- A new value that only `afn`, or an approximate reciprocal with `arcp`, can give.
- `x * 0` to `0` with `nnan nsz`, because the sign that the proof needs depends on `x`.
- An extension with `nnan` and the truncation back.
- Three operations with all fast-math flags, each one with the result of the one before (`fast_chain`).
- An ordinary result that only needs a fact about a copy (`reassociate_2_24_kept`, `fuse_witness_kept`).

These wrong pairs have no verdict (`WRONG` in `fastmath_cases.py`). The new side replaces a NaN or an infinity that only a rewrite of an
operand gives. There must be no proof. There is no refutation, because the old side has an `FP_REWRITE`.

`ALIAS` has 12 wrong pairs in which both sides have the flags and the ordinary results are equal, but the expressions are not: another
constant, operand or order. Each one is refused. The same restriction affects an unchanged
expression of two flagged instructions whose result has a change behind it (`kept_chain`, `kept_fusion`, `original_drop`), another association with the flags on both sides
(`kept_reassociate`), and the two operands of one flagged operation in the other order. An unchanged expression of one instruction
keeps its verdict (`kept_afn` to `kept_same`), and so does a new side without the flags.

`ONE_CHOICE` has 40 pairs in which a second calculation would carry a choice into a finite number or an infinity: one or more for each
row of the table with a choice, and one for an undefined register. In 21 of them the pair is correct, and a refutation would have two choices
of one execution. In 19 the pair is wrong, and a proof would have them. Each one is refused.

In a non-default denormal mode, `nnan` and `ninf` still test the original operands and result where the opcode permits them.
[test_float_joined.py](../../tests/test_float_joined.py) checks both directions at a quiet NaN and at a finite addition that
overflows, and checks forwarding and a changed store with `nnan`. The conditions apply independently to each vector lane.

The following restrictions apply to arithmetic rewrites in a non-default denormal mode. The importer refuses `nsz` with
`fp-flags`. It refuses `contract`, `reassoc`, `arcp` and `afn` on addition, subtraction, multiplication, division, square root,
`G_FMA` and `G_FMAD` with `fp-environment`. An alternative expression can change the number and order of flushes.

The search cannot yet combine a branch fact with a permitted rewrite, even though the theorem exists.
The importer refuses a second calculation that depends on another calculation with a choice.
A further restriction applies to an operation with a range (`GMIR/InRange.lean`) in a function that needs a selected result of
a flag, or the facts of a branch and a floating-point site. The theorem for each reading of a poison operand has neither of them, and
`region_program.render` refuses both. A refutation has such a theorem (`FPProgram.RefutedInRange`). The ledger has these entries in
`openForms`.

`gmir verify FILE` has its own reader. It has a meaning for `nnan` and `ninf` on some operations, and it refuses each other flag. It
gives no verdict for an operation whose 16-bit type names no format. This corrects the defect `statement-s16-proved`.

## Commands

```sh
lake env lean tests/RegionFastMath.lean
lake env lean tests/RegionTripFact.lean
python3 -B -S -m unittest discover -s tests -p test_region_fastmath.py
GMIR_TEST_FLOAT_LLC=LLC GMIR_TEST_FLOAT_REQUIRED=1 PYTHONPATH=tests:region-core/tests python3 -B -S -m unittest test_fastmath
```
