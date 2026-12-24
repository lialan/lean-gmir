# Dynamic bit fields and fixed point

This document gives the rules, the owner of each rule, and the limits of the verdicts for `G_UBFX`,
`G_SBFX` and the eight fixed-point operations.

| Form | Function model | Verdict |
|---|---|---|
| `G_UBFX`, `G_SBFX` with constants in the range | `Expr.bfx` | PROVED or REFUTED |
| `G_UBFX`, `G_SBFX` with constants outside the range | None (`unmodeled-opcode`) | None |
| `G_UBFX`, `G_SBFX` with an operand from a register | `Expr.field` | PROVED or REFUTED with the range in the claim |
| `G_[SU]MULFIX` with the scale 0 | `Expr.fix` | PROVED or REFUTED with the range in the claim |
| `G_[SU]MULFIXSAT` with the scale 0 | `Expr.fix` | PROVED or REFUTED |
| `G_[SU]MULFIX` with another legal scale, and `G_[SU]DIVFIX` | `Expr.fix` with a choice site for the rounding direction, in `ChoiceProgram` | PROVED or REFUTED with the range in the claim |
| `G_[SU]MULFIXSAT` with another legal scale, and `G_[SU]DIVFIXSAT` | The same | PROVED or REFUTED |
| An illegal scale | None (`fixed-point-scale`) | None |

"With the range in the claim" is the subject of the section [Range](#range). If the tool finds no proof of the range, there is no
verdict, and the reason starts with `unspecified-result`.

## Bit fields

`GMIR/BitRange.lean` defines `dynamicField`. The source and the result have one width. The offset and
the size have one other width. GenericOpcode.md, "G_SBFX, G_UBFX", gives this range, with unsigned values:

    0 <= lsb < lsb + width <= source bitwidth

- The range check uses natural numbers. Thus a sum that wraps in the operand width is outside the range.
- A size of zero is outside the range.
- In the range, `dynamicField` is the existing `bitField`, so the field rule has one owner.

## Fixed point

`GMIR/FixedPoint.lean` defines the eight operations. The scale `s` is the number of fraction bits. The exact
result, in units of the last place, is `x * y / 2^s` for a multiplication and `x * 2^s / y` for a division.

| Rule | Source in the pin |
|---|---|
| The scale is less than the width if signed, and at most the width if unsigned | Verifier.cpp:7011-7033 |
| An inexact result is rounded up or down. The direction is unspecified | LangRef.md:19744, 19797, 19848, 19911, 19972, 20025, 20077, 20137 |
| Without saturation, a result that does not fit is undefined behavior | LangRef.md:19748, 19801, 19976, 20029 |
| A zero divisor is undefined behavior, also with saturation | LangRef.md:19976, 20029, 20085, 20145 |

For a division, `Expr.traps` uses `FixOp.runs`: a zero divisor, and a quotient that does not fit without
saturation. This is immediate undefined behavior, also if nothing reads the result. For a multiplication, see
the section about the readings.

The permitted set is each integer that differs from the exact result by less than one unit. `within_unit`
states that this set is the floor and the ceiling. Each execution takes one direction. All uses of the result
read the same value. The model never selects a direction for the user:

- With the scale 0 a product is exact, and `FixOp.value_scale_zero` proves that the direction does not count.
- Each other form gets a choice site, also when a specific quotient is exact.

## Points that the pin does not decide

1. GenericOpcode.md:1139 lists the generic opcodes as "Unlisted". The rules come from the intrinsics.
2. `MachineVerifier.cpp` has no check for the scale. Only the IR verifier limits it. A larger scale gets no verdict.
3. The pin does not say what a field outside its range does.
4. `smul.fix` and `umul.fix` are `IntrSpeculatable` (Intrinsics.td:1816-1824), but LangRef.md gives them
   undefined behavior. The two statements do not agree.
5. If only one of the floor and the ceiling fits, the pin does not say if the result fits. The parameter `edge`
   selects the reading. A `ChoiceProgram` verdict must hold for the two values of `edge`.
6. LangRef.md:19934 gives 7 for `umul.fix.sat.i4(2, 4, 0)`. LangRef.md:19915 clamps to the largest unsigned
   value, which is 15, so the rule gives 8. The rule applies.

## Range

LLVM gives a result only for some operands of a field from registers, and of a fixed-point operation without
saturation. The pin does not say what happens for the other operands (points 3 to 5). So a function claim about such an
operation also says that no execution uses these other operands. `GMIR/InRange.lean` defines the condition, and Lean
checks it.

`ChoiceProgram.InRange p`: in each state that `p` reaches from each entry state, each operation with a range has a poison
operand or operands in its range. The entry registers can have all values, also poison.

| Operation | In the range |
|---|---|
| A field from registers | `0 <= offset < offset + size <= width`, as natural numbers |
| A fixed-point operation without saturation | The floor and the ceiling of the exact result fit into the type |
| A division with the divisor zero | Not a question of the range. LLVM says that it is undefined behavior, and `Expr.traps` has it |

| Verdict | Statement |
|---|---|
| PROVED | `Program.RefinesInRange old new`: `old.RefinesInEach new`, and `InRange` for BOTH sides |
| REFUTED | `Program.RefutedInRange old new z`: `¬ old.RefinesInSome new`. For the entry state `z`, each operation with a range that runs has defined operands in its range, on BOTH sides |
| REFUTED with `--total` | `Program.TotalRefutedInRange`: the same for an admissible entry state |
| PROVED with `--total` | None. The rank certificate has no fact about the range |

`ChoiceProgram` has the same two claims for the operations with a rounding direction. The refutation there fixes one execution
of the target and examines each execution of the source.

### The proof of the range

`integration/region_ranges.py` proposes bounds of registers and comparisons for the entry of each block. The kernel
computes `rangesOK` with them (`GMIR/Interval.lean`). `inRange_of_rangesOK` gives `InRange`. A wrong proposal can only lose
the proof. The bounds come from these facts:

- constants, `G_AND`, `G_OR`, `G_XOR`, minimum, maximum, addition, subtraction, multiplication, shifts, unsigned division,
  extensions, truncation and `G_SELECT`;
- the comparison of a branch, in the block that the edge enters and in later blocks. A PHI joins the bounds of its operands.
  So the bound of a loop counter comes from the comparison in the loop header.

Limits: the bounds are intervals. The tool does not find a relation between two registers. For example, a proof of
`offset + size <= 32` for two registers needs bounds whose sum is at most 32. A join loses which arm gave a value: with the offset 20 and
the size 12 from one arm and the size 16 from the other arm, there is no proof (`*_joined_correlated` in field_cases.py).

Some operations have no input outside their range, so they need no fact about the operands. An example is
`G_UDIVFIX` with the scale 0.

### Poison operands

An operand of the range can still be poison. The result is then poison or undefined behavior, and the pin does not decide it.
A `Reading` (`GMIR/Reading.lean`) selects one of the two for each family. `RefinesInEach` is the contract in each
reading, and `RefinesInSome` is the contract in one reading at least. For a program without such an operation, all readings are
equal (`Program.refinesInEach_iff`), and the statement is `Program.Refines` as before.

- In a changed step, each such operation of the new side needs the condition of one on the old side. The search names the
  pairs, and the kernel compares the expressions (`EachSim.region`).
- So the replacement of a dynamic field by its shifts can be PROVED. The opposite replacement has no verdict.
- `GMIR/ChoiceReading.lean` joins the readings with the choices, and adds the parameter `edge` of point 5.

### Results with a rounding direction

A claim is about the complete set of the permitted results:

- A target is wrong only if one of its results is outside the set of the source.
- A target that always takes the floor refines a source with the operation. The search has no proof of this, so
  the pairs `*_to_floor` of rounding_cases.py have no verdict. The opposite pairs are REFUTED.

### Local statements

A local statement with such an operation starts with the line `partial results`. The line says that the
statement holds only for operands in the range. Only a function claim can show the range. So `gmir verify`, `prove`,
`export-lean` and `replay CERTIFICATE` give UNSUPPORTED for a text with this line, also if its certificate is correct.

The first lines of a statement have one order: `undefined division`, `partial results`, `given N`.

### Combinations with other parts of the function model

Five other parts of the function model have their own theorems. This table says if a theorem joins them with the range:
Other parts of the function model have their own theorems. Each row has the theorem that joins the part with the range:

| Part | Theorem | Claim |
|---|---|---|
| [Contextual facts](facts.md) | `Program.refinesInEach_of_factBlocks` gives the conclusion for each reading. For a program with choices, `ChoiceProgram.refines_of_factBlocks` gives `Refines` only | A proof with facts is possible without choices. With choices, no proof with facts. A proof without facts, and a refutation, stay possible |
| [A refutation for each place of an object](../phase28/pointers.md) | `Program.refutesAbove_sound` runs both sides with poison registers. It does not examine the operands | No refutation |
| [Floating-point conversions and arithmetic](../families/floats.md) | `FPProgram.Refines` has no conclusion for each reading, and `FPProgram.refutes` does not examine the operands | No verdict |
| [Memory](../phase28/memory.md) | `MemoryProgram.Refines` has no conclusion for each reading, and `MemoryProgram.refutes` does not examine the operands | No verdict |
| Another order of the instructions (`GMIR/Reorder.lean`, `GMIR/ChoiceReorder.lean`) | `Program.RefinesInEach.reorder` (`GMIR/Reading.lean`) gives the conclusion for each reading. `ChoiceProgram.Refines.reorder` gives `Refines` only | A proof with another order is possible without choices. With choices, no proof with another order. A proof without it, and a refutation, stay possible |

The checker refuses facts with a range and choices, a refutation for each place with a range, a conversion with a range,
memory with a range, and another order with a range and choices, also in strict replay, with a reason that starts with
`unspecified-result`. The report of a function can show the earlier status of its regions. For another order with choices, the
search does not propose one, so the report has the reason of the composition without it. An operation without a range, for
example a field with constants, has no such limit.
`test_range_facts.py` has the cases.
| [Contextual facts](facts.md) | `Program.refinesInEach_of_factBlocks` (`GMIR/Reading.lean`), and the form with choices in `GMIR/ChoiceRangeFacts.lean` | `RefinesInRange` |
| Another order of the instructions (`GMIR/Reorder.lean`, `GMIR/ChoiceReorder.lean`) | `RefinesInEach.reorder` of the two program models | `RefinesInRange` |
| [Floating-point conversions and arithmetic](../families/floats.md) | `FPEach` and `FPProgram.RefinesInRange` (`GMIR/FPReading.lean`) | `RefinesInRange`, `RefutedInRange` |
| [Memory](../phase28/memory.md) | `EachMemory` and `MemoryProgram.RefinesInRange` (`GMIR/MemoryReading.lean`) | `RefinesInRange`, `RefutedInRange` |
| [A refutation for each place of an object](../phase28/pointers.md) | None. `Program.refutesAbove_sound` runs both sides with poison registers and does not examine the operands | No refutation |

- The checker calculates the range again for each claim, also in strict replay. Without a range proof there is no verdict,
  and the reason starts with `unspecified-result`.
- A memory claim keeps its sequential contract and its interference assumption. The range adds no statement about memory.
- A memory step with an operation of the new side needs the same operation on the old side (the rule `pair`).
- The two cases of a [copy](../phase28/bulk.md) hold for each answer (`EachMemoryBlock.cases`). A refutation can ignore a choice that nobody
  reads, also with a range (`MemoryProgram.refutedInRange_without`), or go through a program with one result for a large choice
  (`MemoryProgram.refutedInRange_through`). A copy whose ranges always overlap ends its block (`EachMemoryBlock.overlap`).
- A refutation with a floating-point site or a memory access needs the range of all executions, not only of the counterexample.

`test_range_facts.py` has the cases. Its class `Fused` has each rule for [`G_FMA` and the minimum and maximum
operations](../phase29/fused.md) next to an operation with a range, and its class `Transfers` has copies and an unused choice. An operation without a range, for example a field with constants, keeps the claim without it.

A [conversion between an integer and `f16`, `f32` or `f64`](../families/conversions.md) is an expression and no site, so a function with
it and an operation with a range gets a claim with the range. A conversion with a site, for example `i32` to `bf16`, uses `FPProgram`.
An [extending load](../phase28/loads.md) is a memory access.

### Standalone rewrites of a division

`integration/models.py` matches the lowering of a fixed-point division in a rewrite without a function. The lowering theorem
has the result of the source as its premise. So for `G_SDIVFIX` and `G_UDIVFIX` the statement also has a theorem of
`GMIR/FixedRange.lean`: for each operand and each divisor that is not zero, the quotient fits. `quotient_fits` selects it:

| Source | Condition | Theorem |
|---|---|---|
| `G_UDIVFIX` with the scale 0 | None | `unsignedZeroFits` |
| The dividend is `G_AND` with a constant mask that is not negative | The mask times 2^scale fits | `maskedFits` |
| `G_SDIVFIX`, the dividend is `G_SEXT_INREG` with `n` bits | `n + scale < width` | `signedExtendFits` |
| `G_SDIVFIX` with a constant divisor `d * 2^scale` | `d` is not -1 | `signedConstantFits` |

All other forms without saturation are UNSUPPORTED with the reason `unspecified-result`. Replay does not accept an older certificate
of such a form. A vector needs the theorem in each lane. The promoted form of 2 to 4 bits has no bound, so it needs saturation. The
saturating forms have no such condition. `Standalone` in `test_fixed_point.py` compares the conditions with all operands at
four and five bits: a form is accepted exactly if each quotient fits.

## Tests

    python3 tests/test_bcore_semantics.py
    python3 tests/test_fields.py
    python3 tests/test_fixed_point.py
    python3 tests/test_readings.py
    python3 tests/test_ranges.py
    python3 tests/test_range_facts.py
    python3 tests/test_scalar_forms.py
    python3 tests/test_scalar_pairs.py

- `test_bcore_semantics.py` has the oracle: exact fractions and lists of bits. It compares the Lean definitions
  with the oracle for all operands and legal scales at small widths, and for samples at widths up to 128.
- `Rounding` in `test_fixed_point.py` runs the pairs of `rounding_cases.py` through `gmir diff` and strict replay.
  They have inexact results at the smallest, an interior and the largest scale. `RoundingMeaning` compares each
  expected verdict with the oracle.
- `Production` in the other two files runs the pairs of `field_cases.py` and `fixed_cases.py` through
  `gmir diff` and strict replay.
- `test_readings.py` checks the statements above, with `--total` and in the chunk mode, and the theorems of
  `tests/RegionReading.lean` and `tests/RegionRange.lean`.
- `test_ranges.py` compares each rule of the bounds with all operands at three bits. The kernel must accept each certificate of
  random programs, and it must refuse the certificate of another program.
- [Scalar forms](scalar-forms.md) explains the last two files.
- `Choices` and `Lean` in `test_fixed_point.py` cover the inexact forms at four bits. They compare all behaviors
  with the oracle, and the kernel checks a refutation of each wrong pair. This is model evidence. It is not a
  function verdict of `gmir diff`. `Rounding` gives these verdicts at 32 bits.

The finite checks supplement the theorems. They do not replace them.

## Acceptance

| ID | Evidence |
|---|---|
| 27B02 | `field_cases.py`: offset, size and both from registers, bounds from the same block, from an earlier block (`*_guard`, `*_guarded_size`) and from two arms (`*_joined`), the top bit, one bit, the full width, and the sign (`field_sign`, `dynamic_field_sign`) |
| 27B03 | `field_cases.py`: the size 0, the offset at the width, the sum past the width and a sum that wraps, as constants and from registers. All of them are OPEN |
| 27B04 | `field_cases.py`: `insert_extract_*`, `insert_keeps_*`, and each offset that is wrong by one bit |
| 27B05 | `fixed_cases.py`, `rounding_cases.py`: the minimum, an interior and the maximum scale of the products, exact and inexact |
| 27B06 | The same files: divisions, a zero divisor (`*_divisor_zero`, `*_new`), a quotient that does not fit |
| 27B07 | The same files: `*sat_wrap`, `*sat_is_not_mul`, and the limits in `test_bcore_semantics.py` |

[Integer flows](integer-flows.md#acceptance-cases) has the table of all cases of package B.
