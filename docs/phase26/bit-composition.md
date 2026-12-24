# Bit-level composition (M02)

This document defines `G_MERGE_VALUES`, `G_UNMERGE_VALUES`, `G_EXTRACT`, `G_INSERT`
and the scalar `G_BITCAST` in the function theorem. `Pieces.eval`, `extractBits` and
`insertBits` in [Region.lean](../../GMIR/Region.lean) and
[BitOps.lean](../../GMIR/BitOps.lean) are the only definitions of the values.

## Values

Bit 0 is the least significant bit. `w` is the width of a part, `W` the width of the
whole value.

| Instruction | Lean expression | Value |
| --- | --- | --- |
| `%r = G_MERGE_VALUES %a0, ..., %an` | `.merge (.more a0 (... (.last an)))` | `%a0` in bits 0 to w-1, `%a1` in bits w to 2w-1, and so on |
| `%p0, ..., %pn = G_UNMERGE_VALUES %x` | `.part x k` for part k | Bits k·w to (k+1)·w-1 of `%x` |
| `%r = G_EXTRACT %x, i` | `.extract i x` | Bits i to i+w-1 of `%x` |
| `%r = G_INSERT %x, %y, i` | `.insert i x y` | `%x` with bits i to i+w-1 replaced by `%y` |
| `%r:_(T) = G_BITCAST %x(U)` | The copy of `%x` | The same bits |

`getLsbD_insertWord` in [Fields.lean](../../GMIR/Fields.lean) gives each bit of an
insertion.

## Restrictions

| Subject | Rule |
| --- | --- |
| Width | Scalar integers of 1 to 256 bits (`region_graph.integer`). The function proofs use 1, 2, 8, 16, 24, 32, 64, 96 and 128 bits. |
| Number of components | A merge has 2 to 64 operands. An unmerge has 2 to 64 results (`family.PARTS`). |
| Component types | The operands of a merge, and the results of an unmerge, have one type. Their widths add up to the whole (MachineVerifier: `G_MERGE_VALUES source types do not match`, `G_UNMERGE_VALUES destination types do not match`). |
| Offsets | An immediate from 0 to 9999. The part is smaller than the whole and lies inside it (`extract reads past end of register`, `inserted size must be smaller than total register`). The result of `G_INSERT` has the type of its first operand. |
| Bit ordering | The first operand of a merge and the first result of an unmerge hold the least significant bits. An offset counts from bit 0. |
| Endianness | No memory is involved, so the byte order of the target does not apply. The order of the parts above is the order of the generic opcodes for each target. |
| Type compatibility | `G_BITCAST` between scalars of one width that changes the type (MachineVerifier: `bitcast sizes must match`, `bitcast must change the type`). `f16`, `bf16`, `f32`, `f64`, `f80`, `f128` and `ppcf128` registers hold the bits of their width. Only `COPY`, `G_PHI`, `G_BITCAST` and the observation of a return can use them. Any other operation with such a register, and each pointer bitcast, is `unmodeled-type`. [vector-operations.md](../phase27/vector-operations.md) defines the bitcasts of integer vectors. A bitcast without a change of type is `INVALID_INPUT`. |
| Type compatibility | `G_BITCAST` between scalars of one width that changes the type (MachineVerifier: `bitcast sizes must match`, `bitcast must change the type`). `f16`, `bf16`, `f32`, `f64`, `f80`, `f128` and `ppcf128` registers hold the bits of their width. `COPY`, `G_PHI`, `G_BITCAST`, the observation of a return and the choices `G_IMPLICIT_DEF`, `G_FREEZE` and `IMPLICIT_DEF` use these bits and no number. Floating-point arithmetic has its own family ([floats.md](../families/floats.md)). A family declares each other operation that accepts such a register (`formats` in `integration/family.py`). An operation without this declaration is `unmodeled-type`. Vector bitcasts are in [vectors.md](../phase27/vectors.md), and a pointer bitcast has no model. A bitcast without a change of type is `INVALID_INPUT`. |
| Poison | A poison operand of a merge or an insertion makes the whole result poison. Each part or extraction of a poison value is poison. A bitcast keeps poison. The poison model of GMIR is a property of the whole value, as in LLVM IR, where a merge is `zext`, `shl` and `or`. |
| Undefined parts | A part from `G_IMPLICIT_DEF` is a choice ([Choices](choices.md)). Each bit of the merge then has its own value, so a later mask of these bits can remove the choice (`undef_part_narrowed`), and adding such a part is refuted (`undef_part_expanded`). |
| Partial uses | A result without a reader adds no requirement. One part of an unmerge, or more, can cross a region boundary. An unchanged unmerge can stand between two changed regions (`crossing`). |
| Flags | None of these instructions has a flag. A flag is `unmodeled-flag`. |
| Target-dependent interpretation | None for the scalar forms. AMDGPU makes `G_BITCAST` legal for register-class types and widens 16-bit scalar bitcasts (`AMDGPULegalizerInfo.cpp`). The legalizer outputs in the evidence keep the generic meaning. |

## Proofs

- The strategy `fields` (`fields_theorem` in [proof.py](../../integration/proof.py))
  proves local statements with these operations. It splits each poison case with
  the rewrite lemmas of Fields.lean, which have no `match`, and then compares each bit
  with `getLsbD_insertWord`.
- Fields.lean proves, for each width: an extraction of an inserted field gives the field
  (`extract_insert`), bits outside the field stay (`extract_insert_outside`), the parts
  of an unmerge, merged, give the value (`merge_parts`), and a part of a merge gives the
  operand or poison (`part_merge`).
- `Expr.monoOn` in [Mono.lean](../../GMIR/Mono.lean) accepts `.extract`, `.insert` and
  `.part`, so a region with them can be a step of a function theorem.
- An unmerge has one Lean instruction for each part. They stand next to each other and
  read the same operand, which none of them writes. The operation is deterministic, so
  this is the same value as one evaluation ([Multi-result](multi-result.md)).
- A scalar bitcast is the copy of its operand in the program, in the statement
  (`COPY`) and in the certificate terms (`region_traps`).

## Evidence

[test_bits.py](../../tests/test_bits.py) runs each pair of
[bit_cases.py](../../tests/bit_cases.py) through `gmir diff` and strict replay.
`LEDGER` in the test has the same table.

| Case | `PROVED` | `REFUTED` |
| --- | --- | --- |
| D11 | `unmerge_merge_i64`, `unmerge_merge_i64_back`, `unmerge_merge_i96`, `unmerge_merge_i128`, `unmerge_merge_i24`, `unmerge_merge_i16`, `unmerge_merge_i2` | None |
| D12 | `merge_unmerge`, `merge_unmerge_i8`, `merge_unmerge_i128` | None |
| D13 | None | `swap_merge`, `swap_unmerge`, `swap_middle` |
| D14 | `insert_extract`, `insert_extract_i16` | None |
| D15 | `insert_keeps_low`, `insert_keeps_high`, `inserts_commute` | None |
| D16 | None | `extract_offset_wrong`, `insert_offset_wrong`, `inserts_overlap` |
| D17 | `bitcast_f32`, `bitcast_f32_back`, `bitcast_f64`, `bitcast_f16`, `bitcast_bf16`, `bitcast_observed` | `bitcast_wrong_half` |
| D18 | `merge_poison_removed`, `bitcast_poison_kept`, `undef_part_kept`, `undef_part_narrowed` | `merge_poison_added`, `extract_poison_added`, `insert_poison_added`, `bitcast_poison_added`, `undef_part_expanded` |
| D19 | `llvm_and_s96`, `llvm_or_s96`, `llvm_xor_s96`, `llvm_extract_s32_s64_offset32`, `llvm_insert_s64_s32_offset16`, `narrow_insert_s128`, `crossing` | None |
| D20 | None | `llvm_and_s96_swapped`, `llvm_and_s96_wrong_part`, `llvm_extract_s32_s64_offset32_low`, `llvm_insert_s64_s32_offset16_mask`, `narrow_insert_s128_wrong` |

The `llvm_*` pairs are functions of `legalize-and.mir`, `legalize-or.mir`,
`legalize-xor.mir`, `legalize-extract.mir` and `legalize-insert.mir` in
`llvm/test/CodeGen/AMDGPU/GlobalISel` at the model pin, before and after the
legalizer. The registers are new. `narrow_insert_s128` has the parts that
`narrowScalarInsert` makes. The wrong pairs exchange parts, use a wrong part or a
wrong mask.

Three checks compare the definitions with a reference that uses strings of bits and
nothing of the pipeline:

| Test | Compared | Widths |
| --- | --- | --- |
| `Semantics` | The Python executor | All values of each operand of at most 6 bits. Limit and sample values of wider operands, up to 128 bits |
| `Rendered` | The Lean text of the function theorem, evaluated by Lean, with poison | The same forms. All values of each operand of at most 4 bits. Limit and sample values of wider operands |
| `Import` | The keys and types of the MIR import, and the forms outside the model | 16, 32, 64, 96 bits |
| `Evaluator` in `test_region_alignment.py` | The Python executor with the Lean evaluator of the worker, random values with poison | 8 to 64 bits |

The projected graphs in `region-core/conformance/SA01` and `SA04` have the digest
of the opcode table in `profileRef`. `tests/region_fixtures.py` wrote them again.
Nothing else in them changed.

```sh
PYTHONPATH=tests:region-core/tests python3 -B -S -m unittest -v test_bits
```

## LLVM source

The audit read these files at the model pin
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

| Subject | Source |
| --- | --- |
| Operand and result types | `llvm/include/llvm/Target/GenericOpcodes.td` |
| Shapes, offsets and bitcast types | `llvm/lib/CodeGen/MachineVerifier.cpp`: cases `G_BITCAST`, `G_MERGE_VALUES`, `G_UNMERGE_VALUES`, `G_EXTRACT`, `G_INSERT` |
| Narrow forms | `llvm/lib/CodeGen/GlobalISel/LegalizerHelper.cpp`: `narrowScalarExtract`, `narrowScalarInsert`, `lowerExtract`, `lowerInsert` |
| Bitcast keeps the bits | `llvm/docs/LangRef.md`, `bitcast .. to` |

## Limits

- Scalar integers and scalar floating-point bit patterns only. Pointer bitcasts are
  `unmodeled-type`. [vectors.md](../phase27/vectors.md) and
  [vector-operations.md](../phase27/vector-operations.md) define the forms with integer vectors.
- `G_MERGE_VALUES` has at most 64 operands, the limit of `Decode.instruction`.
- The strategy `fields` uses the budget of `semantics`: at most 32 nodes and 4 inputs.
  A larger local statement can stay `UNKNOWN`.
- The definitions hold for each width. The function proofs use the widths above, but
  not each instruction at each width.
