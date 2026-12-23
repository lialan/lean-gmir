# Copies, moves and fills of a fixed length

This document gives the meaning of `G_MEMCPY`, `G_MEMCPY_INLINE`, `G_MEMMOVE`, `G_MEMSET`,
`G_MEMSET_INLINE` and `G_BZERO` in the theorem about a whole function (Phase 2.8, D1), and
the proof rules for them. The claim is about one execution context, with the assumption
`interference: no-other-agent` ([memory.md](memory.md), [composition.md](composition.md)).

The tests are [test_bulk.py](../../tests/test_bulk.py),
[bulk_cases.py](../../tests/bulk_cases.py) and
[RegionBulk.lean](../../tests/RegionBulk.lean).

## Meaning

`integration/region_bulk.py` (trusted) writes each operation as ordinary accesses. So there is
one semantics of memory. `n` is the length in bytes.

| Operation | Instructions | Theorem in [MemoryBulkSpec.lean](../../GMIR/MemoryBulkSpec.lean) |
| --- | --- | --- |
| Move | One load of `n` bytes, one store of `n` bytes. The load is complete before the store starts, so the ranges can overlap. | `move_runs` |
| Copy | A test, then the instructions of a move. The test is undefined if the ranges have some but not all bytes in common. | `CopyTest.program_runs`, `CopyTest.permits_iff` |
| Fill | One store of the repeated byte | `fill_runs`, `fillValue_byte` |
| Length 0 | None. The pointers can be null, poison or not aligned. | |

- The range comes from the length operand. The memory operands of these opcodes have the size 1
  for each length (`IRTranslator.cpp:2608`), so only the alignment and the address space come from
  them.
- A copy has no test if the ranges are in different memories, if one address is a frame object
  that the other one can not reach, or if both addresses have a known distance without an overlap.

### An undefined byte in the source

LangRef copies each byte alone. The instructions here make the complete destination poison if one
byte of the source is poison. The expansion of LLVM loads 4, 8 or 16 bytes as one value, so it does
the same, and with the bytes alone it would have no proof. The contract states this as `copies`.

The program itself can make one part of the source poison and know when this happens. A claim would
then say too much. `region_bulk.partly_undefined` finds each such source function, and the function
has no proof (`partly-undefined-copy`). A refutation does not need this rule, because the new side
of a counterexample reads no poison byte.

### No verdict

The operation stays in the graph as an effect without a model, and the reason is
`unmodeled-bulk-operation`: a length that is not constant or is more than 128, a size of a memory
operand that is neither 1 nor the length, an attribute without a model, or two parts of one frame object
that overlap or have an unknown distance. A volatile operation gives `volatile-effect`.

## Rules

They are in [MemoryBulk.lean](../../GMIR/MemoryBulk.lean).

| Rule | Use |
| --- | --- |
| `passed` | The old side ran the test, so the test is true |
| `safe` | The new side has a test that the old side has passed |
| `cases` | One proof of the rest of the block for equal ranges, and one for ranges without a common byte |
| `distant` | The ranges of a passed test, and their parts, have no common byte |
| `rewrite` | The store writes the bytes that are there already: a copy of a range to itself |
| `between` | Some new loads run before an old store. This is the expansion of a move, where each load comes first |
| `forgetChoice`, `newSite` | A choice on one side only, for example an unused `G_IMPLICIT_DEF` ([MemoryVector.lean](../../GMIR/MemoryVector.lean), [MemorySites.lean](../../GMIR/MemorySites.lean)) |

## Limits

- A copy with a partly undefined source is weaker than in LangRef (see above). Stage D decides whether the claim about such an
  entry state must also cover the defined bytes.
- `words_to_copy`, `move_up_bytes` and `move_down_bytes` are correct pairs without a proof. The new
  side has a test, or stores before its last load, and no rule shows that this is safe.
- `copy_then_load_tested` is a correct pair without a proof: the facts of the two cases do not go to
  the next block. A copy without a test has no such limit (`copy_then_load`).

## Ledger of 28D01 to 28D04

P is proved, R is refuted, G is no verdict, T is a theorem or a statement in `RegionBulk.lean`. The
expected results were written before the first run. Three changed after it, and `bulk_cases.py` names them.

| Item | Evidence |
| --- | --- |
| 28D01 | Guard bytes T (`moved`). `copy_word`, `copy_two`, `copy_four`, `copy_vector`, `copy_five`, `copy_seven`, `copy_inline`, `copy_local`, `copy_constant`, `copy_itself`, `copy_loaded`, `copy_frame*`, `copy_path` P. `copy_first_byte`, `copy_last_byte`, `copy_short`, `copy_long`, `copy_behind*`, `copy_moved`, `copy_deleted`, `copy_aligned`, `copy_path_always` R |
| 28D02 | Both examples T. `move_up`, `move_down`, `move_words` P. `move_up_wrong`, `move_down_wrong`, `move_*_bytes_wrong`, `move_words_early` R |
| 28D03 | The test T. `move_to_copy` R with an overlap that the source permits. `copy_to_move`, `move_to_copy_known`, `move_to_copy_local` P. `words_to_copy_overlap` R |
| 28D04 | The bytes T. `fill_word`, `fill_five`, `fill_bytes`, `fill_known`, `fill_zero`, `fill_loaded` P. `fill_value`, `fill_short`, `fill_long`, `fill_before` R. `nothing_*` P with a null pointer and with an address that is not aligned, `nothing_read`, `nothing_one` R. `unknown_*` G |

An interpreter that copies byte after byte ([byte_model.py](../../tests/byte_model.py)) checks each P and R.

## Commands

```sh
lake build
lake env lean tests/RegionBulk.lean
python3 tests/test_bulk.py
```
