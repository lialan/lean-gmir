# Copies, moves and fills of a fixed length

This document gives the meaning of `G_MEMCPY`, `G_MEMCPY_INLINE`, `G_MEMMOVE`, `G_MEMSET`
and `G_MEMSET_INLINE` in the theorem about a whole function (Phase 2.8, D1), and
the proof rules for them. The claim is about one execution context, with the assumption
`interference: no-other-agent` ([memory.md](memory.md), [composition.md](composition.md)).

The tests are [test_bulk.py](../../tests/test_bulk.py),
[bulk_cases.py](../../tests/bulk_cases.py), [test_free.py](../../tests/test_free.py) with
[free_cases.py](../../tests/free_cases.py) (each frozen length and space), and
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
has no proof (`partly-undefined-copy`). A `G_PHI` and a `COPY` make no poison value, so a vector that comes through a join is no such source
if its operands are none. A refutation does not need this rule, because the new side
of a counterexample reads no poison byte.

### Equal ranges of an inline copy

LangRef has two answers for equal ranges of `llvm.memcpy.inline`: no overlap is permitted, and the behavior is that of
`llvm.memcpy`, which permits equal ranges (the row `bulk-copy-inline-equal` of [coverage.json](../phase26/coverage.json)). No
verdict depends on them. `region_bulk.reading` removes the case of equal ranges from the test on the side for which it would help
the verdict: the new side of a proof, and the old side of a refutation. A copy between ranges that are known to be equal has no
verdict. The theorem `CopyTest.program_runs` has both tests (`strict`).

A flat pointer has the meaning that it has in an ordinary access ([architecture.md](architecture.md)).

### No verdict

The operation stays in the graph as an effect without a model, and the reason is
`unmodeled-bulk-operation`: a length that is not constant or is more than 128, `G_BZERO` (AMDGPU has no rule for it), a size of a memory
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
| `overlap` | The old side has a copy whose ranges always overlap in a part, so it is undefined and the block needs no more proof ([MemoryOverlap.lean](../../GMIR/MemoryOverlap.lean)) |
| `between` | Some new loads run before an old store. This is the expansion of a move, where each load comes first |
| `forgetChoice`, `newSite` | A choice on one side only, for example an unused `G_IMPLICIT_DEF` ([MemoryVector.lean](../../GMIR/MemoryVector.lean), [MemorySites.lean](../../GMIR/MemorySites.lean)) |

## Output of the Legalizer

The fixture `tests/gmir/fixtures/bulk-legalizer` is one run of LLVM's `Legalizer` for AMDGPU on the IR in its `input.ll`
([test_bulk_legalizer.py](../../tests/test_bulk_legalizer.py)). Six expansions are proved: `copy_word`, `copy_local`,
`copy_inline`, `move_word`, `fill_word` and `fill_zero`. With one changed operand each of them is refuted. Strict replay
accepts all twelve.

Two expansions of the same run are correct and have no verdict. Stage D records both as exclusions of the frozen scope:

- `copy_two_accesses`: the second address is `inbounds G_PTR_ADD`. This flag needs the object of the pointer
  ([pointers.md](pointers.md)), so each expansion with more than one access has this limit. The row `ptradd-inbounds` of
  [coverage.json](../phase26/coverage.json) is `deferred`, because the assignment moves the extent of an object to a later phase.
- `copy_constant`: the load is `dereferenceable invariant`. An ordinary load with these attributes has the same gap
  ([loads.md](loads.md)). `invariant` is a promise about each other access to the bytes, and no row of the frozen inventory has it.

## Limits

- A copy with a partly undefined source is weaker than in LangRef (see above). So a proof does not cover the defined bytes of such an
  entry state. Stage D keeps this: each report row with a copy has `memory-copies:partly-undefined-source-undefines-destination` in `assumptions`.
- A pair with an inline copy between unknown ranges on the new side has no proof, also if the old side has the same copy.
- `words_to_copy`, `move_up_bytes` and `move_down_bytes` are correct pairs without a proof. The new
  side has a test, or stores before its last load, and no rule shows that this is safe.
- `split_copy` is a correct pair without a proof: one copy of 8 bytes becomes two copies of 4, each with its own test. No rule removes a
  test from the new side with a test of another length. In local memory the ranges need no test, and `split_copy_local` is proved.
- `copy_then_load_tested` is a correct pair without a proof: the facts of the two cases do not go to
  the next block. A copy without a test has no such limit (`copy_then_load`).

## Ledger of 28D01 to 28D04

P is proved, R is refuted, G is no verdict, T is a theorem or a statement in `RegionBulk.lean`. This table has the pairs of
`bulk_cases.py`, and `free_cases.ID` maps the pairs of stage D (28D01, 28D02, 28D04) to the same items. The
expected results were written before the first run. Three changed after it, and `bulk_cases.py` names them.

| Item | Evidence |
| --- | --- |
| 28D01 | Guard bytes T (`moved`). `copy_word`, `copy_two`, `copy_four`, `copy_vector`, `copy_five`, `copy_seven`, `copy_inline`, `copy_inline_local`, `copy_inline_plain`, `copy_local`, `copy_constant`, `copy_itself`, `copy_loaded`, `copy_frame*`, `copy_path` P. `copy_first_byte`, `copy_last_byte`, `copy_short`, `copy_long`, `copy_behind*`, `copy_moved`, `copy_deleted`, `copy_aligned`, `copy_inline_byte`, `copy_path_always` R. `copy_inline_new`, `copy_inline_equal`, `copy_inline_itself`, `unsure_*` G |
| 28D02 | Both examples T. `move_up`, `move_down`, `move_words` P. `move_up_wrong`, `move_down_wrong`, `move_*_bytes_wrong`, `move_words_early` R |
| 28D03 | The test T. `move_to_copy` R with an overlap that the source permits. `copy_to_move`, `move_to_copy_known`, `move_to_copy_local` P. `words_to_copy_overlap` R |
| 28D04 | The bytes T. `fill_word`, `fill_five`, `fill_bytes`, `fill_known`, `fill_zero`, `fill_inline`, `fill_loaded` P. `fill_value`, `fill_short`, `fill_long`, `fill_inline_long`, `fill_before` R. `nothing_*` P with a null pointer and with an address that is not aligned, `nothing_read`, `nothing_one` R. `unknown_*` G |

An interpreter that copies byte after byte ([byte_model.py](../../tests/byte_model.py)) checks each P and R.

## Commands

```sh
lake build
lake env lean tests/RegionBulk.lean
python3 tests/test_bulk.py
python3 tests/test_bulk_legalizer.py
```
