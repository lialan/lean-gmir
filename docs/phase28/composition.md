# Memory across regions, and the identity of the memory model

This document gives the evidence for composition (28D05), loops (28D06), refusals (28D07), a real
function whose only output is memory (28D11), and the identity of the memory model with its isolation
(28D08, 28D12, 28D13). [memory.md](memory.md) gives the meaning of an access and of the contract.

The tests are [test_composition.py](../../tests/test_composition.py),
[test_memory_kernel.py](../../tests/test_memory_kernel.py) and
[test_memory_model.py](../../tests/test_memory_model.py).

## Identity of the memory model

`region_memory.MODEL` is the only definition, with `OBSERVED` for `observed` and `LAYOUT` for `layout`. Each entry changes what
a claim means. [architecture.md](architecture.md) defines `observation`, `alias`, `validity` and `bytes`.

| Entry | Value |
| --- | --- |
| `model`, `modelVersion` | `sequential`, 3 |
| `scope` | One execution context runs the complete function |
| `interference` | No other agent changes a byte that the function reads, or sees an intermediate state. This is a condition of the claim. It is no fact about global or local memory. |
| `observed` | Each byte of each address space at a return. Only a pair whose effects all have a model has it |
| `stores` | Spaces 0, 1 and 4 are one memory with equal addresses. Spaces 3 and 5 are each their own. A frame object is its own. |
| `constants` | A byte that space 4 can read is not writable through space 0 or 1 while the function runs. |
| `aliases` | Ranges can overlap unless their addresses show the opposite. Only a frame object without an escape is separate. |
| `objects` | Both sides start with equal permissions. An access without a permission is undefined. |
| `copies` | A copy with a partly undefined source makes its complete destination undefined, and no claim depends on equal ranges of an inline copy ([bulk.md](bulk.md)) |
| `layout` | From the data layout of both modules. A claim needs matching `little-endian` or `big-endian` layouts |

The contract also has `spaces`, `pointers` (the width of the pointers of each space), `frames` and
`premises`. The target configuration is in `target` and in the digests of the two profiles.

| Document | Where the identity is |
| --- | --- |
| `ComparisonContract/v1`, revision 10 | `memory`. The schema lists the only permitted value of each entry of `MODEL` and of `observed`. |
| Semantic profile | The suffix `+sequential-memory-v3`, for each pair with a memory effect, also if the effect has no model |
| Semantic key of a claim | The digest of the complete contract |
| Region pairs and local statements | `contractHash` and `profile` |
| `MemoryComposition/v1`, revision 9 | `model`, the digest of the memory part. The renderer of the Lean text and strict replay compare it. |
| `MemoryComposition/v1`, revision 6 | `model`, the digest of the memory part. The renderer of the Lean text and strict replay compare it. |
| `EvidenceManifest/v1`, revision 5 | `memoryModel`. Null says that the pair has no memory contract. It does not say that the pair has no memory effect. |

Strict replay derives the contract again from the stored MIR and from the model of the checker. Then
it compares each part. So evidence of another model, or of an earlier revision, gives no verdict.

A concurrent model needs another `model`, `scope` and `interference`, and another revision of the
schema. No sequential proof or refutation then has its contract.

## Choices of the old side

A refutation must consider each result that the old side permits. A choice of the old side can have very many values: a load of one
byte into 32 bits has 24 high bits without a rule, so 2 ^ 24 results. Stage D adds two ways for this. Both are theorems, and the search
only proposes the registers.

- **Refutation.** The kernel proves that the old side refines a program with one result for each large choice, and that the new
  side is no refinement of this program (`MemoryProgram.not_refines_through` in [MemoryUnread.lean](../../GMIR/MemoryUnread.lean)).
  This needs readers that ignore the free bits, for example a mask, a truncation or a comparison.
- **Proof.** [MemoryChoice.lean](../../GMIR/MemoryChoice.lean) has `fill`, which selects one value for all high bits of a load, and `dead`
  and `fadeBytes`, for a register or a byte that is poison on the old side. The target can then have each value.

The pairs `choice_*` and `poison_*` of [free_cases.py](../../tests/free_cases.py) have the results. In three of them
each reader needs all high bits or two different choices (`choice_two`, `choice_shared_wrong`, `choice_mixed`), and in `choice_two_loads` another access is between
the choice and its reader. They have no verdict.

## Real functions with memory as their only output

### Selection of an element

The fixture `tests/gmir/fixtures/memory-only-kernel` is one run of LLVM's `AMDGPUPreLegalizerCombiner`
on the test `prelegalizer-combiner-shuffle.mir`. Its provenance has the command, the digest of each file
and what is known about the compiler: the capture does not name it, and its output is the one that the
LLVM test expects at 4991ea572754. In the function `shuffle_vector_to_copy`, the old side loads `<8 x s16>` from
local memory, selects the element 4 and stores it. The pass loads only this element.

- The unchanged output of the pass is proved.
- With another element (`value`), another address of the store (`address`) or a larger alignment
  (`alignment`), the function is refuted.
- Strict replay accepts each of the four.

The function has a `G_IMPLICIT_DEF` of 128 bits that nobody reads. A refutation enumerates each
execution of the source, so this instruction alone would need `2 ^ 128` of them.
[MemoryUnread.lean](../../GMIR/MemoryUnread.lean) proves that a choice without a reader can be removed
before the enumeration. `region_unread.py` proposes the registers, and Lean refuses a wrong list.

### Load, arithmetic, store

LLVM made the fixture `tests/gmir/fixtures/load-compute-store` from the IR in its `input.ll`. The provenance has the
commands and the digest of `llc`. Both functions use global memory. `load_compute_store` stores `16 * byte + 3`,
and the pass makes one `G_ZEXTLOAD` of the load and the extension. `add_twice` stores `word + 7 + 9`, and the pass adds 16.

- The unchanged output of the pass is proved for both functions.
- With another constant (`value`), another address of the store (`address`) or a sign extension
  (`extension`), the function is refuted by a byte of the memory.
- Strict replay accepts each result.

The combine of `(word + 7) * 8` into `(word << 3) + 56` is correct and has no proof: no rule of the memory proofs
multiplies a sum.

## Ledger

P is proved, R is refuted, G is no verdict. The names are pairs of
[composition_cases.py](../../tests/composition_cases.py). The expected results were written before the
first run. One changed after it: `copy_then_load_tested` is correct and has no verdict.

| Item | Evidence | Status |
| --- | --- | --- |
| 28D05 | `chain`, `chain_mask_later`, `diamond`, `copy_then_load`, `fill_then_load` P. `chain_byte`, `diamond_byte` R by one byte with equal results, `chain_value`, `chain_none`, `copy_then_load_wrong` R | closed |
| 28D06 | `loop_none`, `loop_one`, `loop_three`, `loop_bounded`, `loop_after`, `loop_copy` P. `loop_one_less`, `loop_one_more`, `loop_none_one`, `loop_one_none`, `loop_bounded_less`, `loop_bounded_more`, `loop_other_*` R | closed |
| 28D07 | `past_*`, `gone_*`, `kept_*` G for 16 effects, each with its reason. A call and an assembly text that can read and write memory are two of them | closed |
| 28D08 | Object, space, offset, memory operand, alignment, order and guard: `test_a_changed_effect_is_refused`. Alias facts: `test_a_changed_fact_is_refused`. Visible range, object and byte order: `test_a_claim_can_not_get_another_model`. Initial memory: `test_a_changed_entry_state_is_refused` | closed |
| 28D09.1 | Combiner: `memory-only-kernel` and `load-compute-store` P and R | closed |
| 28D09.2 | Legalizer: `bulk-legalizer`, six functions P and six changed ones R ([bulk.md](bulk.md)) | closed |
| 28D09.3 | `test_memory_acceptance.OtherTarget`: three functions of AArch64 with memory, no verdict, with a reason. The scope decision of the user permits this | closed |
| 28D10 | [acceptance.md](acceptance.md) | closed |
| 28D11 | `Compute` P for two functions and five R, `Kernel` P and three R, each with strict replay | closed |
| 28D12 | `test_the_model_is_in_each_document`, `test_each_entry_is_a_part_of_the_identity`, `test_the_schema_has_no_other_model` | closed |
| 28D13 | `test_a_checker_with_another_model_refuses_the_evidence`, `test_a_claim_can_not_get_another_model`, `test_a_composition_of_another_model_is_refused`, `test_a_hidden_access_stays_in_the_evidence`, `test_an_unknown_effect_is_never_a_calculation`, `test_a_changed_effect_is_refused`; the summary in `test_summary.py` | closed |

## Commands

```sh
python3 tests/test_composition.py
python3 tests/test_memory_kernel.py
python3 tests/test_memory_model.py
```
