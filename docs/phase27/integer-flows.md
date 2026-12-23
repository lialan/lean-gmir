# Integer flows: wide values, barriers and real transformations

This document has the parts of package B that are not in [scalar-forms.md](scalar-forms.md) and
[fields-and-fixed-point.md](fields-and-fixed-point.md). It also has the list of the acceptance cases 27B01 to 27B18.

## Merge and unmerge

- A merge and an unmerge have 2 to 64 pieces. The old limit of 8 pieces was a limit of the local statement
  (`read_rewrite` in integration/mir.py and `Pieces` in GMIR/Decode.lean). It was no rule of LLVM.
- The Legalizer tests of LLVM have a merge of 12 pieces (`test_merge_s96_s8_...`).
- A merge of 65 pieces is rejected. A statement has at most 16 inputs, so more pieces must be literals or parts of
  one register.

## Words

A Legalizer splits a wide sum or difference into 32-bit words with a carry or a borrow.
[WordFolds.lean](../../GMIR/WordFolds.lean) gives one linear equation for each word and has the tactic `wordFold`.
[words.py](../../integration/words.py) selects the statements. The strategy is untrusted: the kernel checks each proof.

The strategy covers `G_ADD`, `G_SUB`, `G_UADDO`, `G_USUBO`, `G_UADDE` and `G_USUBE` with merges, unmerges,
truncations and zero extensions, up to 128 bits. It is linear, so it does not prove a wide product. It also proves
a merge of the parts of one unmerge if there are more than eight parts.

`G_SADDE` and `G_SSUBE` against the exact sum at a larger width use the lemmas `exactAdd` to `exactSubLoss` of the same
file, in the strategy `pairs`.

## Operations with a short lowering

[_special.py](../../integration/families/_special.py) with the lemmas of [SpecialFolds.lean](../../GMIR/SpecialFolds.lean) proves
the averages, the saturating truncations, the three-way comparisons, `G_CTLS` and the carry-less products against the
sequences of basic operations. A carry-less product must have a literal as its second operand. This strategy is also
untrusted.

## Constant fold barrier

`G_CONSTANT_FOLD_BARRIER` has the value of its operand. GenericOpcode.md gives it "no other semantics". The model renders
it as a copy. It keeps poison, so it is not a freeze.

This is a statement about values. The same document tells combines not to look through the barrier. A PROVED verdict for
a pair that removes a barrier does not permit a pass to remove it. The tool does not check this rule of the passes.

## Real transformations

| Input | Origin | Evidence |
|---|---|---|
| Combiner | `tests/gmir/fixtures/24.0.0git/combine-binop`: the untouched dumps before and after `amdgpu-postlegalizer-combiner` | 16 changed functions, 15 of them PROVED. One mutant for each of 9 functions, all REFUTED |
| Legalizer, capture | `tests/gmir/fixtures/24.0.0git/legalizer-integer`: the untouched files and dump frames of one run of `-run-pass=legalizer` on gfx1250 | 18 changed functions, 10 of them PROVED. One mutant for each of 9 functions, all REFUTED |
| Legalizer, chain of carries | `tests/gmir/fixtures/24.0.0git/legalizer-carry`: the same for the LLVM test `legalize-add.mir` | 7 changed functions, 5 of them PROVED: `test_add_s96`, `test_add_s24`, `test_add_s33`, `test_add_v2s32` and `test_add_v4s16`. The mutant of `test_add_s96` with one wrong carry operand is REFUTED |
| Legalizer, recorded | `tests/gmir/fixtures/legalizer`: complete functions of the LLVM tests with the recorded output of `-run-pass=legalizer` | 14 functions, 9 of them PROVED. 9 mutants, all REFUTED |

The two captures are the evidence for 27B18. `gmir offline` compares their files with the dump frames of the pass and
records the identity of the compiler. The README files of
[legalizer-integer](../../tests/gmir/fixtures/24.0.0git/legalizer-integer/README.md) and
[legalizer-carry](../../tests/gmir/fixtures/24.0.0git/legalizer-carry/README.md) give each function without a proof.

The recorded output is the text in the `CHECK` lines, not a dump. It adds the chain of borrows (`sub_s96`) and
the large merges, which the captures do not have. Its
[README](../../tests/gmir/fixtures/legalizer/README.md) gives the source, the limits and the five functions without a
proof. A mutant changes one operand, opcode or literal.

## Independent comparisons

`tests/test_scalar_domains.py` compares the compiled Lean evaluator, the executor and a reference on exact integers.
[scalar-domains.json](scalar-domains.json) has the widths and the number of samples, poison results and undefined
executions for each operation:

- `complete`: all 256 pairs of operands of each binary operation at 4 bits, and all 256 operands of each unary operation at
  8 bits, with poison for each operand. The merges, extensions, extractions and assertions have these sizes too. A fixed-point
  operation has them for each legal scale, each rounding direction and both readings of a result at the edge. `G_BSWAP` has no
  legal form at 8 bits, so it has all 65536 operands at 16 bits.
- `limits`: the values next to each limit at 7, 24, 32, 64 and 128 bits, also for the two operations with a quotient and a
  remainder. The counts are 0, 1, w - 1, w and w + 1.
- `choices`: `G_IMPLICIT_DEF`, `G_FREEZE` and `G_ANYEXT` at 8 bits, with each permitted result.

`test_each_mandatory_opcode_has_a_domain` calculates the widths and the numbers of samples again. A domain with a smaller width
or with fewer samples fails. The compiled evaluator does not have each operation. `otherLean` in the record names the test that
compares the Lean text of the other ones.

`Reference` in `tests/test_integer_flows.py` interprets the MIR text of the wide and real pairs. The counterexample of
each kernel refutation is a counterexample there too. If the source has a choice, no choice gives the result of the target
(`permitted`).

## The input of the production tests

[legal_pairs.py](../../tests/legal_pairs.py) writes the text of each generated pair. A snapshot is from before the legalizer, so an
operation on 4 or 8 bits is legal there. The function and its entry block declare each physical register that the function
reads. MachineVerifier of LLVM accepts both sides of each pair (`Verified`, and `batch_b.py inputs`). The captures of real passes stay
untouched.

## Acceptance cases

The scope of each production row is a function verdict of `gmir diff` or `gmir offline`, with strict replay.
[batch-b.md](batch-b.md) is the record of the run of all cases.

| Case | Evidence |
|---|---|
| 27B01 | `Inventory` and `Pinned` in test_scalar_pairs.py, test_scalar_forms.py. Batch B has a proof and a refutation of each opcode: `G_BITCAST` in bit_cases.py (`bitcast_f32`, `bitcast_wrong_half`), `G_SREM` in division_cases.py. The pairs of the three `G_ASSERT_*` opcodes are in join_cases.py |
| 27B02 to 27B04 | test_fields.py, test_bcore_semantics.py. A size from a branch or a join: `*_guarded_size*` and `*_joined*` in field_cases.py |
| 27B05 to 27B07 | `Production`, `Rounding` and `RoundingMeaning` in test_fixed_point.py, test_bcore_semantics.py |
| 27B08 | The `icmp_*`, `scmp_*` and `ucmp_*` pairs of scalar_cases.py, test_scalar_domains.py. The wide results and conditions, `samesign`: test_truths.py |
| 27B09 | The rotate and funnel pairs of scalar_cases.py, the counts in test_scalar_domains.py |
| 27B10 | The `ct?z*` pairs of scalar_cases.py in both directions (`_back`), `Pinned` |
| 27B11, 27B12 | scalar_cases.py, test_scalar_domains.py |
| 27B13 | test_multi_result.py, the ten operations with a wide carry in test_truths.py, and `live_*`, `second_result_*`, `sadde*`, `ssube*` in wide_cases.py |
| 27B14 | `pieces_*`, `add_i128*`, `sub_i128*` in wide_cases.py, `add_s96`, `sub_s96` in legalizer_cases.py, test_bits.py |
| 27B15 | `barrier_*` in wide_cases.py, and the section about the barrier above |
| 27B16 | `test_a_wrong_width_is_an_error` and the legal forms in test_scalar_forms.py, test_flags.py, `samesign_*` and `unpredictable_*` in truth_cases.py |
| 27B17 | test_scalar_domains.py, test_bcore_semantics.py, test_bits.py, test_multi_result.py |
| 27B18 | `Combiner`, `RealLegalizer` and `RealCarry` in test_integer_flows.py, on untouched captures. `Legalizer` adds the recorded functions |

## Limits

These correct pairs have no proof. They never get a wrong verdict.

- A wide product as 32-bit products, and a saturating sum of two words.
- A carry-less product of two registers.
- `test_or_mask_hi_with_merge_unmerge` of the Combiner input. The local statement has no proof.
- A `G_ANYEXT` whose high bits become a part of a chain of words, or that has arithmetic before the mask that removes them.
- A refutation needs every choice of the source. The search ends if there are more than about a thousand
  choices, so a wrong pair with a 16-bit or 32-bit choice in the source has no verdict.
- A fixed-point target that always takes one rounding direction.

## Run the tests

    python3 tests/test_scalar_domains.py
    python3 tests/test_integer_flows.py Reference
    python3 tests/test_integer_flows.py Wide Legalizer RealLegalizer RealCarry Combiner
    python3 tests/test_fixed_point.py RoundingMeaning Rounding
    python3 tests/test_scalar_pairs.py Pinned
    python3 tests/test_truths.py
    python3 tests/test_range_facts.py
    python3 tests/test_special_folds.py
