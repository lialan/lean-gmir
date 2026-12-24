# Acceptance batch B of Phase 2.7

[batch_b.py](../../tests/batch_b.py) makes this file from [batch-b.json](batch-b.json). Nobody edits it.
The state column gives the reference for the named tests and Lean files. See [stage D](acceptance.md#post-p0-candidate) for the current run.
[scalar-forms.md](scalar-forms.md), [fields-and-fixed-point.md](fields-and-fixed-point.md),
[integer-flows.md](integer-flows.md) and [truths.md](../families/truths.md) explain the cases. Each result has the scope of the
production function, and strict replay accepted it. The record has the names of all cases. This table has their numbers.
MachineVerifier of LLVM accepts each input.

P is a function proof, R is a refutation, G is a case that must have no verdict, T is a general theorem and I is the
captured run. `batch_b.py check` decides P, R, G and I, and compares the input of each refutation with an interpreter.
T needs [RegionScalars.lean](../../tests/RegionScalars.lean), [RegionReading.lean](../../tests/RegionReading.lean) and
[RegionRange.lean](../../tests/RegionRange.lean). The named tests check refusals and semantic cases.
The [domain counts](scalar-domains.json) describe the historical run.

| ID | State | Outcomes | Proved | Refuted | No verdict | Theorems | Tests |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 27B01 | PASS | PRGI | 240 | 172 | 39 | - | `test_scalar_forms.Forms`, `test_scalar_pairs.Inventory`, `test_bits.Functions` |
| 27B02 | PASS | PRGTI | 39 | 45 | 96 | `GMIR.ChoiceProgram.inRange_of_rangesOK`, `GMIR.EachSim.region` | `test_bcore_semantics.Oracle` |
| 27B03 | PASS | GTI | 0 | 0 | 64 | `RegionRange.bound_too_large` | `test_fields.Forms` |
| 27B04 | PASS | PRI | 29 | 33 | 0 | - | `test_fields.Meaning`, `test_fields.Forms` |
| 27B05 | PASS | PRGTI | 20 | 22 | 28 | `RegionRange.product`, `RegionRange.product_too_large` | `test_fixed_point.Meaning`, `test_fixed_point.RoundingMeaning` |
| 27B06 | PASS | PRGTI | 20 | 34 | 2 | `RegionRange.quotient`, `RegionReading.quotient_overflow` | `test_fixed_point.Meaning`, `test_fixed_point.RoundingMeaning`, `test_fixed_point.Standalone` |
| 27B07 | PASS | PRI | 35 | 49 | 0 | - | `test_fixed_point.RoundingMeaning`, `test_bcore_semantics.Oracle` |
| 27B08 | PASS | PRGTI | 58 | 37 | 15 | `RegionScalars.truth_values`, `RegionScalars.truth_needs_the_bound`, `GMIR.TruthFolds.sltSame` | `test_truths.Reference`, `test_truths.Reader`, `test_shared_choices` |
| 27B09 | PASS | PRI | 16 | 7 | 0 | - | `test_scalar_domains` |
| 27B10 | PASS | PRGI | 6 | 10 | 2 | - | `test_scalar_domains` |
| 27B11 | PASS | PRGI | 24 | 21 | 18 | - | `test_scalar_domains` |
| 27B12 | PASS | PRGI | 19 | 17 | 6 | - | `test_scalar_domains` |
| 27B13 | PASS | PRGTI | 91 | 70 | 11 | `GMIR.TruthFolds.umulLoss`, `GMIR.TruthFolds.smulLoss`, `GMIR.WordFolds.exactAddLoss`, `GMIR.WordFolds.exactSubLoss` | `test_multi_result.Semantics` |
| 27B14 | PASS | PRGTI | 56 | 43 | 5 | `GMIR.WordFolds.addSpec`, `GMIR.WordFolds.subSpec`, `RegionScalars.carry_of_the_low_word` | `test_bits.Import` |
| 27B15 | PASS | PRI | 7 | 2 | 0 | - | - |
| 27B16 | PASS | PRI | 44 | 32 | 0 | - | `test_scalar_forms.Forms`, `test_flags.Production` |
| 27B17 | PASS | - | 0 | 0 | 0 | - | `test_scalar_domains`, `test_bcore_semantics`, `test_bits.Semantics`, `test_multi_result.Semantics` |
| 27B18 | PASS | PRGI | 41 | 19 | 50 | - | `test_integer_flows.RealLegalizer`, `test_integer_flows.RealCarry` |

## The real passes (27B18)

| Capture | Changed functions | Proved | No proof | Refuted mutants |
| --- | --- | --- | --- | --- |
| [combine-binop](../../tests/gmir/fixtures/24.0.0git/combine-binop) | 16 | 15 | `test_or_mask_hi_with_merge_unmerge` | 9 |
| [legalizer-integer](../../tests/gmir/fixtures/24.0.0git/legalizer-integer) | 18 | 10 | `add_i8`, `add_nuw_i8`, `ashr_i8`, `freeze_i8`, `lshr_i8`, `mul_i8`, `shl_i8`, `sub_i8` | 9 |
| [legalizer-carry](../../tests/gmir/fixtures/24.0.0git/legalizer-carry) | 7 | 5 | `test_add_s7`, `test_add_v3s16` | 1 |

1265 cases: 7 NO_COMPARABLE_GMIR, 24 NO_GMIR_CHANGE, 558 PROVED, 465 REFUTED, 81 REGIONS_PROVED, 14 REGIONS_REFUTED, 26 UNKNOWN, 90 UNSUPPORTED.
