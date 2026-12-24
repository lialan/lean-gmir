# Phase 2.9: frozen scope of the floating-point work (29G01 to 29G05)

This page is the entry to the freeze of Phase 2.9. The stage defines the scope, the expected results and the references.
It adds no operation to the product and no verdict.

| File | Content |
| --- | --- |
| [ledger.json](ledger.json) | The one ledger of the phase: 58 IDs with 216 cases, their expected results, their status, the numeric vectors, the draft markers and the known defects of the base |
| [forms.json](forms.json) | The legal forms: opcode, format, lanes, subtarget condition, flags, environment, format evidence and open points |
| [captures.json](captures.json) | The answers of a real AMDGPU legalizer for each concrete form |
| [arithmetic.md](arithmetic.md) | Comparison, classes and basic arithmetic in production (29B01 to 29B09) |
| [fused.md](fused.md) | `G_FMA`, `G_FMAD`, minimum and maximum in production (29B10 to 29B13), and the evidence of batch B |
| [fastmath.md](fastmath.md) | The fast-math flags in production (29C08 to 29C15), the facts of 29C07, and the refusal of approximate operations (section E) |
| [assets.md](assets.md), [arith-build.json](arith-build.json) | The arithmetic assets of the two projects, their owners, the build and the axioms |
| [freeze.py](freeze.py), [arith_build.py](arith_build.py) | The check of these files, and the build of the arithmetic library |
| [float_captures.py](../../tests/float_captures.py), [float_reference.py](../../tests/float_reference.py), [float_reject_cases.py](../../tests/float_reject_cases.py), [test_float_inventory.py](../../tests/test_float_inventory.py) | Captures, independent reference, rejection cases, tests |

## Identity

| Item | Value |
| --- | --- |
| Stage base | `c7b6d980c8b2b49da5d8336c82a0f115148454dc`. It has Phase 2.6 and the stage 27-Modular. No other stage of Phases 2.7 and 2.8 is accepted at this point |
| LLVM model pin | `37a1706d0eac1774701a0a44d9fb4fa542f56fde`, from `GMIR/Worker.lean` |
| lean-rj-arith | `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`, built with Lean 4.37.0 |
| Compiler of the captures | `57ec09d1ec11c77d7bc14fa10a38539094a93e78`, Release with assertions |

**Limit.** No `llc` of the pin was available, so the captures come from a different revision. `captures.json` compares the 16
source files that decide the answers. Ten are identical. For each of the others the key `difference` gives the change. No
difference is in a rule or an operation of this phase.

The preparatory inventory was an input only. Each citation was checked again on this base. The two blocking findings of its
review are corrected: the six vector forms of `G_FCMP` with an `i32` result are in the matrix, and a citation without
`file`, `line` or `text` is an error. `test_each_missing_or_wrong_entry_is_an_error` has both cases.

## Forms (29G03)

| Status | Forms | Meaning |
| --- | --- | --- |
| mandatory | 822 | In the denominator of the phase. The verifier accepts the form, and a legalizer that fails later is no reason to leave it out |
| version-inapplicable | 9 | Eight `bf16` forms of `G_FMINNUM_IEEE` and `G_FMAXNUM_IEEE`: no code of the pin makes them, and no subtarget completes them. One vector `G_FCONSTANT`, which the verifier rejects |
| ambiguous | 33 | The type `s16` names no format. The answer is always "no verdict" |
| deferred | 2 | An `i1` source, outside the matrix |

- Each concrete form has two more properties. `origin` is `ir-translator` if the IR translator makes the form from LLVM IR,
  and `mir` if only a pass or a MIR file can have it. `legalizes` is false if no AMDGPU subtarget completes the form.
- 94 forms complete on no subtarget. 86 of them are mandatory, and 68 of these come from the IR translator: `bf16` in
  `G_FDIV`, `G_SITOFP`, `G_UITOFP`, `G_FPTOSI_SAT` and `G_FPTOUI_SAT`. Their claims use the MIR before the legalizer.
- `captures.json` has 7470 answers: 830 forms on nine subtargets. The expected end of each form comes from the rule text. For
  608 answers of `bf16` forms the text gave no certain end, and the first captures decided them.
- `G_FCOPYSIGN` has two types. The matrix has each pair of a magnitude format and a sign format, with equal lanes. For the
  pairs of `f16` and `bf16` the pinned compiler stops with an assertion. The rule text gave this end before the capture.
- `G_FPEXTLOAD` and `G_FPTRUNCSTORE` have no AMDGPU rule. They stay mandatory as target-neutral MIR, because the assignment
  requires them and the verifier accepts them. The AMDGPU evidence uses the split form.
- `f64` and `bf16` vectors stay mandatory, although the assignment names only `f16` and `f32` vectors.
- The mode of a function selects the action of `G_FMAD` and of the minimum and maximum operations. `MODES` in
  `float_captures.py` has these cases.

### Environment

`environmentValues` has the permitted values of each dimension: the denormal modes for input and for output, the `f32` pair,
the rounding, `strictfp`, the IEEE bit and the completeness of the record. A value is `modeled` or `refused`. The key
`environment` of an opcode names the operand side that gives the input mode, the side that gives the output mode, and the
pair (base or `f32`) for each pair of types. The input mode and the output mode are independent, so a form that uses both has
each combination. A dynamic mode, an unknown spelling, or two sources that differ gives no verdict. `freeze.py` fails if one
of these entries is absent.

### Attributes

| Class | Attributes |
| --- | --- |
| Input contract | The denormal modes for input and output, the IEEE mode, the default rounding, no `strictfp` |
| Operation permission | `nsz`, `arcp`, `contract`, `afn`, `reassoc`, and the free sign and payload of a NaN result |
| Poison condition | `nnan`, `ninf`, `nneg` on `G_UITOFP`, and `G_FPTOSI` or `G_FPTOUI` out of range |

The `f32` pair of `denormal_fpenv` applies to `f32` only. `f16`, `f64` and `bf16` use the base pair
(`Function::getDenormalMode`).

### Open points

`openPoints` in `forms.json` has the sources, the decision and, where possible, the smallest case.

| Point | Decision |
| --- | --- |
| `G_FMA` in `bf16` | Open. LangRef defines the operation by IEEE 754, and `bf16` is no IEEE format. LLVM rounds one time with packed `bf16` instructions and two times through `f32`. For `0x3f88 * 0x3f88 + 0x2180` the results are `0x3f91` and `0x3f90` |
| −0 and +0 in `G_FMINNUM` and `G_FMAXNUM` | Open. `GenericOpcodes.td` and LangRef differ |
| A signaling NaN in the same operations | Open. The same two sources differ |
| Extra NaN payloads of AMDGPU | Open. LangRef gives no set |
| Input mode of a `bf16` operand that is extended to `f32` | Open. The documents give the base pair, and the lowering uses integer operations that flush nothing. With `preservesign` for the input, `0x0001` gives `0x00000000` or `0x00010000`. The same point covers a conversion from `f64` to `bf16`, because its lowering has an `f32` value ([floats.md](../families/floats.md)) |
| Output flush of `G_FCANONICALIZE` with the input mode `ieee` | Open. Two texts of the pin differ |
| `G_FCANONICALIZE` of `bf16` in a denormal mode of `bf16` or `f32` | Refused. The path through `f32` has three flushes of a result ([floats.md](../families/floats.md)). Stage 29-D owns it |
| Denormal modes in the minimum and maximum operations | Open. The operand is flushed, or it is not. `FPEnv.flushed` has the two readings. A `bf16` operation is refused, as `G_FCANONICALIZE` ([fused.md](fused.md)) |
| One rounding for the basic `bf16` operations | Closed. The `f32` path gives the same result for operands in `bf16`. This is not valid for a conversion |
| Conversion to `bf16` through `f32` | Closed: one rounding. Two ordinary roundings are wrong. The `f64` value `0x3ff0100008000000` gives `0x3f81`, and through `f32` it gives `0x3f80` |
| `G_FMA` in `f16` through `f32` | Closed: one rounding. The path of `gfx600` rounds two times, so it is a candidate for a refutation |

An open point is a parameter of the model. A proof and a refutation must hold for each value of it. If the answer depends
on the value, there is no verdict.

## Formats and rejections (29G02)

| Type of an FP operand | Decision |
| --- | --- |
| `f16`, `bf16`, `f32`, `f64` | The type names the format. The IR translator prints it for each of the 716 forms that have an IR operation |
| `s32`, `s64` | One format of the matrix has this width. Accept the type only on an FP operation |
| `s16`, `i16`, and lanes or a memory type of 16 bits without a format | No verdict |

`float_reject_cases.py` has the pairs for a missing format, an ambiguous width, a memory type without a format, missing
attributes, different attributes, a dynamic mode and `strictfp`. No later stage may give them a verdict. At this base the
product has no floating-point operation in function claims, so most reasons are `unmodeled-opcode`. The stage that adds an
operation must keep the test and give the specific reason.

A lost flag and a changed flag are different cases.

| Case | Result | Test |
| --- | --- | --- |
| A snapshot lost a flag that the pass log has for the same side | `PAIR_UNVERIFIED`, "snapshot differs from its dump frame", no function verdict | `test_a_capture_that_lost_a_flag` |
| A graph or a stored snapshot of the evidence lost a flag | Strict replay rejects it and names the graph | `test_evidence_that_lost_a_flag` |
| The source and the target have different flags | A change of the function. A later stage can prove or refute it | `test_a_flag_is_a_change` |

### Known defects of the base

This stage changes no semantics. `baseDefects` in the ledger names the stage that corrects each defect. Its key `fixed` has the
tests of a correction. Stage 29-A corrected 1, 3 and the conversions `G_FPEXT` and `G_FPTRUNC` of 2.

1. `gmir verify FILE` gives `REFUTED` for this permitted rewrite. LangRef permits an unchanged NaN. Stage 29-A.

   ```text
   inputs %x:_(f16)

   %e:_(f32) = G_FPEXT %x
   %r:_(f16) = G_FPTRUNC %e
   ret %r

   =>

   ret %x
   ```

2. The same command reads `s16` as `f16`, so it gives `REFUTED` or `PROVED` where no format is known. Stages 29-A and 29-C
   corrected it.
3. `gmir diff` gives `NO_GMIR_CHANGE` for equal bodies with different `denormal_fpenv` attributes. This is no proof, but it hides
   the change. Stage 29-A (29A11).

## Historical case and references (29G04)

The historical NaN case is `prelegalizer-combiner-fptrunc_fpext`, function `fptrunc_fpext_v2s16_to_v2s32_to_v2s16`, from the corpus of
Phase 2.5.

| Item | Value |
| --- | --- |
| SHA-256 of `before.mir` | `b257af8b19973edab45619f79caa746c4bc927cd6b3cb1dca7be59d7f7a8f77b` |
| SHA-256 of `after.mir` | `2668bb77d99e6338b9e6ebb739d4fcf4e94150df785f84950e1faf9094347565` |
| History | The old engine gave `REFUTED` with one NaN encoding. Phase 2.5 gives `UNSUPPORTED` |
| Expected | No verdict, because the lanes are `s16`. With `f16` lanes the combine is a refinement, also for 0x7c01 and 0x7e01, and the opposite direction is not |

| Reference | Scope | Independent of |
| --- | --- | --- |
| `tests/float_reference.py` | All arithmetic, conversions, comparisons and classes, in four formats, with exact fractions. No NaN payload | Each production module, Lean, and the host arithmetic |
| The host processor, by Python | `f64`, `f32` and `f16` arithmetic, `f64` FMA | The first reference |
| `oracle/round_ref` of lean-rj-arith | Rounding in four formats | The Lean evaluator |
| `oracle/host_ieee` of lean-rj-arith | `f32` and `f64` arithmetic, by the host C compiler | The Lean evaluator. It is the same processor as the second reference, so the two are not independent of each other |

No reference decides a NaN payload, a denormal mode or a flag. Those results come from the text of the pin. A production
module must not import a reference.

## Memory contract (29G05)

The contract of Phase 2.8 is not accepted at this base. `memoryInterface` in the ledger freezes what this phase needs: exact
bytes, a joint observation of registers and memory from one execution, refused effects, and a named interference assumption.
`G_FPEXTLOAD` is the load and `G_FPEXT`, and `G_FPTRUNCSTORE` is `G_FPTRUNC` and the store. There is no second storage
model. The confirmation of the reuse has the status `WAITS FOR 2.8`, and stage 29-Dcore closes it.

Only 29D05 to 29D08 need memory. 29A01 to 29C15, 29D01 to 29D04, 29D09 and 29D10 can proceed without it.

## Markers of the drafts

`waits` in the ledger has the 63 places of the `WAITS FOR` markers in the merged drafts, commit
`e382a4f7154c7889ebf4de14bd4a76f835390aea`. `freeze.py --drafts CHECKOUT` reads this commit from the Git objects and compares the
file, the line and the text of each marker.

| Marker | State | Closed by |
| --- | --- | --- |
| 2.6 C2 | Stale: the base has it. The operations must go to the production entry points | 29-A (8), 29-B (9), 29-C (10) |
| 2.7 A, 2.7 | Stale when the formal stage 27-A is accepted | 29-C (8), 29-B (1) |
| 2.9 A3 | Closed inside the phase | 29-A (9) |
| 2.9 C1 | Closed inside the phase | 29-C (1) |
| 2.9 D1, 2.9 D2 | Valid. D2 has no atomic operations | 29-Dcore (9 and 2) |
| 29G, a source for `bf16` fused operations | Closed here with the first open point | 29-G (2) |
| 27 C | A marker of Phase 2.8 about vector stores | Not a part of this phase (4) |

`openForms` in the ledger has the forms that a formal stage found open and gave to a later stage. A comparison, an arithmetic
operation, `G_FMA`, `G_FMAD` or an operation with a fast-math flag in another denormal mode than the default one has no verdict, and
stage 29-Dcore closes it. Stage 29-D closes `G_FCANONICALIZE` and the minimum and maximum operations of `bf16` in such a mode, and
the functions that need a fact and a rewrite of a flag.

## Rules for the later stages

- A stage changes only its own items of the ledger. It gives evidence for each case. P and R need a strict replay.
- A changed expected result needs an entry in `changes` with the source. This stage has four entries.
- `freeze.py` has the list of required cases for each ID. A case that is absent is an error.
- Approximate operations (section E of the assignment), strict operations and concurrent effects are classified and refused.
- New operations go into family modules ([families.md](../families.md)).

## Commands

```sh
python3 -I docs/phase29/freeze.py                       # reads the pinned Git objects
python3 -B docs/phase29/arith_build.py CHECKOUT NEW_DIRECTORY
python3 -B tests/float_captures.py LLC
GMIR_TEST_FLOAT_REQUIRED=1 GMIR_TEST_FLOAT_LLC=LLC PYTHONPATH=tests:region-core/tests python3 -B -S -m unittest test_float_inventory
```
