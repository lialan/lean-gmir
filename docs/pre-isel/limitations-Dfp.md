# Pre-ISel verification of exact floating point

Dfp uses trunk `ac1f3b39502bcf491fcd8046c313b309c5101e0a`. The Stage A
inventory, exclusions, expectations and denominators are unchanged. The primary
population has 643 changed exact FP functions among 4098 changed functions.
The history population has 165 among 516. Coverage and strict replay are
**CI pending**. There was no baseline function table in the stage inputs.

## Audit and reproduction

The [Stage A job](baseline.md) writes `functions.jsonl`. Every changed
exact FP row without a function decision carries `exactFPCause` beside
`firstBlocker`, the original ID, input hashes and diagnostics. This includes
history and opcode controls. To read the audit from the extracted CI artifact,
run the following command.

```sh
jq -r 'select(.exactFPCause) | [.population,.id,.verdict,.exactFPCause,.firstBlocker] | @tsv' functions.jsonl
```

| First obstacle | Phase 2.9 audit and Dfp treatment |
| --- | --- |
| format | The reader stored scalar payload widths and restored only single definitions. Each explicitly typed part now keeps its own format, including the second result used after legalization. |
| semantics | The [form ledger](../phase29/forms.json) already names all Dfp computations. Typed split and merge now use the existing bit operations. Unknown effects, approximate operations and other opcodes without a contract remain visible. |
| environment | Reuse the IR and machine mode consistency check in `float_env.read`. Preserve the input and output modes in the proof. Dynamic modes, strict operations, incompatible IEEE settings and ambiguous intermediate bf16 flushes remain gaps. |
| proof search | Unary target sites on constants now use `FPOp.exact` for every choice. This closes the missing rule for the finite 0x3c01 round trips. A target-dependent extra NaN payload cannot be justified by one choice. |
| composition | Match a second canonicalization with the same format and modes against a surviving fact, also between sequential accesses. Region-only answers, missing observations and failed evidence collection do not establish function claims. Collection errors still fail CI. |

The cause is a diagnosis of the first reported obstacle. A function can have
more than one obstacle. A generic unknown without a narrower diagnostic is
assigned to proof search. The job never infers a decision from these labels.

## Format evidence and semantics

At LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`, see
`MachineVerifier.cpp` for G_MERGE_VALUES and G_UNMERGE_VALUES and
`LegalizerHelper.cpp` for scalarization. The captured MIR is authoritative.
A typed COPY preserves the LLT. A PHI has the printed destination LLT and
transfers bits along the original edges. A bitcast preserves bits and its
destination supplies the new interpretation. A build or split uses the
declared element or part types in definition order. A wider scalar joins
low parts first. Changing lane widths requires a known little-endian layout.
Neither the register name, an adjacent function, a literal spelling, nor a
type at the other endpoint of a pass determines how to interpret s16.
For example, 0x3c00 is one as f16 and 1/128 as bf16. The historical untyped
round trip and untyped scalarized lanes stay refused.

Dfp reuses the [Phase 2.9 semantics](../phase29/formats.md).
The [existing arithmetic bridge](../phase29/ArithmeticBridge.lean) checks
the integer square root against RjArith.Float.Exact.
The compatible Lean 4.37.0 reference revisions inspected were
lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` and
lean-rj-isa `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`.
Dfp introduces no target primitive or dependency. The independent bit-field
proof in `GMIR/FPCanonical.lean` covers the four supported encodings,
arbitrary NaN sign and payload policies, poison and both signed zeros.
Repeating a choice witnesses only the source-to-target simulation needed for
`new_refines_old`. The rule cannot introduce a new independent choice.

The frozen `llvm/legalize-fadd/legalizer/test_fadd_bf16` regression checks
the original scalar addition and both vector lanes after legalization. The
capture retains its S_NOP with an implicit operand. This check establishes
the type and order of both split results. It makes no function claim for
that observation. The production pairs exercise the same split with physical
return values, including omission of the sign change on just the high lane.

The floats family schedules `test_dfp` through `tests/matrix.py`. It checks
the mandatory positive and negative inventory against the Phase 2.9 production
tables. The original suites retain the separate FMA and FMAD results for
0x3f800001, 0x3f7ffffe, 0xbf800000 (0xa8800000 fused and +0 separately),
signed zeros, NaN choices, fast-math permissions, comparisons, classes,
saturating conversions and vectors. Named regressions and general Lean
proofs replace sampling. Each memory claim assumes no other agent interferes
in the single execution context. The model does not infer privacy from the
address space. Volatile, atomic, barrier and unknown effects remain refused.

For the focused CI job run `python3.13 -B -m unittest test_dfp` with the
matrix environment and `tests`, `integration` and `region-core/python`
on PYTHONPATH. Close verifies both sides with `GMIR_LLC` at `37a1706d` and
retains the separate Phase 2.9 compiler check at `57ec09d1`.
