# Pre-ISel verification · Bvec

[Stage record](results-Bvec.json) · [Frozen inventory](coverage.json) · [Acceptance](acceptance.md)

**CI pending.** The primary population has 4,098 changed functions, including
1,419 fixed-vector functions. History has 516 changed functions, including 124
fixed-vector functions. Use the primary fixed-vector denominator for the 95%
target. The CI benchmark writes every ID, diagnostic and first blocker in
`functions.jsonl` and the totals in `summary.json`. Only strictly replayed
function decisions count. Bint owns the 98% integer target. Both populations
retain the frozen classifications, including overlaps and unchanged controls.

## Reproduction

Before changing the product, I matched the six named corpus sources to the
archived history and reconstructed each vector endpoint in both populations.
The row numbers in the stage record are the zero-based indices for the
[single-function commands](baseline.md#ci-reproduction). Each population has
17 changed and three unchanged pairs across these four files.

| Origin | Vector pairs per population | Reason for checking |
| --- | ---: | --- |
| combine-shl-from-extend-narrow.prelegal | 3 | Zero shifted by 16 after extension, then two shifts by 2 with masks 0x3fff and 0x3fffffff. The latter uses ANYEXT. |
| postlegalizer-combiner-buildvector-identities | 7 | Three half-word identities, two unchanged controls and two free high lanes. |
| postlegalizer-combiner-trunc-bitcast-buildvector | 6 | Recover low bits and shifted parts, including a retained second user and changes in operand order. |
| postlegalizercombiner-select | 4 | Same or different results of unmerge, select of arbitrary lanes and one unchanged control. |

`combine-shift-imm-chain-shlsat` and `combine-binop-s64-with-s32-mask`
have scalar endpoints only. The separate historical
`combine-shift-of-shifted-logic-shlsat/ushlsat_and_2` retains its mandatory
REFUTED expectation. The pre-merge diagnostic on row 3573 at `ac1f3b39502b`
(`v2s16_undefhi`) reported UNSUPPORTED with no choice plan for block 0.
The new theorem for its saved graphs elaborated with only propext,
Classical.choice and Quot.sound. The CI table determines actual product
outcomes for these rows.

## Proof boundary

The fixed-vector reader retains the existing lane definitions, shared
undefined-register reads and little-endian regrouping. Both bitcasts and
explicit merges and unmerges can use containers through v16s64. The merge
arity comes from the scalar family. Ordinary
lane widths and arithmetic limits are unchanged. The existing VectorOp,
LaneOp, LanePair and Cast lowering theorems cover construction, truncation,
extract, insert, shuffle, split, concatenate, arithmetic and bit transport.

After ordinary composition, refutation, realignment and contextual proofs,
a pure returning block can use
`ChoiceProgram.refinesOn_of_jointReturn`. For each admissible entry and each
complete target choice stream, the source needs one stream for the whole
return. A forwarded source pick can use the corresponding target result.
A single pick feeding several lanes gets one value. Unmatched coins use
the default zero, which permits zero extension of an ANYEXT. Lean checks
all uses, the return kind, locations, widths and each lane under Refines.
A poison lane grants freedom only at its own observation. Slice identities
apply to defined packed words. The theorem requires both programs to
return and gives no proof on a trap. Deterministic programs use the
`Program.withChoices_refinesOn` equivalence.

The fallback does not handle general control flow, memory, FP, total
correctness or instructions needing a separate range proof. Existing
strategies remain available. A failed witness leaves the earlier result
intact. Search and replay check the LLVM revision against both graphs even
if local limits prevented a statement. Strict replay rebuilds the document and checks
the exact RefinesOn proposition with the recorded EntryContract. There is
no new input assumption. LLVM vector elements are independent of EXEC
lanes. No claim covers concurrent execution.

## Regression and independent checks

The matrix includes `test_preisel_vectors.Production` through the vectors
family. It checks MachineVerifier on both sides, function verdicts, strict
replay and a resealed witness edit. It exercises v2/v3/v4/v8/v16, 512-bit
bitcast and explicit pack round trips, swapped pieces, an unpinned operation
above the local budget, split/concat order, correlated truncations, the historical
masked shifts and negative controls. The independent interpreter evaluates
the checked counterexamples. Named regressions and universal Lean lemmas
replace sampling. The existing vector, vector_ops and vector_flow modules
check structural operators, lowering, mixed poison, arithmetic, real LLVM
passes and mutants. Reproduce the CI job list from the repository root with

```bash
PYTHONPATH=tests:region-core/tests python3.13 -B -S tests/matrix.py jobs 'test_(preisel_vectors|vector|vector_ops|vector_flow)'
```

The archived phase 2.7 batch stays intact. Its comparison now requires
function proofs for truncated addition by 65536, masked addition without
carry, packed XOR, round trip, rotate/shuffle, high-half extraction and
the two real free-high cases. Physical entry lanes must be defined under
the existing entry contract. The interpreter still checks the prior
out-of-contract poison examples. Internally produced partial poison in
`c15_poison_spreads_back` and `c15_same_group_is_poison_back` remains open
under AMB.BITCAST_PARTIAL_POISON. The refuter still rejects a witness
depending on the ambiguous spread of poison on the target.

## Independent packing bridge

The following standalone file checks the low-half pack against the arithmetic
primitive and the ISA mirror at the revisions in the stage record. It adds
no Lake dependency or selected instruction. With both read-only projects
built for Lean 4.37.0, set ARITH and ISA to their roots and run

```bash
mkdir -p .build/phase25/Bvec
file=.build/phase25/Bvec/VectorPackBridge.lean
sed -n '/^```lean$/,/^```$/p' docs/pre-isel/limitations-Bvec.md | sed '1d;$d' > "$file"
LEAN_PATH=".lake/build/lib/lean:$ARITH/.lake/build/lib/lean:$ISA/.lake/build/lib/lean" lean "$file"
```

```lean
import GMIR.VectorComposition
import RjIsa.Logic.Cdna5.Auto.SaluLanes

open GMIR RjIsa.Logic.Cdna5.Auto

theorem buildTruncPack (a b : BitVec 32) :
    mergeStep 16 (resizeVal false (.val a))
      (resizeVal false (resizeVal (w := 16) false (.val b)) : Value 32) =
        .val (RjArith.Scalar.packLL a b) := by
  have lo : (a.setWidth 16).setWidth 32 = a &&& 65535 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth, BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 16).symm
  have hi : (b.setWidth 16).setWidth 32 <<< 16 = b <<< 16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    simp [h, show i - 16 < 16 by omega]
    rfl
  simp only [resizeVal_val, mergeStep_val, Bool.false_eq_true, ite_false, RjArith.Scalar.packLL,
    BitVec.ushiftRight_zero, lo, hi]
  rfl

theorem packFrame (a b : BitVec 32) (c : Bool) (r : BitVec 32)
    (eq : mergeStep 16 (resizeVal false (.val a))
      (resizeVal false (resizeVal (w := 16) false (.val b)) : Value 32) = .val r) :
    RjArith.Api.rj_arith_s_pack_ll_b32_b16 (SShape.s2.frame a b c) = .ok (SShape.s2.out (r, 0)) := by
  rw [buildTruncPack] at eq
  cases eq
  exact mirrorS_s_pack_ll_b32_b16 a b c

#print axioms packFrame
```
