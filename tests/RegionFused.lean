import GMIR.FPFusedRules
import Lean.Elab.Tactic.ElabTerm

/-!
G_FMA, G_FMAD, the minimum and maximum operations, and a product with two uses, in complete functions
(Phase 2.9, B3, 29B10 to 29B13).

Each program is the import of one side of a pair of tests/fused_cases.py. A `Case` contains the proof of its
claim, so the table `cases` has no pair without a proof. tests/test_region_fused.py compares the table with the
import and with the expected results.

A claim is one of three:

* `some true`: the new function refines the old one for EACH `FPEnv`.
* `some false`: it does so for NO `FPEnv`.
* `none`: it does so for one `FPEnv` and not for another. The sources of the pin do not agree about G_FMINNUM and
  G_FMAXNUM, so there is no verdict (GMIR/FPExtreme.lean).

The observation is always the bits of the result registers.
-/

namespace RegionFusedTest
open GMIR RegionCore

open Lean in
/-- `rfl` without a test in the elaborator. The kernel makes the test. -/
elab "kernel_rfl" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  let type ← instantiateMVars (← g.getType)
  let some (α, a, _) := type.eq? | throwError "not an equation"
  g.assign (mkApp2 (.const ``Eq.refl [← Meta.getLevel α]) α a)
  return []

/-! ## Programs -/

/-- The number of `$vgpr k`, or of `$vgpr(2k)_vgpr(2k+1)` for 64 bits. -/
def loc (w k : Nat) : Nat :=
  if w = 64 then 11284602078294203126497964593 + 562949953421314 * k else 41190471791152 + k

def inputs (w n : Nat) : List Inst := (List.range n).map fun k => ⟨w, k, .input (loc w k)⟩
/-- Register `r` is the first result. With `s` there is a second one. -/
def one (w r : Nat) : List Inst := [⟨w, loc w 0, .input r⟩]
def two (w r s : Nat) : List Inst := [⟨w, loc w 0, .input r⟩, ⟨w, loc w 1, .input s⟩]
def det (A : List Inst) : List FPInst := A.map fun i => .base (.det i)
def body (w n : Nat) (A : List FPInst) (O : List Inst) : List FPInst := det (inputs w n) ++ (A ++ det O)
def seen (w m : Nat) : List (Nat × Nat) := (List.range m).map fun k => (w, loc w k)
/-- A function with `n` arguments and `m` results. -/
def function (w n m : Nat) (A : List FPInst) (O : List Inst) (direct : A.all FPInst.direct = true := by fp_direct) : FPProgram :=
  ⟨[⟨body w n A O, .ret "fixture-end" (seen w m)⟩], rfl, FPBlock.direct_one
    (FPInst.direct_append (FPInst.direct_det _) (FPInst.direct_append direct (FPInst.direct_det _)))⟩

/-! ## The form of a claim -/

def Claim (expected : Option Bool) (old new : FPProgram) : Prop :=
  match expected with
  | some true => old.Refines new
  | some false => old.Refuted new
  | none => (∃ env, (old.at env).Refines (new.at env)) ∧ ∃ env, ¬ (old.at env).Refines (new.at env)

structure Case where
  name : String
  expected : Option Bool
  old : FPProgram
  new : FPProgram
  holds : Claim expected old new

/-! ## Proofs -/

theorem plain {D D' : Rel} {A B : List Inst} (h : InstsSim D A B D') : FPSim D [] (det A) (det B) D' [] := by
  have s := (FPSim.base (F := []) (ChoicesSim.det h)).forget
  rwa [List.map_map, List.map_map] at s

/-- One result register gets related values. -/
theorem moved {D D' : Rel} {A B : List Inst} {ins : List (Nat × Nat × Nat)} {o : Nat × Nat × Nat}
    (same : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) []) o.1 o.2.1 =
      symExec B (initSym (ins.map fun x => (x.1, x.2.2)) []) o.1 o.2.2)
    (ok : regionOK D A B ins [] [] [o] D' = true) : FPSim D [] (det A) (det B) D' [] :=
  plain (.region (regionRule_refl same) ok)

/-- Registers 0 to 8 have different meanings on the two sides. -/
def after (pairs : List (Nat × Nat × Nat)) : Rel := { kill := 0x1ff, pairs := pairs }

theorem refines_at {env : FPEnv} {w n m : Nat} {A B : List FPInst} {O O' : List Inst} {ins outs : List (Nat × Nat × Nat)}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true}
    (first : InstsSim {} (inputs w n) (inputs w n) {})
    (valid : ChoiceValid (compileAll env A) (compileAll env B) ins outs)
    (ok : fpRegionOK {} A B ins outs (after outs) = true) (last : FPSim (after outs) [] (det O) (det O') (after []) [])
    (term : termOK (fun _ => {}) (after []) (.ret "fixture-end" (seen w m)) (.ret "fixture-end" (seen w m)) = true) :
    ((function w n m A O da).at env).Refines ((function w n m B O' db).at env) := by
  refine FPProgram.refines_at_of_block (D := after []) ?_ term
  have s := ((plain first).choices env).append ((ChoicesSim.fpRegion valid ok).append (last.choices env))
  simpa only [body, compileAll, List.flatMap_append] using s

theorem seen_all {to tn : Regs} : ∀ {os : List (Nat × Nat)},
    SeenAll (os.map fun (w, r) => ⟨w, r, to w r⟩) (os.map fun (w, r) => ⟨w, r, tn w r⟩) →
      ∀ o ∈ os, GMIR.Refines (to o.1 o.2) (tn o.1 o.2)
  | [], _, _, mem => by cases mem
  | p :: os, h, o, mem => by
    rcases List.mem_cons.1 mem with rfl | mem
    · obtain ⟨⟨_, _, r⟩, _⟩ := h; exact r
    · exact seen_all h.2 o mem

/-- `ms` is one target execution. No source execution allows its results. -/
theorem differs {env : FPEnv} {w n m : Nat} {A B : List FPInst} {O O' : List Inst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} (z : Regs) (ms : List Nat) (tn : Regs)
    (new : fpRun env (body w n B O') ms z = some tn)
    (old : ∀ ns, ∃ to, fpRun env (body w n A O) ns z = some to ∧
      ¬ ∀ o ∈ seen w m, GMIR.Refines (to o.1 o.2) (tn o.1 o.2)) :
    ¬ ((function w n m A O da).at env).Refines ((function w n m B O' db).at env) := by
  refine FPProgram.not_refines_of_block z ⟨ms, tn, _, new, rfl, fun ns => ?_⟩
  obtain ⟨to, run, no⟩ := old ns
  exact ⟨to, _, run, rfl, fun h => no (seen_all h.2)⟩

theorem ne_val {w : Nat} {x y : Value w} {a b : BitVec w} (hx : x = .val a) (hy : y = .val b) (ne : a ≠ b) :
    ¬ GMIR.Refines x y := by
  rintro r; rw [hx, hy] at r; exact ne r

def entry (w : Nat) (vs : List Nat) : Regs := entryRegs (vs.zipIdx.map fun (v, k) => (w, loc w k, v))

theorem single_in : FPFormat.single ∈ FPFormat.all := by decide
theorem double_in : FPFormat.double ∈ FPFormat.all := by decide

/-! ## 29B10 and 29B11: fused and separate operations -/

abbrev ONE : Nat := 0x3f800000
abbrev TWO : Nat := 0x40000000
abbrev QUIET : Nat := 0x7fc00000
abbrev SIGNALING : Nat := 0x7f800001
abbrev MINUS : Nat := 0x80000000

/-- `%0 * %1 + %2`, with one instruction or with two. -/
def fusedF (k : FPFused) (f : FPFormat) : FPProgram := function f.width 3 1 [.fused k f 3 0 1 2] (one f.width 3)
def separateF (f : FPFormat) : FPProgram := function f.width 3 1 (mulAdd f 4 3 0 1 2) (one f.width 4)
def const (x : Nat) : FPProgram := function 32 0 1 [litInst 32 0 x] (one 32 0)
def const3 (k : FPFused) (x y z : Nat) : List FPInst :=
  [litInst 32 0 x, litInst 32 1 y, litInst 32 2 z, .fused k .single 3 0 1 2]
def constF (k : FPFused) (x y z : Nat) : FPProgram := function 32 0 1 (const3 k x y z) (one 32 3)
/-- `%0 * 1 + z`. -/
def withOne (k : FPFused) (z : Nat) : FPProgram :=
  function 32 1 1 [litInst 32 1 ONE, litInst 32 2 z, .fused k .single 3 0 1 2] (one 32 3)
def same : FPProgram := function 32 1 1 [] (one 32 0)

/-- The operands of 29B10 for each format. -/
theorem fuse_to_fma : (separateF .single).Refuted (fusedF .fma .single) := fun _ =>
  differs (entry 32 [0x3f800001, 0x3f7ffffe, 0xbf800000]) [] _ rfl fun _ => ⟨_, rfl, fun h =>
    ne_val (a := 0#32) (b := 0xa8800000#32) (by kernel_rfl) (by kernel_rfl) (by decide) (h (32, loc 32 0) (by decide))⟩
theorem fuse_to_fma_f64 : (separateF .double).Refuted (fusedF .fma .double) := fun _ =>
  differs (entry 64 [0x3ff0000000000001, 0x3feffffffffffffe, 0xbff0000000000000]) [] _ rfl fun _ => ⟨_, rfl, fun h =>
    ne_val (a := 0#64) (b := 0xb970000000000000#64) (by kernel_rfl) (by kernel_rfl) (by decide)
      (h (64, loc 64 0) (by decide))⟩
theorem split_fma : (fusedF .fma .single).Refuted (separateF .single) := fun _ =>
  differs (entry 32 [0x3f800001, 0x3f7ffffe, 0xbf800000]) [] _ rfl fun _ => ⟨_, rfl, fun h =>
    ne_val (a := 0xa8800000#32) (b := 0#32) (by kernel_rfl) (by kernel_rfl) (by decide) (h (32, loc 32 0) (by decide))⟩
theorem fmad_to_fma : (fusedF .fmad .single).Refuted (fusedF .fma .single) := fun _ =>
  differs (entry 32 [0x3f800001, 0x3f7ffffe, 0xbf800000]) [] _ rfl fun _ => ⟨_, rfl, fun h =>
    ne_val (a := 0#32) (b := 0xa8800000#32) (by kernel_rfl) (by kernel_rfl) (by decide) (h (32, loc 32 0) (by decide))⟩
theorem fma_to_fmad : (fusedF .fma .single).Refuted (fusedF .fmad .single) := fun _ =>
  differs (entry 32 [0x3f800001, 0x3f7ffffe, 0xbf800000]) [] _ rfl fun _ => ⟨_, rfl, fun h =>
    ne_val (a := 0xa8800000#32) (b := 0#32) (by kernel_rfl) (by kernel_rfl) (by decide) (h (32, loc 32 0) (by decide))⟩

theorem fuse_to_fmad : (separateF .single).Refines (fusedF .fmad .single) := fun env =>
  refines_at (.same (by decide +kernel)) (fmad_fuse_valid (f := .single) (a := 0) (a' := 0) (b := 1) (b' := 1) (c := 2) (c' := 2) (d := 4)
    (d' := 3) (m := 3) (by decide) (by decide) env) (by decide +kernel)
    (moved (ins := [(32, 4, 3)]) (o := (32, loc 32 0, loc 32 0)) rfl (by decide +kernel)) (by decide +kernel)
theorem fuse_to_fmad_f64 : (separateF .double).Refines (fusedF .fmad .double) := fun env =>
  refines_at (.same (by decide +kernel)) (fmad_fuse_valid (f := .double) (a := 0) (a' := 0) (b := 1) (b' := 1) (c := 2) (c' := 2)
    (d := 4) (d' := 3) (m := 3) (by decide) (by decide) env) (by decide +kernel)
    (moved (ins := [(64, 4, 3)]) (o := (64, loc 64 0, loc 64 0)) rfl (by decide +kernel)) (by decide +kernel)
theorem split_fmad : (fusedF .fmad .single).Refines (separateF .single) := fun env =>
  refines_at (.same (by decide +kernel)) (fmad_split_valid (f := .single) (a := 0) (a' := 0) (b := 1) (b' := 1) (c := 2) (c' := 2)
    (d := 3) (d' := 4) (m' := 3) (by decide) (by decide) env) (by decide +kernel)
    (moved (ins := [(32, 3, 4)]) (o := (32, loc 32 0, loc 32 0)) rfl (by decide +kernel)) (by decide +kernel)

theorem arith_value {op : FPArithOp} {f : FPFormat} {x y r : Nat} (nx : f.isNaN x = false) (ny : f.isNaN y = false)
    (value : f.arith op x y = some r) (env : FPEnv) (n : Nat) : arithRun env op f x y n = r := by
  simp only [arithRun, nx, ny, value, Bool.or_self, Bool.false_eq_true, ite_false]

theorem product (env : FPEnv) (n : Nat) : arithRun env .mul .single TWO 0x40400000 n = 0x40c00000 :=
  arith_value (by decide +kernel) (by decide +kernel) (by decide +kernel) env n

theorem exact_run (k : FPFused) (env : FPEnv) (n : Nat) :
    fusedRun env k .single TWO 0x40400000 0x40800000 n = 0x41200000 := by
  cases k with
  | fma =>
    have a : FPFormat.single.isNaN TWO = false ∧ FPFormat.single.isNaN 0x40400000 = false ∧
      FPFormat.single.isNaN 0x40800000 = false := by decide +kernel
    have b : FPFormat.single.fused TWO 0x40400000 0x40800000 = some 0x41200000 := by decide +kernel
    simp only [fusedRun, fmaRun, a, b, Bool.or_self, Bool.false_eq_true, ite_false]
  | fmad =>
    simp only [fusedRun, fmadRun, product]
    exact arith_value (by decide +kernel) (by decide +kernel) (by decide +kernel) env _

/-- 29B11: `2 * 3 + 4` is exact, so the two operations have one result. -/
theorem exact (k k' : FPFused) : (constF k TWO 0x40400000 0x40800000).Refines (constF k' TWO 0x40400000 0x40800000) :=
  fun env => refines_at (.same (by decide +kernel)) (fused_exact_valid (r := 0x41200000) (f := .single) (by decide) (by decide)
    (by decide) (exact_run k) (exact_run k') 0 1 2 3 3 (by decide)
    (by decide) (by decide) env) (by cases k <;> cases k' <;> decide +kernel)
    (moved (ins := [(32, 3, 3)]) (o := (32, loc 32 0, loc 32 0)) rfl (by decide +kernel)) (by decide +kernel)

theorem fold (k : FPFused) {x y z r : Nat} (lx : x < 2 ^ 32) (ly : y < 2 ^ 32) (lz : z < 2 ^ 32)
    (value : ∀ env, fusedRun env k .single x y z 0 = r) : (constF k x y z).Refines (const r) := fun env =>
  refines_at (.same (by decide +kernel)) (fold_fused_valid (f := .single) lx ly lz value 0 1 2 3 0 (by decide) (by decide)
    (by decide) env) (by cases k <;> kernel_rfl)
    (moved (ins := [(32, 3, 0)]) (o := (32, loc 32 0, loc 32 0)) rfl (by decide +kernel)) (by decide +kernel)

/-- 29B11: the constant folder of the pin uses one rounding for G_FMAD too. The result is wrong. -/
theorem fold_fmad_fused : (constF .fmad 0x3f800001 0x3f7ffffe 0xbf800000).Refuted (const 0xa8800000) := fun _ =>
  differs (entry 32 []) [] _ rfl fun _ => ⟨_, rfl, fun h =>
    ne_val (a := 0#32) (b := 0xa8800000#32) (by kernel_rfl) (by kernel_rfl) (by decide) (h (32, loc 32 0) (by decide))⟩

theorem one_neg_zero (k : FPFused) : (withOne k MINUS).Refines same := fun env =>
  refines_at (.same (by decide +kernel)) (fused_keep_valid k single_in 0 0 3 1 2 (by decide) (by decide) (by decide) env)
    (by cases k <;> decide +kernel)
    (moved (ins := [(32, 3, 0)]) (o := (32, loc 32 0, loc 32 0)) rfl (by decide +kernel)) (by decide +kernel)
theorem fma_one_zero : (withOne .fma 0).Refuted same := fun _ =>
  differs (entry 32 [MINUS]) [] _ rfl fun _ => ⟨_, rfl, fun h =>
    ne_val (a := 0#32) (b := 0x80000000#32) (by kernel_rfl) (by kernel_rfl) (by decide) (h (32, loc 32 0) (by decide))⟩

/-! ## 29B13: a product with a second use -/

/-- The product is the first result, and the sum is the second one. -/
def sharedSum : FPProgram := function 32 3 2 (mulAdd .single 4 3 0 1 2) (two 32 3 4)
def sharedFused (k : FPFused) : FPProgram :=
  function 32 3 2 [.arith .mul .single 3 0 1, .fused k .single 4 0 1 2] (two 32 3 4)
/-- The sum is at the place of the product. -/
def lost : FPProgram := function 32 3 2 [.fused .fmad .single 3 0 1 2] (two 32 3 3)

theorem shared_split : (sharedFused .fmad).Refines sharedSum := fun env =>
  refines_at (.same (by decide +kernel)) (fmad_shared_valid (f := .single) (a := 0) (a' := 0) (b := 1) (b' := 1) (c := 2) (c' := 2)
    (m := 3) (m' := 3) (d := 4) (d' := 4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) env) (by decide +kernel)
    (.append (moved (A := one 32 3) (B := one 32 3) (D' := after [(32, 4, 4)]) (ins := [(32, 3, 3)])
      (o := (32, loc 32 0, loc 32 0)) rfl (by decide +kernel))
      (moved (A := [⟨32, loc 32 1, .input 4⟩]) (B := [⟨32, loc 32 1, .input 4⟩]) (ins := [(32, 4, 4)])
        (o := (32, loc 32 1, loc 32 1)) rfl (by decide +kernel))) (by decide +kernel)

/-- The sum of a quiet NaN and 1 is a quiet NaN. -/
theorem sum_quiet (env : FPEnv) (n : Nat) :
    FPFormat.single.quietBit (arithRun env .add .single QUIET ONE (n % 2 ^ FPFormat.single.coins)) = 1 := by
  have p : 0 < 2 ^ (FPFormat.single.frac - 1) := by decide
  have a := (arithRun_nan_iff (env := env) (op := .add) single_in (x := QUIET) (y := ONE) (by decide +kernel)).1
    ⟨n % 2 ^ FPFormat.single.coins, Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩
  have ins : FPFormat.single.nans [QUIET, ONE] = [(1, 0)] := by decide +kernel
  rw [ins] at a
  generalize arithRun env .add .single QUIET ONE _ = y at a
  cases a with
  | preferred s => exact (FPFormat.nan_isNaN single_in s (by decide) p (by simp)).2.2
  | quieting s m => cases List.mem_singleton.1 m; exact (FPFormat.nan_isNaN single_in s (by decide) p (by simp)).2.2
  | unchanged s m ne => cases List.mem_singleton.1 m; exact (FPFormat.nan_isNaN single_in s (by decide) p (by simp)).2.2
  | extra s l _ => exact (FPFormat.nan_isNaN single_in s (by decide) l (by simp)).2.2

/-- 29B13: the target has a quiet product and a signaling sum. In the source the sum uses the product, so a
    quiet product gives a quiet sum. The sum alone is correct (`fuse_to_fmad`). -/
theorem shared_fuse_fmad : sharedSum.Refuted (sharedFused .fmad) := fun env => by
  refine differs (entry 32 [SIGNALING, ONE, ONE]) [0, 0, 0, 0, 4 + 4 * 2 ^ FPFormat.single.coins] _ rfl fun ns => ⟨_, rfl, fun h => ?_⟩
  have product := h (32, loc 32 0) (by decide)
  have sum := h (32, loc 32 1) (by decide)
  let p := BitVec.ofNat 32 (arithRun env .mul .single SIGNALING ONE (ns.tail.tail.tail.headD 0 % 2 ^ FPFormat.single.coins))
  let s := BitVec.ofNat 32 (arithRun env .add .single p.toNat ONE (ns.tail.tail.tail.tail.headD 0 % 2 ^ FPFormat.single.coins))
  have ep : p = 0x7fc00000#32 := Classical.byContradiction fun ne => ne_val (a := p) (by kernel_rfl) (by kernel_rfl) ne product
  have es : s = 0x7f800001#32 := Classical.byContradiction fun ne => ne_val (a := s) (by kernel_rfl) (by kernel_rfl) ne sum
  have q := sum_quiet env (ns.tail.tail.tail.tail.headD 0)
  have en : p.toNat = QUIET := by rw [ep]; rfl
  have low : FPFormat.single.quietBit s.toNat = 0 := by rw [es]; decide +kernel
  simp only [s, en, BitVec.toNat_ofNat] at low
  have keep : ∀ y, FPFormat.single.quietBit (y % 2 ^ 32) = FPFormat.single.quietBit y := by
    intro y
    simp only [FPFormat.quietBit, FPFormat.fraction, FPFormat.single, Nat.reducePow, Nat.reduceSub]
    omega
  rw [keep, q] at low
  cases low

theorem shared_fuse_fma : sharedSum.Refuted (sharedFused .fma) := fun _ =>
  differs (entry 32 [0x3f800001, 0x3f7ffffe, 0xbf800000]) [] _ rfl fun _ => ⟨_, rfl, fun h =>
    ne_val (a := 0#32) (b := 0xa8800000#32) (by kernel_rfl) (by kernel_rfl) (by decide) (h (32, loc 32 1) (by decide))⟩
/-- The second result is correct. The first one is the sum 10 and not the product 6. -/
theorem shared_drop : sharedSum.Refuted lost := fun env =>
  differs (entry 32 [TWO, 0x40400000, 0x40800000]) [] _ rfl fun ns => ⟨_, rfl, fun h =>
    ne_val (a := BitVec.ofNat 32 (arithRun env .mul .single TWO 0x40400000
        (ns.tail.tail.tail.headD 0 % 2 ^ FPFormat.single.coins)))
      (b := BitVec.ofNat 32 (fusedRun env .fmad .single TWO 0x40400000 0x40800000 (0 % 2 ^ FPFused.fmad.coins .single)))
      (by kernel_rfl) (by kernel_rfl) (by rw [product, exact_run]; decide) (h (32, loc 32 0) (by decide))⟩

def fusion : List Case :=
  [⟨"fuse_to_fma", some false, _, _, fuse_to_fma⟩, ⟨"fuse_to_fma_f64", some false, _, _, fuse_to_fma_f64⟩,
   ⟨"split_fma", some false, _, _, split_fma⟩, ⟨"fuse_to_fmad", some true, _, _, fuse_to_fmad⟩,
   ⟨"fuse_to_fmad_f64", some true, _, _, fuse_to_fmad_f64⟩, ⟨"split_fmad", some true, _, _, split_fmad⟩,
   ⟨"fmad_to_fma", some false, _, _, fmad_to_fma⟩, ⟨"fma_to_fmad", some false, _, _, fma_to_fmad⟩,
   ⟨"exact_fma_to_fmad", some true, _, _, exact .fma .fmad⟩, ⟨"exact_fmad_to_fma", some true, _, _, exact .fmad .fma⟩,
   ⟨"fold_fma", some true, _, _, fold .fma (x := 0x3f800001) (y := 0x3f7ffffe) (z := 0xbf800000) (r := 0xa8800000)
     (by decide) (by decide) (by decide) fun _ => by kernel_rfl⟩,
   ⟨"fold_fmad", some true, _, _, fold .fmad (x := 0x3f800001) (y := 0x3f7ffffe) (z := 0xbf800000) (r := 0)
     (by decide) (by decide) (by decide) fun _ => by kernel_rfl⟩,
   ⟨"fold_fmad_fused", some false, _, _, fold_fmad_fused⟩, ⟨"fma_one_neg_zero", some true, _, _, one_neg_zero .fma⟩,
   ⟨"fmad_one_neg_zero", some true, _, _, one_neg_zero .fmad⟩, ⟨"fma_one_zero", some false, _, _, fma_one_zero⟩,
   ⟨"shared_split", some true, _, _, shared_split⟩, ⟨"shared_fuse_fmad", some false, _, _, shared_fuse_fmad⟩,
   ⟨"shared_fuse_fma", some false, _, _, shared_fuse_fma⟩, ⟨"shared_drop", some false, _, _, shared_drop⟩]

/-! ## 29B12: minimum and maximum -/

def extremeF (op : FPExtreme) : FPProgram := function 32 2 1 [.extreme op .single 2 0 1] (one 32 2)
def self (op : FPExtreme) : FPProgram := function 32 1 1 [.extreme op .single 1 0 0] (one 32 1)
def constE (op : FPExtreme) (x y : Nat) : FPProgram :=
  function 32 0 1 [litInst 32 0 x, litInst 32 1 y, .extreme op .single 2 0 1] (one 32 2)

/-- The four readings of the pin, without an extra payload. -/
def reading (zeros signaling : Bool) : FPEnv := ⟨fun _ _ _ => false, fun _ => none, zeros, signaling, false, false, false, false⟩

/-- The result `r` of the new function is not a result of the old one. -/
theorem pair_differs {env : FPEnv} {op op' : FPExtreme} {x y : Nat} (lx : x < 2 ^ 32) (ly : y < 2 ^ 32) (m : Nat)
    (old : ∀ n, extremeRun env op .single x y n % 2 ^ 32 ≠ extremeRun env op' .single x y m % 2 ^ 32) :
    ¬ ((extremeF op).at env).Refines ((extremeF op').at env) := by
  refine differs (entry 32 [x, y]) [0, 0, m] _ rfl fun ns => ⟨_, rfl, fun h => ?_⟩
  refine ne_val (a := BitVec.ofNat 32 (extremeRun env op .single (x % 2 ^ 32) (y % 2 ^ 32)
      (ns.tail.tail.headD 0 % 2 ^ FPExtreme.coins .single)))
    (b := BitVec.ofNat 32 (extremeRun env op' .single (x % 2 ^ 32) (y % 2 ^ 32) (m % 2 ^ FPExtreme.coins .single)))
    (by kernel_rfl) (by kernel_rfl) (fun e => ?_) (h (32, loc 32 0) (by decide))
  have t := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, extremeRun_mod,
    extremeRun_mod] at t
  exact old _ t

theorem const_differs {env : FPEnv} {op : FPExtreme} {x y r : Nat} (lx : x < 2 ^ 32) (ly : y < 2 ^ 32) (lr : r < 2 ^ 32)
    (old : ∀ n, extremeRun env op .single x y n % 2 ^ 32 ≠ r) : ¬ ((constE op x y).at env).Refines ((const r).at env) := by
  refine differs (entry 32 []) [] _ rfl fun ns => ⟨_, rfl, fun h => ?_⟩
  refine ne_val (a := BitVec.ofNat 32 (extremeRun env op .single (x % 2 ^ 32) (y % 2 ^ 32)
      (ns.tail.tail.headD 0 % 2 ^ FPExtreme.coins .single))) (b := BitVec.ofNat 32 r)
    (by kernel_rfl) (by kernel_rfl) (fun e => ?_) (h (32, loc 32 0) (by decide))
  have t := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, Nat.mod_eq_of_lt lr] at t
  exact old _ t

theorem const_refines {env : FPEnv} {op : FPExtreme} {x y r : Nat} (lx : x < 2 ^ 32) (ly : y < 2 ^ 32) (n : Nat)
    (value : extremeRun env op .single x y n = r) : ((constE op x y).at env).Refines ((const r).at env) :=
  refines_at (.same (by decide +kernel)) (fold_extreme_valid (f := .single) lx ly n value 0 1 2 0 (by decide)) (by kernel_rfl)
    (moved (ins := [(32, 2, 0)]) (o := (32, loc 32 0, loc 32 0)) rfl (by decide +kernel)) (by decide +kernel)

theorem pair_refines {env : FPEnv} {op op' : FPExtreme} (sub : ∀ x y n, ∃ k, k < 2 ^ FPExtreme.coins .single ∧
    extremeRun env op .single x y k = extremeRun env op' .single x y n) :
    ((extremeF op).at env).Refines ((extremeF op').at env) :=
  refines_at (.same (by decide +kernel)) (extreme_valid (f := .single) sub 0 0 1 1 2 2) (by kernel_rfl)
    (moved (ins := [(32, 2, 2)]) (o := (32, loc 32 0, loc 32 0)) rfl (by decide +kernel)) (by decide +kernel)

/-- A NaN is not a number. -/
theorem nan_ne {env : FPEnv} {op : FPExtreme} {x y v : Nat} (nan : op.toNaN .single x y) (nv : FPFormat.single.isNaN v = false)
    (n : Nat) : extremeRun env op .single x y n % 2 ^ 32 ≠ v := by
  obtain ⟨a, lt⟩ := extremeRun_isNaN (env := env) single_in nan n
  have lt' : extremeRun env op .single x y n < 2 ^ 32 := lt
  rw [Nat.mod_eq_of_lt lt']
  rintro rfl
  rw [a] at nv; cases nv

section
variable (env : FPEnv) {op : FPExtreme}

/-- One quiet NaN and 1. -/
theorem quiet_one (r : op.rule ≠ .propagate) (n : Nat) :
    extremeRun env op .single QUIET ONE n = ONE ∧ extremeRun env op .single ONE QUIET n = ONE := by
  obtain ⟨a, b, _⟩ := extremeRun_one (env := env) (op := op) (f := .single) (m := QUIET) (v := ONE) (by decide +kernel)
    (by decide +kernel) n
  cases h : op.rule with
  | number => exact a h
  | ieee => exact b (.inl h) (by decide +kernel)
  | num => exact b (.inr h) (by decide +kernel)
  | propagate => exact absurd h r

theorem quiet_nan (r : op.rule = .propagate) : op.toNaN .single QUIET ONE ∧ op.toNaN .single ONE QUIET :=
  ⟨.inr (.inl ⟨by decide +kernel, by decide +kernel, .inl r⟩), .inr (.inr ⟨by decide +kernel, by decide +kernel, .inl r⟩)⟩

theorem signaling_nan (r : op.rule = .propagate ∨ op.rule = .ieee) : op.toNaN .single SIGNALING ONE :=
  .inr (.inl ⟨by decide +kernel, by decide +kernel, r.imp id fun h => ⟨h, by decide +kernel⟩⟩)

theorem signaling_one (r : op.rule = .number ∨ op.rule = .num ∧ env.signaling = false) (n : Nat) :
    extremeRun env op .single SIGNALING ONE n = ONE := by
  obtain ⟨a, _, c⟩ := extremeRun_one (env := env) (op := op) (f := .single) (m := SIGNALING) (v := ONE) (by decide +kernel)
    (by decide +kernel) n
  rcases r with r | ⟨r, s⟩
  · exact (a r).1
  · exact (c r s).1

theorem signaling_zero (r : op.rule = .number ∨ op.rule = .num) : extremeRun env op .single SIGNALING ONE 0 = ONE := by
  rcases r with r | r
  · exact signaling_one env (.inl r) 0
  · exact (extremeRun_num_zero env r (by decide +kernel) (by decide +kernel)).1

end

/-- The expected result if the opcode of `op'` takes the place of the one of `op`. -/
def replaced (op op' : FPExtreme) : Option Bool :=
  if op.isMax != op'.isMax then some false
  else match op.rule, op'.rule with
    | .num, .number => some true
    | .num, .ieee | .number, .num => none
    | _, _ => some false

theorem refuted_direction {op op' : FPExtreme} (d : op.isMax ≠ op'.isMax) : (extremeF op).Refuted (extremeF op') := fun env => by
  refine pair_differs (x := ONE) (y := TWO) (by decide) (by decide) 0 fun n => ?_
  have h : ∀ op n, extremeRun env op .single ONE TWO n = FPFormat.single.pick op.isMax ONE TWO := fun op n =>
    extremeRun_numbers env op .single (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) n
  rw [h, h]
  revert d
  cases op.isMax <;> cases op'.isMax <;> decide +kernel

/-- (QUIET, 1) separates an operation that propagates a NaN from each other one. -/
theorem refuted_quiet {op op' : FPExtreme} (r : op.rule = .propagate ∧ op'.rule ≠ .propagate ∨
    op.rule ≠ .propagate ∧ op'.rule = .propagate) : (extremeF op).Refuted (extremeF op') := fun env => by
  refine pair_differs (x := QUIET) (y := ONE) (by decide) (by decide) 0 fun n => ?_
  rcases r with ⟨a, b⟩ | ⟨a, b⟩
  · rw [(quiet_one env b 0).1]; exact nan_ne (quiet_nan a).1 (by decide +kernel) n
  · rw [(quiet_one env a n).1]; exact (nan_ne (quiet_nan b).1 (by decide +kernel) 0).symm

/-- (SIGNALING, 1) separates an IEEE operation from one that can return the number. -/
theorem refuted_signaling {op op' : FPExtreme} (env : FPEnv)
    (r : op.rule = .ieee ∧ (op'.rule = .number ∨ op'.rule = .num) ∨
      (op.rule = .number ∨ op.rule = .num ∧ env.signaling = false) ∧ op'.rule = .ieee) :
    ¬ ((extremeF op).at env).Refines ((extremeF op').at env) := by
  refine pair_differs (x := SIGNALING) (y := ONE) (by decide) (by decide) 0 fun n => ?_
  rcases r with ⟨a, b⟩ | ⟨a, b⟩
  · rw [signaling_zero env b]; exact nan_ne (signaling_nan (.inr a)) (by decide +kernel) n
  · rw [signaling_one env a n]; exact (nan_ne (signaling_nan (.inr b)) (by decide +kernel) 0).symm

/-- `minimumnum` instead of `minnum` is correct for each reading. The other direction depends on the reading. -/
theorem number_open {op op' : FPExtreme} (pair : op = .minnum ∧ op' = .minimumnum ∨ op = .maxnum ∧ op' = .maximumnum) :
    Claim none (extremeF op') (extremeF op) := by
  refine ⟨⟨reading false false, pair_refines (num_results pair (fun _ _ _ => rfl) rfl rfl)⟩, reading true false, ?_⟩
  -- The new result is the other zero.
  refine pair_differs (x := 0) (y := MINUS) (by decide) (by decide) 1 fun n => ?_
  rw [extremeRun_numbers _ op' .single (by decide +kernel) (by decide +kernel) (fun h => by
    rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h)]
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

theorem ieee_open {op op' : FPExtreme} (pair : op = .minnum ∧ op' = .minnum_ieee ∨ op = .maxnum ∧ op' = .maxnum_ieee) :
    Claim none (extremeF op) (extremeF op') :=
  ⟨⟨reading false true, pair_refines (ieee_results pair single_in (fun _ _ _ => rfl) rfl)⟩, reading false false,
    refuted_signaling _ (.inr ⟨.inr ⟨by rcases pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl, rfl⟩, by
      rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl⟩)⟩

theorem number_ok {op op' : FPExtreme} (pair : op = .minnum ∧ op' = .minimumnum ∨ op = .maxnum ∧ op' = .maximumnum) :
    (extremeF op).Refines (extremeF op') := fun env => pair_refines (number_results pair single_in env)

theorem replace (op op' : FPExtreme) (ne : op ≠ op') : Claim (replaced op op') (extremeF op) (extremeF op') := by
  by_cases d : op.isMax = op'.isMax
  · cases op <;> cases op' <;> first
      | exact absurd rfl ne
      | exact absurd d (by decide)
      | exact number_ok (by decide)
      | exact number_open (by decide)
      | exact ieee_open (by decide)
      | exact refuted_quiet (by decide)
      | exact fun env => refuted_signaling env (.inl (by decide))
      | exact fun env => refuted_signaling env (.inr ⟨.inl (by decide), by decide⟩)
  · have e : replaced op op' = some false := by
      unfold replaced; rw [ite_eq_left (bne_iff_ne.2 d)]
    rw [e]; exact refuted_direction d

theorem self_ok (op : FPExtreme) : Claim (some (op.rule != .ieee)) (self op) same := by
  by_cases r : op.rule = .ieee
  · rw [r]
    intro env
    refine differs (entry 32 [SIGNALING]) [] _ rfl fun ns => ⟨_, rfl, fun h => ?_⟩
    have nan : op.toNaN .single SIGNALING SIGNALING := .inl ⟨by decide +kernel, by decide +kernel⟩
    refine ne_val (a := BitVec.ofNat 32 (extremeRun env op .single SIGNALING SIGNALING
      (ns.tail.headD 0 % 2 ^ FPExtreme.coins .single))) (b := 0x7f800001#32) (by kernel_rfl) (by kernel_rfl) (fun e => ?_)
      (h (32, loc 32 0) (by decide))
    have q := extremeRun_ieee_quiet (env := env) single_in r nan (ns.tail.headD 0 % 2 ^ FPExtreme.coins .single)
    have lt : _ < 2 ^ 32 := (extremeRun_isNaN (env := env) single_in nan (ns.tail.headD 0 % 2 ^ FPExtreme.coins .single)).2
    have t := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at t
    rw [t] at q
    exact absurd q (by decide +kernel)
  · rw [bne_iff_ne.2 r]
    exact fun env => refines_at (.same (by decide +kernel)) (extreme_self_valid r single_in 0 0 1 env) (by kernel_rfl)
      (moved (ins := [(32, 1, 0)]) (o := (32, loc 32 0, loc 32 0)) rfl (by decide +kernel)) (by decide +kernel)

/-- The zero that is the result, and the other one. The other one is the first operand. -/
def rightZero (op : FPExtreme) : Nat := if op.isMax then 0 else MINUS
def wrongZero (op : FPExtreme) : Nat := if op.isMax then MINUS else 0

theorem zero_facts (op : FPExtreme) : wrongZero op < 2 ^ 32 ∧ rightZero op < 2 ^ 32 ∧
    FPFormat.single.isNaN (wrongZero op) = false ∧ FPFormat.single.isNaN (rightZero op) = false ∧
    FPFormat.single.pick op.isMax (wrongZero op) (rightZero op) = rightZero op ∧ rightZero op % 2 ^ 32 ≠ wrongZero op := by
  unfold wrongZero rightZero
  cases op.isMax <;> decide +kernel

theorem zeros (op : FPExtreme) : (constE op (wrongZero op) (rightZero op)).Refines (const (rightZero op)) := fun env => by
  obtain ⟨a, b, c, d, e, _⟩ := zero_facts op
  exact const_refines a b 0 ((extremeRun_zero env op .single c d).trans e)

theorem zeros_wrong (op : FPExtreme) : Claim (if op.rule = .num then none else some false)
    (constE op (wrongZero op) (rightZero op)) (const (wrongZero op)) := by
  obtain ⟨a, b, c, d, e, ne⟩ := zero_facts op
  by_cases r : op.rule = .num
  · rw [ite_eq_left r]
    refine ⟨⟨reading true false, const_refines a b 1 ?_⟩, reading false false, const_differs a b a fun n => ?_⟩
    · cases op <;> first | exact absurd r (by decide) | decide +kernel
    · have h : extremeRun (reading false false) op .single (wrongZero op) (rightZero op) n = rightZero op := by
        simp only [extremeRun, reading, c, d, r, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, e]
      rw [h]; exact ne
  · rw [ite_eq_right r]
    intro env
    refine const_differs a b a fun n => ?_
    rw [extremeRun_numbers env op .single c d (fun h => absurd h r), e]
    exact ne

theorem quiet_result (op : FPExtreme) :
    (constE op ONE QUIET).Refines (const (if op.rule = .propagate then QUIET else ONE)) := fun env => by
  by_cases r : op.rule = .propagate
  · rw [ite_eq_left r]
    obtain ⟨k, _, e⟩ := (extremeRun_nan_iff (env := env) single_in (quiet_nan r).2).2
      (NaNAllowed.preferred (f := .single) (s := 0) (by decide))
    exact const_refines (by decide) (by decide) k (e.trans (by decide +kernel))
  · rw [ite_eq_right r]
    exact const_refines (by decide) (by decide) 0 (quiet_one env r 0).2

theorem signaling_number (op : FPExtreme) : Claim (some (op.rule == .num || op.rule == .number))
    (constE op SIGNALING ONE) (const ONE) := by
  cases r : op.rule with
  | num => exact fun env => const_refines (by decide) (by decide) 0 (signaling_zero env (.inr r))
  | number => exact fun env => const_refines (by decide) (by decide) 0 (signaling_zero env (.inl r))
  | ieee => exact fun env => const_differs (by decide) (by decide) (by decide) (nan_ne (signaling_nan (.inr r)) (by decide +kernel))
  | propagate => exact fun env => const_differs (by decide) (by decide) (by decide) (nan_ne (signaling_nan (.inl r)) (by decide +kernel))

theorem signaling_quiet (op : FPExtreme) :
    Claim (match op.rule with | .num => none | .number => some false | _ => some true) (constE op SIGNALING ONE) (const QUIET) := by
  have nan : op.rule = .propagate ∨ op.rule = .ieee → (constE op SIGNALING ONE).Refines (const QUIET) := fun r env => by
    obtain ⟨k, _, e⟩ := (extremeRun_nan_iff (env := env) single_in (signaling_nan r)).2
      (NaNAllowed.preferred (f := .single) (s := 0) (by decide))
    exact const_refines (by decide) (by decide) k (e.trans (by decide +kernel))
  have number : ∀ env : FPEnv, op.rule = .number ∨ op.rule = .num ∧ env.signaling = false →
      ¬ ((constE op SIGNALING ONE).at env).Refines ((const QUIET).at env) := fun env r =>
    const_differs (by decide) (by decide) (by decide) fun n => by rw [signaling_one env r n]; decide
  cases r : op.rule with
  | num =>
    refine ⟨⟨reading false true, const_refines (by decide) (by decide) (2 ^ FPFormat.single.coins) ?_⟩, reading false false,
      number _ (.inr ⟨r, rfl⟩)⟩
    cases op <;> first | exact absurd r (by decide) | decide +kernel
  | number => exact fun env => number env (.inl r)
  | ieee => exact nan (.inr r)
  | propagate => exact nan (.inl r)

def extremeCases (op : FPExtreme) : List Case :=
  (FPExtreme.all.flatMap fun op' =>
    if h : op ≠ op' then
      [⟨op.name ++ "_to_" ++ op'.name, replaced op op', _, _, replace op op' h⟩] else []) ++
  [⟨"self_" ++ op.name, _, _, _, self_ok op⟩, ⟨"zeros_" ++ op.name, some true, _, _, zeros op⟩,
   ⟨"zeros_wrong_" ++ op.name, _, _, _, zeros_wrong op⟩, ⟨"quiet_" ++ op.name, some true, _, _, quiet_result op⟩,
   ⟨"signaling_number_" ++ op.name, _, _, _, signaling_number op⟩, ⟨"signaling_nan_" ++ op.name, _, _, _, signaling_quiet op⟩]

/-- tests/test_region_fused.py compares this table with tests/fused_cases.py. -/
def cases : List Case := fusion ++ FPExtreme.all.flatMap extremeCases

/-! ## Report -/

#print axioms cases
#print axioms fmad_split_valid
#print axioms fmad_fuse_valid
#print axioms fmad_shared_valid
#print axioms fused_keep_valid
#print axioms fused_exact_valid
#print axioms fold_fused_valid
#print axioms fold_extreme_valid
#print axioms number_valid
#print axioms extreme_self_valid
#print axioms extremeRun_numbers
#print axioms extremeRun_one
#print axioms extremeRun_nan_iff
#print axioms extremeRun_ieee_quiet
#print axioms fmaRun_nan_iff
#print axioms fmadRun_iff
#print axioms FPFormat.fused_mul
#print axioms FPFormat.fused_add
#print axioms FPFormat.fused_values
#print axioms FPFormat.equal_values
#print axioms FPFormat.overflow_values
#print axioms FPFormat.pick_units
#print axioms FPFormat.pick_zeros
#print axioms FPInst.step_run
#print axioms FPSim.fused
#print axioms FPSim.extreme

open Lean in
#eval IO.println (Json.mkObj (cases.map fun c => (c.name, toJson [toJson c.expected, c.old.json, c.new.json]))).compress

end RegionFusedTest
