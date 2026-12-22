import GMIR.FPArithRules
import GMIR.FPBlock
import GMIR.FPExtreme
import GMIR.FPFlags
import Lean.Elab.Tactic.ElabTerm

/-!
The value flags `nnan`, `ninf` and `nsz` in complete functions with arithmetic (Phase 2.9, 29C08 to 29C10, 29C15).

Each program is the import of one side of a pair of `CHOICES` in tests/fastmath_cases.py. A `Case` contains the proof of
its claim, so the table has no pair without a proof. tests/test_region_fastmath.py compares the table with the import and
with the expected results. Each theorem holds for EACH `FPEnv`, and a refutation covers each choice of the source.
-/

namespace RegionFastMathTest
open GMIR RegionCore

open Lean in
/-- `rfl` without a test in the elaborator. The kernel makes the test. -/
elab "kernel_rfl" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  let type ← instantiateMVars (← g.getType)
  let some (α, a, _) := type.eq? | throwError "not an equation"
  g.assign (mkApp2 (.const ``Eq.refl [← Meta.getLevel α]) α a)
  return []

/-! ## Programs -/

def vgpr0 : Nat := 41190471791152
def vgpr1 : Nat := 41190471791153

def det (i : Inst) : FPInst := .base (.det i)
def arg0 : FPInst := det ⟨32, 0, .input vgpr0⟩
def arg1 : FPInst := det ⟨32, 1, .input vgpr1⟩
def write (r : Nat) : FPInst := det ⟨32, vgpr0, .input r⟩

/-- The instructions of `nnan` (mask 3) or `ninf` (mask 516) for an operation with the operands 0 and 1 and the result `v`.
    `r` is the first new register, and `r + 6` is the result. -/
def guards (mask v r : Nat) : List FPInst :=
  [det ⟨1, r, .fpClass mask (.input 0 : Expr 32)⟩, det ⟨1, r + 1, .fpClass mask (.input 1 : Expr 32)⟩,
   det ⟨1, r + 2, .fpClass mask (.input v : Expr 32)⟩, det ⟨1, r + 3, .bin .or (.input r) (.input (r + 1))⟩,
   det ⟨1, r + 4, .bin .or (.input (r + 3)) (.input (r + 2))⟩, det ⟨1, r + 5, guardExpr (.input (r + 4))⟩,
   det ⟨32, r + 6, .select (.input (r + 5)) (.input v) (.input v)⟩]

def lit (k c : Nat) : FPInst := litInst 32 k c
def const (c : Nat) : List FPInst := [lit 0 c, write 0]
def same : List FPInst := [arg0, write 0]
def plain (op : FPOp) (x y : FPInst) : List FPInst := [x, y, .arith op .single 2 0 1 4, write 2]
def flagged (mask : Nat) (op : FPOp) (x y : FPInst) : List FPInst :=
  [x, y, .arith op .single 2 0 1 11] ++ guards mask 2 3 ++ [write 9]
def unsigned (op : FPOp) (x y : FPInst) : List FPInst :=
  [x, y, .flip .single 2 0 6, .flip .single 3 1 7, .arith op .single 4 2 3 8, write 4]
/-- `nnan nsz G_FMUL x, 0`. -/
def both : List FPInst :=
  [arg0, lit 1 0, .flip .single 2 0 13, .flip .single 3 1 14, .arith .mul .single 4 2 3 15] ++ guards 3 4 5 ++ [write 11]

def negate (d r : Nat) : FPInst := det ⟨32, d, .bin .xor (.input r) (.lit 0x80000000#32)⟩
def scopeOld : List FPInst :=
  [arg0, lit 1 0, .flip .single 2 0 8, .flip .single 3 1 9, .arith .add .single 4 2 3 10, negate 5 4, write 4,
   det ⟨32, vgpr1, .input 5⟩]
def scopeNew : List FPInst :=
  [arg0, lit 1 0, .arith .add .single 2 0 1 6, negate 3 2, write 0, det ⟨32, vgpr1, .input 3⟩]

/-- `1 / (x + +0)` with `nsz` on the addition. `t` is the first temporary register. -/
def inverse (t : Nat) (tail : List FPInst) : List FPInst :=
  [arg0, lit 1 0, .flip .single 2 0 t, .flip .single 3 1 (t + 1), .arith .add .single 4 2 3 (t + 2), lit 5 0x3f800000,
   .arith .div .single 6 5 4 (t + 3)] ++ tail
/-- The same without a flag. -/
def inversePlain (t : Nat) (tail : List FPInst) : List FPInst :=
  [arg0, lit 1 0, .arith .add .single 2 0 1 t, lit 3 0x3f800000, .arith .div .single 4 3 2 (t + 1)] ++ tail
def inverseNew : List FPInst := [arg0, lit 1 0x3f800000, .arith .div .single 2 1 0 4, write 2]

def out1 : List (Nat × Nat) := [(32, vgpr0)]
def out2 : List (Nat × Nat) := [(32, vgpr0), (32, vgpr1)]
def function (obs : List (Nat × Nat)) (A : List FPInst) : FPProgram := oneBlock "fixture-end" obs A

def Claim (expected : Bool) (old new : FPProgram) : Prop := if expected then old.Refines new else old.Refuted new

structure Case where
  name : String
  expected : Bool
  old : FPProgram
  new : FPProgram
  holds : Claim expected old new

/-! ## Values -/

abbrev S := FPFormat.single
/-- One arithmetic site. -/
def site (env : FPEnv) (op : FPOp) (n : Nat) (x y : Value 32) : Value 32 :=
  siteValue₂ 32 (arithRun env op S) (n % 2 ^ S.coins) x y
def flipped (n : Nat) (x : Value 32) : Value 32 := siteValue 32 (flipRun S) (n % 2 ^ 1) x
def bad (mask : Nat) (x y v : Value 32) : Value 1 :=
  Op.or.eval (Op.or.eval (FPBits.classify mask x) (FPBits.classify mask y)) (FPBits.classify mask v)
/-- The value of `guards`. -/
def result (mask : Nat) (x y v : Value 32) : Value 32 :=
  choose (GMIR.requireBit (compareVal .eq (Overflow.uadd.eval (bad mask x y v) (bad mask x y v)).2 (.val 0#1))
    (Op.add.eval (bad mask x y v) (bad mask x y v))) v v

theorem result_eq (mask : Nat) (x y v : Value 32) : result mask x y v = guarded (bad mask x y v) v :=
  guard_select ⟨fun w i => if h : w = 1 then h ▸ bad mask x y v else if h : w = 32 then h ▸ v else .poison, fun _ _ => ⟨0, 0⟩⟩
    (.input 0) (.input 0 : Expr 32)

theorem result_refines (mask : Nat) (x y v : Value 32) : Refines (result mask x y v) v := by
  rw [result_eq]; exact guarded_refines _ _

/-- A NaN operand or a NaN result gives poison. -/
theorem result_nan (x y v : BitVec 32) (h : S.isNaN x.toNat = true ∨ S.isNaN y.toNat = true ∨ S.isNaN v.toNat = true) :
    result 3 (.val x) (.val y) (.val v) = .poison := by
  rw [result_eq, bad, classify_nan, classify_nan, classify_nan]
  revert h
  cases S.isNaN x.toNat <;> cases S.isNaN y.toNat <;> cases S.isNaN v.toNat <;> intro h <;> first | rfl | simp at h

theorem flipped_zero (x : Value 32) : flipped 0 x = x := by
  cases x with
  | poison => rfl
  | val b => simp only [flipped, siteValue, Nat.zero_mod, flipRun_even, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem single_in : S ∈ FPFormat.all := by decide

/-- The result of an invalid operation is no number. -/
theorem invalid_ne (env : FPEnv) {op : FPOp} {x y : Nat} (nx : S.isNaN x = false) (ny : S.isNaN y = false)
    (none : S.arith op x y = none) (n : Nat) {u : BitVec 32} (hu : S.isNaN u.toNat = false) :
    BitVec.ofNat 32 (arithRun env op S x y n) ≠ u := by
  obtain ⟨s, hs, p, hp, e⟩ := invalid_arith env nx ny none n
  obtain ⟨nan, lt, _⟩ := FPFormat.nan_isNaN single_in hs (by decide : 1 < 2) hp (by simp)
  have small : S.nan s 1 p < 2 ^ 32 := lt
  rintro rfl
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, nan] at hu
  cases hu

theorem of_poison {x y : Value 32} (h : x = .poison) : Refines x y := by rw [h]; exact True.intro
theorem cast_refines {x x' y y' : Value 32} (h : Refines x y) (p : x = x') (q : y = y') : Refines x' y' := by
  rw [← p, ← q]; exact h

def entry (x y : Nat) : Regs := entryRegs [(32, vgpr0, x), (32, vgpr1, y)]
def ins : List (Nat × Nat) := [(32, vgpr0), (32, vgpr1)]

theorem refines {A B : List FPInst} (sa : A.all FPInst.separate = true) (sb : B.all FPInst.separate = true)
    (ok : fpRegionOK {} A B (ins.map fun i => (i.1, i.2, i.2)) (out1.map fun o => (o.1, o.2, o.2)) (afterBlock out1) = true)
    (H : ∀ env (so sn : Regs), Refines (so 32 vgpr0) (sn 32 vgpr0) → Refines (so 32 vgpr1) (sn 32 vgpr1) →
      ∀ ns : List Nat, ∃ ms to tn, fpRun env A ms so = some to ∧ fpRun env B ns sn = some tn ∧
        Refines (to 32 vgpr0) (tn 32 vgpr0)) : (function out1 A).Refines (function out1 B) :=
  refines_of_runs (ins := ins) sa sb ok (by decide +kernel) fun env so sn h ns => by
    obtain ⟨ms, to, tn, a, b, c⟩ := H env so sn (h (32, vgpr0) (by decide)) (h (32, vgpr1) (by decide)) ns
    exact ⟨ms, to, tn, a, b, fun o m => by cases List.mem_singleton.1 m; exact c⟩

/-- One observed register differs for each choice of the old function. -/
theorem differs {A B : List FPInst} (z : Regs) (ms : List Nat) (sa : A.all FPInst.separate = true)
    (sb : B.all FPInst.separate = true)
    (H : ∀ env, ∃ tn, fpRun env B ms z = some tn ∧ ∀ ns, ∃ to, fpRun env A ns z = some to ∧
      ¬ Refines (to 32 vgpr0) (tn 32 vgpr0)) : (function out1 A).Refuted (function out1 B) :=
  refuted_of_run z ms sa sb fun env => by
    obtain ⟨tn, run, old⟩ := H env
    refine ⟨tn, run, fun ns => ?_⟩
    obtain ⟨to, run', no⟩ := old ns
    exact ⟨to, run', fun h => no (h (32, vgpr0) (by decide))⟩

/-! ## 29C08: `nnan` -/

abbrev PINF : Nat := 0x7f800000
abbrev MINF : Nat := 0xff800000
abbrev HUGE : Nat := 0x7f7fffff
abbrev MINUS : Nat := 0x80000000

/-- inf - inf: no operand is a NaN, and the result is one. -/
theorem nnan_result : (function out1 (flagged 3 .add (lit 0 PINF) (lit 1 MINF))).Refines (function out1 (const 0)) :=
  refines (by decide) (by decide) (by decide +kernel) fun env so sn _ _ ns => by
    refine ⟨[], _, _, rfl, rfl, of_poison ?_⟩
    let v := BitVec.ofNat 32 (arithRun env .add S PINF MINF 0)
    have nan : S.isNaN v.toNat = true := by
      cases h : S.isNaN v.toNat with
      | true => rfl
      | false => exact absurd rfl (invalid_ne env (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 h)
    refine Eq.trans (b := result 3 (.val (BitVec.ofNat 32 PINF)) (.val (BitVec.ofNat 32 MINF)) (.val v)) (by kernel_rfl) ?_
    exact result_nan _ _ _ (.inr (.inr nan))

theorem nnan_result_without : (function out1 (plain .add (lit 0 PINF) (lit 1 MINF))).Refuted (function out1 (const 0)) :=
  differs (entry 0 0) [] (by decide) (by decide) fun env => ⟨_, rfl, fun ns => ⟨_, rfl,
    not_refines_val (a := BitVec.ofNat 32 (arithRun env .add S PINF MINF (ns.tail.tail.headD 0 % 2 ^ S.coins))) (b := 0)
      (by kernel_rfl) (by kernel_rfl)
      (invalid_ne env (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel))⟩⟩

theorem nnan_drop_add : (function out1 (flagged 3 .add arg0 arg1)).Refines (function out1 (plain .add arg0 arg1)) :=
  refines (by decide) (by decide) (by decide +kernel) fun env so sn r0 r1 ns => by
    refine ⟨[0, 0, ns.tail.tail.headD 0], _, _, rfl, rfl, ?_⟩
    have a : Refines (result 3 (so 32 vgpr0) (so 32 vgpr1) (site env .add (ns.tail.tail.headD 0) (so 32 vgpr0) (so 32 vgpr1)))
        (site env .add (ns.tail.tail.headD 0) (sn 32 vgpr0) (sn 32 vgpr1)) :=
      (result_refines _ _ _ _).trans (siteValue₂_refines _ r0 r1)
    exact a

/-- The old function permits a NaN operand. The flag makes the new result poison there. -/
theorem nnan_add_add : (function out1 (plain .add arg0 arg1)).Refuted (function out1 (flagged 3 .add arg0 arg1)) :=
  differs (entry 0x7fc00000 0) [] (by decide) (by decide) fun env => ⟨_, rfl, fun ns => ⟨_, rfl,
    not_refines_poison (a := BitVec.ofNat 32 (arithRun env .add S 0x7fc00000 0 (ns.tail.tail.headD 0 % 2 ^ S.coins)))
      (by kernel_rfl) (Eq.trans (b := result 3 (.val 0x7fc00000#32) (.val 0#32)
        (.val (BitVec.ofNat 32 (arithRun env .add S 0x7fc00000 0 0)))) (by kernel_rfl)
        (result_nan _ _ _ (.inl (by decide +kernel))))⟩⟩

/-! ## 29C09: `ninf` -/

/-- The operands are finite, and the rounded sum is an infinity. -/
theorem ninf_result : (function out1 (flagged 516 .add (lit 0 HUGE) (lit 1 HUGE))).Refines (function out1 (const 0)) :=
  refines (by decide) (by decide) (by decide +kernel) fun env so sn _ _ ns => by
    refine ⟨[], _, _, rfl, rfl, of_poison ?_⟩
    kernel_rfl

theorem ninf_result_without : (function out1 (plain .add (lit 0 HUGE) (lit 1 HUGE))).Refuted (function out1 (const 0)) :=
  differs (entry 0 0) [] (by decide) (by decide) fun _ => ⟨_, rfl, fun _ => ⟨_, rfl,
    not_refines_val (a := 0x7f800000#32) (b := 0) (by kernel_rfl) (by kernel_rfl) (by decide)⟩⟩

theorem ninf_result_nnan : (function out1 (flagged 3 .add (lit 0 HUGE) (lit 1 HUGE))).Refuted (function out1 (const 0)) :=
  differs (entry 0 0) [] (by decide) (by decide) fun _ => ⟨_, rfl, fun _ => ⟨_, rfl,
    not_refines_val (a := 0x7f800000#32) (b := 0) (by kernel_rfl) (by kernel_rfl) (by decide)⟩⟩

/-! ## 29C10: `nsz` -/

/-- With the other sign of the constant, `x + -0` gives `x` for each `x`, also for a NaN. -/
theorem add_minus_zero (env : FPEnv) {a b : Value 32} (r : Refines a b) :
    ∃ n, Refines (site env .add n (flipped 0 a) (.val 0x80000000#32)) b := by
  rw [flipped_zero]
  cases a with
  | poison => exact ⟨0, True.intro⟩
  | val x =>
    obtain ⟨n, lt, e⟩ := arithRun_keep env (op := .add) single_in (c := MINUS) (by decide +kernel) x.isLt
      (fun nx => FPFormat.arith_add_zero single_in x.isLt nx)
    refine ⟨n, ?_⟩
    have v : site env .add n (.val x) (.val 0x80000000#32) = .val x := by
      show Value.val (BitVec.ofNat 32 (arithRun env .add S x.toNat MINUS (n % 2 ^ S.coins))) = _
      rw [Nat.mod_eq_of_lt lt, e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [v]; exact r

theorem nsz_add_zero : (function out1 (unsigned .add arg0 (lit 1 0))).Refines (function out1 same) :=
  refines (by decide) (by decide) (by decide +kernel) fun env so sn r0 _ ns => by
    obtain ⟨n, r⟩ := add_minus_zero env r0
    exact ⟨[0, 0, 0, 1, n], _, _, rfl, rfl, r⟩

theorem nsz_add_zero_without : (function out1 (plain .add arg0 (lit 1 0))).Refuted (function out1 same) :=
  differs (entry MINUS 0) [] (by decide) (by decide) fun _ => ⟨_, rfl, fun _ => ⟨_, rfl,
    not_refines_val (a := 0) (b := 0x80000000#32) (by kernel_rfl) (by kernel_rfl) (by decide)⟩⟩

theorem nsz_drop : (function out1 (unsigned .add arg0 arg1)).Refines (function out1 (plain .add arg0 arg1)) :=
  refines (by decide) (by decide) (by decide +kernel) fun env so sn r0 r1 ns => by
    refine ⟨[0, 0, 0, 0, ns.tail.tail.headD 0], _, _, rfl, rfl, ?_⟩
    have a : Refines (site env .add (ns.tail.tail.headD 0) (flipped 0 (so 32 vgpr0)) (flipped 0 (so 32 vgpr1)))
        (site env .add (ns.tail.tail.headD 0) (sn 32 vgpr0) (sn 32 vgpr1)) := by
      rw [flipped_zero, flipped_zero]; exact siteValue₂_refines _ r0 r1
    exact a

/-- -0 + -0 is -0. The flag of the new function also permits +0 + +0. -/
theorem nsz_added : (function out1 (plain .add arg0 (lit 1 MINUS))).Refuted (function out1 (unsigned .add arg0 (lit 1 MINUS))) :=
  differs (entry MINUS 0) [0, 0, 1, 1] (by decide) (by decide) fun _ => ⟨_, rfl, fun _ => ⟨_, rfl,
    not_refines_val (a := 0x80000000#32) (b := 0) (by kernel_rfl) (by kernel_rfl) (by decide)⟩⟩

/-- The sign of the zero does not change that `inf * 0` is a NaN. -/
theorem nsz_mul_zero : (function out1 (unsigned .mul arg0 (lit 1 0))).Refuted (function out1 (const 0)) :=
  differs (entry PINF 0) [] (by decide) (by decide) fun env => ⟨_, rfl, fun ns => ⟨_, rfl, by
    let k := ns.tail.tail.tail.headD 0 % 2 ^ 1
    let c := (BitVec.ofNat 32 (flipRun S 0 k)).toNat
    have hc : c = 0 ∨ c = MINUS := by
      have : k = 0 ∨ k = 1 := by have := Nat.mod_lt (ns.tail.tail.tail.headD 0) (by decide : 0 < 2 ^ 1); omega
      rcases this with e | e <;> simp only [c, e]
      · exact .inl (by decide +kernel)
      · exact .inr (by decide +kernel)
    refine not_refines_val (a := BitVec.ofNat 32 (arithRun env .mul S PINF c (ns.tail.tail.tail.tail.headD 0 % 2 ^ S.coins)))
      (b := 0) (by kernel_rfl) (by kernel_rfl) ?_
    rcases hc with e | e <;> rw [e] <;>
      exact invalid_ne env (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)⟩⟩

/-- One execution has one sign, and each user of the result sees it. So the two results have different signs. -/
theorem nsz_scope : (function out2 scopeOld).Refuted (function out2 scopeNew) :=
  refuted_of_run (entry MINUS 0) [] (by decide) (by decide) fun env => ⟨_, rfl, fun ns => ⟨_, rfl, fun h => by
    let y := site env .add (ns.tail.tail.tail.tail.headD 0) (flipped (ns.tail.tail.headD 0) (.val 0x80000000#32))
      (flipped (ns.tail.tail.tail.headD 0) (.val 0#32))
    have a : Refines y (.val 0x80000000#32) :=
      cast_refines (h (32, vgpr0) (by decide)) (by kernel_rfl) (by kernel_rfl)
    have b : Refines (Op.xor.eval y (.val 0x80000000#32)) (.val 0x80000000#32) :=
      cast_refines (h (32, vgpr1) (by decide)) (by kernel_rfl) (by kernel_rfl)
    have e : ∃ v, y = .val v := ⟨_, rfl⟩
    obtain ⟨v, e⟩ := e
    rw [e] at a b
    have a : v = 0x80000000#32 := a
    subst a
    have b : (0x80000000#32 ^^^ 0x80000000#32) = 0x80000000#32 := b
    revert b; decide⟩⟩

/-- The free sign of the sum goes through the division. -/
theorem nsz_divide : (function out1 (inverse 8 [write 6])).Refines (function out1 inverseNew) :=
  refines (by decide) (by decide) (by decide +kernel) fun env so sn r0 _ ns => by
    obtain ⟨n, r⟩ := add_minus_zero env r0
    refine ⟨[0, 0, 0, 1, n, 0, ns.tail.tail.headD 0], _, _, rfl, rfl, ?_⟩
    have a : Refines (site env .div (ns.tail.tail.headD 0) (.val 0x3f800000#32)
          (site env .add n (flipped 0 (so 32 vgpr0)) (.val 0x80000000#32)))
        (site env .div (ns.tail.tail.headD 0) (.val 0x3f800000#32) (sn 32 vgpr0)) :=
      siteValue₂_refines _ (Refines.refl _) r
    exact a

/-- The inverse of a zero is an infinity with the sign of the zero, for each choice. -/
theorem inverse_zero (env : FPEnv) (n : Nat) : site env .div n (.val 0x3f800000#32) (.val 0#32) = .val 0x7f800000#32 ∧
    site env .div n (.val 0x3f800000#32) (.val 0x80000000#32) = .val 0xff800000#32 := by
  have one : S.isNaN 0x3f800000 = false := by decide +kernel
  have plus : S.isNaN 0 = false := by decide +kernel
  have minus : S.isNaN 0x80000000 = false := by decide +kernel
  have a : S.arith .div 0x3f800000 0 = some 0x7f800000 := by decide +kernel
  have b : S.arith .div 0x3f800000 0x80000000 = some 0xff800000 := by decide +kernel
  constructor
  · show Value.val (BitVec.ofNat 32 (arithRun env .div S 0x3f800000 0 (n % 2 ^ S.coins))) = _
    simp only [arithRun, one, plus, a, Bool.or_self, Bool.false_eq_true, ite_false]
  · show Value.val (BitVec.ofNat 32 (arithRun env .div S 0x3f800000 0x80000000 (n % 2 ^ S.coins))) = _
    simp only [arithRun, one, minus, b, Bool.or_self, Bool.false_eq_true, ite_false]

/-- 1 / (-0 + +0) is +infinity, and 1 / -0 is -infinity. -/
theorem nsz_divide_without : (function out1 (inversePlain 6 [write 4])).Refuted (function out1 inverseNew) :=
  differs (entry MINUS 0) [] (by decide) (by decide) fun env => ⟨_, rfl, fun ns => ⟨_, rfl, by
    have sum : site env .add (ns.tail.tail.headD 0) (.val 0x80000000#32) (.val 0#32) = .val 0#32 := by kernel_rfl
    have old := congrArg (site env .div (ns.tail.tail.tail.tail.headD 0) (.val 0x3f800000#32)) sum
    exact not_refines_val (a := 0x7f800000#32) (b := 0xff800000#32) (old.trans (inverse_zero env _).1)
      (inverse_zero env 0).2 (by decide)⟩⟩

/-- The division has no flag. The results -0 and +infinity do not come from one execution of the addition. -/
theorem nsz_divide_scope : (function out2 (inverse 9 [write 4, det ⟨32, vgpr1, .input 6⟩])).Refuted
    (function out2 (inversePlain 7 [write 0, det ⟨32, vgpr1, .input 4⟩])) :=
  refuted_of_run (entry MINUS 0) [] (by decide) (by decide) fun env => ⟨_, rfl, fun ns => ⟨_, rfl, fun h => by
    let y := site env .add (ns.tail.tail.tail.tail.headD 0) (flipped (ns.tail.tail.headD 0) (.val 0x80000000#32))
      (flipped (ns.tail.tail.tail.headD 0) (.val 0#32))
    let m := ns.tail.tail.tail.tail.tail.tail.headD 0
    have a : Refines y (.val 0x80000000#32) :=
      cast_refines (h (32, vgpr0) (by decide)) (by kernel_rfl) (by kernel_rfl)
    have sum : site env .add 0 (.val 0x80000000#32) (.val 0#32) = .val 0#32 := by kernel_rfl
    have new := (congrArg (site env .div 0 (.val 0x3f800000#32)) sum).trans (inverse_zero env 0).1
    have b : Refines (site env .div m (.val 0x3f800000#32) y) (.val 0x7f800000#32) :=
      cast_refines (h (32, vgpr1) (by decide)) rfl new
    have e : ∃ v, y = .val v := ⟨_, rfl⟩
    obtain ⟨v, e⟩ := e
    rw [e] at a b
    have a : v = 0x80000000#32 := a
    subst a
    rw [(inverse_zero env m).2] at b
    have b : 0xff800000#32 = 0x7f800000#32 := b
    revert b; decide⟩⟩

/-! ## 29C15: two value flags -/

theorem mul_zero_signs {x : Nat} (nx : S.isNaN x = false) (ix : S.isInf x = false) (sx : S.sign x < 2) :
    S.arith .mul x (S.zero (S.sign x)) = some 0 := by
  have s : S.sign x = 0 ∨ S.sign x = 1 := by omega
  have z : ∀ s, s = 0 ∨ s = 1 → S.isInf (S.zero s) = false ∧ S.units (S.zero s) = 0 ∧ S.sign (S.zero s) = s := by
    rintro s (rfl | rfl) <;> decide +kernel
  obtain ⟨a, b, c⟩ := z _ s
  have m : (S.sign x + S.sign x) % 2 = 0 := by omega
  have r : S.roundSign 0 0 S.one = 0 := by decide +kernel
  simp only [FPFormat.arith, a, b, c, m, ix, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_eq_true, ite_false,
    Nat.mul_zero, r]

/-- `nnan` removes the NaNs, and `nsz` removes the sign. Neither flag is sufficient (`nnan_mul_zero`, `nsz_mul_zero`). -/
theorem nnan_nsz_mul_zero : (function out1 both).Refines (function out1 (const 0)) :=
  refines (by decide) (by decide) (by decide +kernel) fun env so sn _ _ ns => by
    have key : ∃ k, Refines (result 3 (so 32 vgpr0) (.val 0#32)
        (site env .mul 0 (flipped 0 (so 32 vgpr0)) (flipped k (.val 0#32)))) (.val 0#32) := by
      cases h : so 32 vgpr0 with
      | poison => exact ⟨0, by rw [result_eq]; exact True.intro⟩
      | val x =>
        refine ⟨S.sign x.toNat, ?_⟩
        rw [flipped_zero]
        have sx : S.sign x.toNat < 2 := Nat.mod_lt _ (by decide)
        have s : S.sign x.toNat = 0 ∨ S.sign x.toNat = 1 := by omega
        have f : flipped (S.sign x.toNat) (.val 0#32) = .val (BitVec.ofNat 32 (S.zero (S.sign x.toNat))) := by
          rcases s with e | e <;> rw [e] <;> decide +kernel
        have c : (BitVec.ofNat 32 (S.zero (S.sign x.toNat))).toNat = S.zero (S.sign x.toNat) := by
          rcases s with e | e <;> rw [e] <;> decide +kernel
        have nc : S.isNaN (S.zero (S.sign x.toNat)) = false := by rcases s with e | e <;> rw [e] <;> decide +kernel
        rw [f]
        let v := BitVec.ofNat 32 (arithRun env .mul S x.toNat (S.zero (S.sign x.toNat)) 0)
        have at_ : site env .mul 0 (.val x) (.val (BitVec.ofNat 32 (S.zero (S.sign x.toNat)))) = .val v := by
          simp only [site, siteValue₂, c, Nat.zero_mod, v]
        rw [at_]
        cases nx : S.isNaN x.toNat with
        | true => rw [result_nan _ _ _ (.inl nx)]; exact True.intro
        | false =>
          cases ix : S.isInf x.toNat with
          | false =>
            have e : v = 0#32 := by
              simp only [v, arithRun, nx, nc, Bool.or_self, Bool.false_eq_true, ite_false, mul_zero_signs nx ix sx]
            rw [e]
            exact (result_refines _ _ _ _)
          | true =>
            have zero : S.isZero (S.zero (S.sign x.toNat)) = true := by rcases s with e | e <;> rw [e] <;> decide +kernel
            have none : S.arith .mul x.toNat (S.zero (S.sign x.toNat)) = none := by
              simp only [FPFormat.arith, ix, zero, Bool.and_self, Bool.true_or, ite_true]
            have nan : S.isNaN v.toNat = true := by
              cases h : S.isNaN v.toNat with
              | true => rfl
              | false => exact absurd rfl (invalid_ne env nx nc none 0 h)
            rw [result_nan _ _ _ (.inr (.inr nan))]; exact True.intro
    obtain ⟨k, r⟩ := key
    exact ⟨[0, 0, 0, k], _, _, rfl, rfl, r⟩

/-- -1 * 0 is -0. -/
theorem nnan_mul_zero : (function out1 (flagged 3 .mul arg0 (lit 1 0))).Refuted (function out1 (const 0)) :=
  differs (entry 0xbf800000 0) [] (by decide) (by decide) fun _ => ⟨_, rfl, fun _ => ⟨_, rfl,
    not_refines_val (a := 0x80000000#32) (b := 0) (by kernel_rfl) (by kernel_rfl) (by decide)⟩⟩

/-! ## Report -/

/-- tests/test_region_fastmath.py compares this table with the import of `CHOICES`. -/
def cases : List Case :=
  [⟨"nnan_result", true, _, _, nnan_result⟩, ⟨"nnan_result_without", false, _, _, nnan_result_without⟩,
   ⟨"nnan_drop_add", true, _, _, nnan_drop_add⟩, ⟨"nnan_add_add", false, _, _, nnan_add_add⟩,
   ⟨"ninf_result", true, _, _, ninf_result⟩, ⟨"ninf_result_without", false, _, _, ninf_result_without⟩,
   ⟨"ninf_result_nnan", false, _, _, ninf_result_nnan⟩, ⟨"nsz_add_zero", true, _, _, nsz_add_zero⟩,
   ⟨"nsz_add_zero_without", false, _, _, nsz_add_zero_without⟩, ⟨"nsz_drop", true, _, _, nsz_drop⟩,
   ⟨"nsz_added", false, _, _, nsz_added⟩, ⟨"nsz_mul_zero", false, _, _, nsz_mul_zero⟩,
   ⟨"nsz_scope", false, _, _, nsz_scope⟩, ⟨"nnan_nsz_mul_zero", true, _, _, nnan_nsz_mul_zero⟩,
   ⟨"nnan_mul_zero", false, _, _, nnan_mul_zero⟩,
   ⟨"nsz_divide", true, _, _, nsz_divide⟩, ⟨"nsz_divide_without", false, _, _, nsz_divide_without⟩,
   ⟨"nsz_divide_scope", false, _, _, nsz_divide_scope⟩]

#print axioms cases
#print axioms guard_select
#print axioms guarded_refines
#print axioms nan_mask
#print axioms inf_mask
#print axioms isInf_class
#print axioms flipRun_other
#print axioms fpProgram_det

open Lean in
#eval IO.println (Json.mkObj (cases.map fun c =>
  (c.name, toJson [toJson c.expected, c.old.json, c.new.json]))).compress

end RegionFastMathTest
