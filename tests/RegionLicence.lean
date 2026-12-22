import GMIR.FPFlags
import GMIR.FPFusedRules
import GMIR.FPLicence
import Lean.Elab.Tactic.ElabTerm

/-!
The rewrite flags `contract`, `reassoc`, `arcp` and `afn` in complete functions (Phase 2.9, 29C11 to 29C15).

Each program is the import of one side of a pair of `LICENCES` in tests/fastmath_cases.py, with the flags of each
instruction. A `Case` contains the proof of its claim. tests/test_region_fastmath.py compares the table with the import and
with the expected results.

* `some true`: `Licence.Permitted`.
* `some false`: `Licence.Forbidden`.
* `none`: there is no claim. A flag of one side can permit something that the pin does not state exactly.
-/

namespace RegionLicenceTest
open GMIR RegionCore Licence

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
def vgpr2 : Nat := 41190471791154
def obs : List (Nat × Nat) := [(32, vgpr0)]
def tag : String := "fixture-end"

abbrev S := FPFormat.single
abbrev ONE : Nat := 0x3f800000
/-- An integer instruction. It has no flag. -/
def det (i : Inst) : FPInst × Flags := (.base (.det i), {})
def lit (k c : Nat) : FPInst × Flags := (litInst 32 k c, {})
def arg0 : FPInst × Flags := det ⟨32, 0, .input vgpr0⟩
def arg1 : FPInst × Flags := det ⟨32, 1, .input vgpr1⟩
def arg2 : FPInst × Flags := det ⟨32, 2, .input vgpr2⟩
def write (r : Nat) : FPInst × Flags := det ⟨32, vgpr0, .input r⟩

def N : Flags := {}
def C : Flags := { contract := true }
def R : Flags := { reassoc := true }
def A : Flags := { arcp := true }
def F : Flags := { afn := true }
def CA : Flags := { contract := true, arcp := true }
def CR : Flags := { contract := true, reassoc := true }

/-- `%0 * %1 + %2`, with two instructions or with one. -/
def separate (m a : Flags) : Flagged :=
  [arg0, arg1, arg2, (.arith .mul S 3 0 1 6, m), (.arith .add S 4 3 2 7, a), write 4]
def fused (g : Flags) : Flagged := [arg0, arg1, arg2, (.fused .fma S 3 0 1 2 5, g), write 3]
def left (i o : Flags) : Flagged := [arg0, arg1, arg2, (.arith .add S 3 0 1 6, i), (.arith .add S 4 3 2 7, o), write 4]
def right (i o : Flags) : Flagged := [arg0, arg1, arg2, (.arith .add S 3 1 2 6, i), (.arith .add S 4 0 3 7, o), write 4]
def divide (g : Flags) : Flagged := [arg0, arg1, (.arith .div S 2 0 1 4, g), write 2]
def reciprocal (i o : Flags) : Flagged :=
  [arg0, arg1, lit 2 ONE, (.arith .div S 3 2 1 6, i), (.arith .mul S 4 0 3 7, o), write 4]
def third (g : Flags) : Flagged := [arg0, lit 1 0x40400000, (.arith .div S 2 0 1 4, g), write 2]
def product : Flagged := [arg0, lit 1 0x3eaaaaaa, (.arith .mul S 2 0 1 4, N), write 2]
def root (g : Flags) : Flagged := [arg0, (.root S 1 0 3, g), write 1]

/-! With a value flag. `mask` is 3 for `nnan`, 516 for `ninf` and 519 for both. -/

def AN : Flags := { arcp := true, checked := true }
def RI : Flags := { reassoc := true, checked := true }
def FAST : Flags := { contract := true, reassoc := true, arcp := true, afn := true, checked := true }

/-- The tests of an operation with the operands `x` and `y` and the result `v`. `r` is the first new register, and `r + 5`
    is the condition. -/
def tests (mask x y v r : Nat) : Flagged :=
  [det ⟨1, r, .fpClass mask (.input x : Expr 32)⟩, det ⟨1, r + 1, .fpClass mask (.input y : Expr 32)⟩,
   det ⟨1, r + 2, .fpClass mask (.input v : Expr 32)⟩, det ⟨1, r + 3, .bin .or (.input r) (.input (r + 1))⟩,
   det ⟨1, r + 4, .bin .or (.input (r + 3)) (.input (r + 2))⟩, det ⟨1, r + 5, guardExpr (.input (r + 4))⟩]

def divideChecked : Flagged :=
  [arg0, arg1, (.arith .div S 2 0 1 11, AN)] ++ (tests 3 0 1 2 3 ++ select 32 9 8 2 :: [write 9])
/-- `nnan` moved to the new product. -/
def reciprocalMoved : Flagged :=
  [arg0, arg1, lit 2 ONE, (.arith .div S 3 2 1 13, N), (.arith .mul S 4 0 3 14, N)] ++
    (tests 3 0 3 4 5 ++ select 32 11 10 4 :: [write 11])
def leftChecked : Flagged :=
  [arg0, arg1, arg2, (.arith .add S 3 0 1 13, R), (.arith .add S 4 3 2 14, RI)] ++
    (tests 516 3 2 4 5 ++ select 32 11 10 4 :: [write 11])
/-- `ninf` moved to the new outer sum. -/
def rightMoved : Flagged :=
  [arg0, arg1, arg2, (.arith .add S 3 1 2 13, N), (.arith .add S 4 0 3 14, N)] ++
    (tests 516 0 3 4 5 ++ select 32 11 10 4 :: [write 11])
/-- `fast` on both instructions. -/
def separateFast : Flagged :=
  [arg0, arg1, arg2, (.flip S 3 0 24, N), (.flip S 4 1 25, N), (.arith .mul S 5 3 4 26, FAST)] ++
    ((tests 519 0 1 5 6 ++ select 32 12 11 5 :: [(.flip S 13 12 27, N), (.flip S 14 2 28, N)]) ++
      (.arith .add S 15 13 14 29, FAST) :: (tests 519 12 2 15 16 ++ select 32 22 21 15 :: [write 22]))

def Claim (expected : Option Bool) (old new : Flagged) : Prop :=
  match expected with
  | some true => Permitted tag obs old new
  | some false => Forbidden tag obs old new
  | none => idle old = false ∨ idle new = false

structure Case where
  name : String
  expected : Option Bool
  old : Flagged
  new : Flagged
  holds : Claim expected old new

/-! ## The form of a claim -/

def entry (x y z : Nat) : Regs := entryRegs [(32, vgpr0, x), (32, vgpr1, y), (32, vgpr2, z)]
def ins : List (Nat × Nat) := [(32, vgpr0), (32, vgpr1), (32, vgpr2)]

theorem refines {X Y : List FPInst} (sa : X.all FPInst.separate = true) (sb : Y.all FPInst.separate = true)
    (ok : fpRegionOK {} X Y (ins.map fun i => (i.1, i.2, i.2)) (obs.map fun o => (o.1, o.2, o.2)) (afterBlock obs) = true)
    (H : ∀ env (so sn : Regs), Refines (so 32 vgpr0) (sn 32 vgpr0) → Refines (so 32 vgpr1) (sn 32 vgpr1) →
      Refines (so 32 vgpr2) (sn 32 vgpr2) → ∀ ns : List Nat, ∃ ms to tn, fpRun env X ms so = some to ∧
        fpRun env Y ns sn = some tn ∧ Refines (to 32 vgpr0) (tn 32 vgpr0)) :
    (oneBlock tag obs X).Refines (oneBlock tag obs Y) :=
  refines_of_runs (ins := ins) sa sb ok (by decide +kernel) fun env so sn h ns => by
    obtain ⟨ms, to, tn, a, b, c⟩ := H env so sn (h (32, vgpr0) (by decide)) (h (32, vgpr1) (by decide))
      (h (32, vgpr2) (by decide)) ns
    exact ⟨ms, to, tn, a, b, fun o m => by cases List.mem_singleton.1 m; exact c⟩

/-- Both functions have one result for the input `z`, and the results differ. -/
theorem differs {X Y : List FPInst} (z : Regs) (a b : BitVec 32) (sa : X.all FPInst.separate = true)
    (sb : Y.all FPInst.separate = true)
    (H : ∀ env, (∃ tn, fpRun env Y [] z = some tn ∧ tn 32 vgpr0 = .val b) ∧
      ∀ ns, ∃ to, fpRun env X ns z = some to ∧ to 32 vgpr0 = .val a) (ne : a ≠ b) :
    (oneBlock tag obs X).Refuted (oneBlock tag obs Y) :=
  refuted_of_run z [] sa sb fun env => by
    obtain ⟨⟨tn, run, e⟩, old⟩ := H env
    refine ⟨tn, run, fun ns => ?_⟩
    obtain ⟨to, run', e'⟩ := old ns
    exact ⟨to, run', fun h => not_refines_val e' e ne (h (32, vgpr0) (by decide))⟩

/-- One arithmetic site on constants. -/
def site (env : FPEnv) (op : FPOp) (n : Nat) (x y : Value 32) : Value 32 :=
  siteValue₂ 32 (arithRun env op S) (n % 2 ^ S.coins) x y

theorem site_value (env : FPEnv) (op : FPOp) (n : Nat) {x y : BitVec 32} {r : Nat} (nx : S.isNaN x.toNat = false)
    (ny : S.isNaN y.toNat = false) (value : S.arith op x.toNat y.toNat = some r) :
    site env op n (.val x) (.val y) = .val (BitVec.ofNat 32 r) := by
  simp only [site, siteValue₂, arithRun, nx, ny, value, Bool.or_self, Bool.false_eq_true, ite_false]

/-! ## 29C11: `contract` -/

/-- One rewrite, and then the same operation with other register numbers. The product stays for its other uses. -/
theorem fuse (g h k : Flags) (hg : g.contract = true) (hh : h.contract = true) (free : h.checked = false) (hk : idle (fused k) = true) :
    Permitted tag obs (separate g h) (fused k) := by
  refine ⟨hk, _, .step (.contract (pre := [arg0, arg1, arg2]) (mid := []) (v := 5) rfl
    (.plain (post := [write 4]) free) (by decide) ⟨hg, hh⟩ (by decide +kernel) (.here rfl) (by kernel_rfl)) (.refl _), ?_⟩
  refine refines rfl rfl (by kernel_rfl) fun env so sn r0 r1 r2 ns => ?_
  exact ⟨[0, 0, 0, 0, ns.tail.tail.tail.headD 0], _, _, rfl, rfl, siteValue₃_refines _ r0 r1 r2⟩

/-- 29B10: the separate operations give 0, and the fused one gives -2^-46. -/
theorem fused_differs (g h k : Flags) :
    (oneBlock tag obs (erase (separate g h))).Refuted (oneBlock tag obs (erase (fused k))) :=
  differs (entry 0x3f800001 0x3f7ffffe 0xbf800000) 0 0xa8800000#32 rfl rfl
    (fun _ => ⟨⟨_, rfl, by kernel_rfl⟩, fun _ => ⟨_, rfl, by kernel_rfl⟩⟩) (by decide)

theorem no_fuse (g h : Flags) (i : idle (separate g h) = true) : Forbidden tag obs (separate g h) (fused N) :=
  ⟨i, _, .refl _, fused_differs g h N⟩

/-- The new flags permit a fusion that the old function does not permit. -/
theorem contract_added : Forbidden tag obs (separate N N) (separate C C) := by
  refine ⟨by decide, _, .step (.contract (pre := [arg0, arg1, arg2]) (mid := []) (v := 5) rfl
    (.plain (post := [write 4]) rfl) (by decide) ⟨rfl, rfl⟩ (by decide +kernel) (.here rfl) (by kernel_rfl)) (.refl _), ?_⟩
  exact differs (entry 0x3f800001 0x3f7ffffe 0xbf800000) 0 0xa8800000#32 rfl rfl
    (fun _ => ⟨⟨_, rfl, by kernel_rfl⟩, fun _ => ⟨_, rfl, by kernel_rfl⟩⟩) (by decide)

/-! ## 29C12: `reassoc` -/

/-- (2^24 + 1) - 2^24 is 0, and 2^24 + (1 - 2^24) is 1. -/
theorem order_differs (g h k l : Flags) :
    (oneBlock tag obs (erase (left g h))).Refuted (oneBlock tag obs (erase (right k l))) :=
  differs (entry 0x4b800000 0x3f800000 0xcb800000) 0#32 0x3f800000#32 rfl rfl
    (fun env => ⟨⟨_, rfl, Eq.trans (b := site env .add 0 (.val 0x4b800000#32) (site env .add 0 (.val 0x3f800000#32)
        (.val 0xcb800000#32))) (by kernel_rfl) (by
          rw [site_value (r := 0xcb7fffff) env .add 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
          exact site_value (r := 0x3f800000) env .add 0 (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩,
      fun ns => ⟨_, rfl, Eq.trans (b := site env .add (ns.tail.tail.tail.tail.headD 0) (site env .add (ns.tail.tail.tail.headD 0)
        (.val 0x4b800000#32) (.val 0x3f800000#32)) (.val 0xcb800000#32)) (by kernel_rfl) (by
          rw [site_value (r := 0x4b800000) env .add _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]
          exact site_value (r := 0) env .add _ (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩) (by decide)

theorem no_order (g h k l : Flags) (i : idle (left g h) = true) : Forbidden tag obs (left g h) (right k l) :=
  ⟨i, _, .refl _, order_differs g h k l⟩

theorem reassociate : Permitted tag obs (left R R) (right N N) := by
  refine ⟨by decide, _, .step (.reassoc (pre := [arg0, arg1, arg2]) (mid := []) (s' := 9) (v := 10) (v' := 11) rfl
    (.plain (post := [write 4]) rfl) (by decide) ⟨rfl, rfl⟩ (by decide +kernel) (.here rfl)
    ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩) (.refl _), ?_⟩
  refine refines rfl rfl (by kernel_rfl) fun env so sn r0 r1 r2 ns => ?_
  exact ⟨[0, 0, 0, 0, ns.tail.tail.tail.headD 0, ns.tail.tail.tail.tail.headD 0], _, _, rfl, rfl,
    siteValue₂_refines _ r0 (siteValue₂_refines _ r1 r2)⟩

/-! ## 29C13: `arcp` -/

theorem reciprocal_permitted : Permitted tag obs (divide A) (reciprocal N N) := by
  refine ⟨by decide, _, .step (.reciprocal (pre := [arg0, arg1]) (k := 10) (q := 11) (v := 12) (v' := 13) rfl
    (.plain (post := [write 2]) rfl) (by decide) rfl (by decide) ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩) (.refl _), ?_⟩
  refine refines rfl rfl (by kernel_rfl) fun env so sn r0 r1 r2 ns => ?_
  exact ⟨[0, 0, 0, ns.tail.tail.tail.headD 0, ns.tail.tail.tail.tail.headD 0], _, _, rfl, rfl,
    siteValue₂_refines _ r0 (siteValue₂_refines _ (.refl _) r1)⟩

/-- 5 / 3 and 5 * (1 / 3) differ in the last bit. -/
theorem reciprocal_without : Forbidden tag obs (divide N) (reciprocal N N) :=
  ⟨by decide, _, .refl _, differs (entry 0x40a00000 0x40400000 0) 0x3fd55555#32 0x3fd55556#32 rfl rfl
    (fun env => ⟨⟨_, rfl, Eq.trans (b := site env .mul 0 (.val 0x40a00000#32) (site env .div 0 (.val 0x3f800000#32)
        (.val 0x40400000#32))) (by kernel_rfl) (by
          rw [site_value (r := 0x3eaaaaab) env .div 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
          exact site_value (r := 0x3fd55556) env .mul 0 (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩,
      fun ns => ⟨_, rfl, Eq.trans (b := site env .div (ns.tail.tail.headD 0) (.val 0x40a00000#32) (.val 0x40400000#32))
        (by kernel_rfl) (site_value (r := 0x3fd55555) env .div _ (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩)
    (by decide)⟩

/-! ## 29C15: a rewrite flag and a value flag on one instruction

The tests of `nnan` and `ninf` read the original result. A finite original value stays without poison. -/

/-- The result of the tests of a value flag. The tests read `x`, `y` and `v`, and the returned value is `e`. -/
def checkedValue (mask : Nat) (x y v e : Value 32) : Value 32 :=
  let bad := Op.or.eval (Op.or.eval (FPBits.classify mask x) (FPBits.classify mask y)) (FPBits.classify mask v)
  choose (GMIR.requireBit (compareVal .eq (Overflow.uadd.eval bad bad).2 (.val 0#1)) (Op.add.eval bad bad)) e e

theorem choose_refines (c : Value 1) (e : Value 32) : Refines (choose c e e) e := by
  cases c with
  | poison => trivial
  | val b => simp only [choose]; split <;> exact .refl _

theorem checked_refines (mask : Nat) (x y v : Value 32) {e e' : Value 32} (h : Refines e e') :
    Refines (checkedValue mask x y v e) e' := (choose_refines _ e).trans h

theorem cast_refines {x x' y y' : Value 32} (h : Refines x y) (p : x = x') (q : y = y') : Refines x' y' := by
  rw [← p, ← q]; exact h

def flipped (n : Nat) (x : Value 32) : Value 32 := siteValue 32 (flipRun S) (n % 2 ^ 1) x
theorem flipped_zero (x : Value 32) : flipped 0 x = x := by
  cases x with
  | poison => rfl
  | val b => simp only [flipped, siteValue, Nat.zero_mod, flipRun_even, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `a * (1 / b)` in the place of `a / b`. The tests still read the quotient. -/
def divideRewritten : Flagged :=
  [arg0, arg1, lit 40 ONE, (.arith .div S 41 40 1 43, A), (.arith .mul S 42 0 41 44, A), (.arith .div S 2 0 1 11, AN)] ++
    (tests 3 0 1 2 3 ++ select 32 9 8 42 :: [write 9])
theorem divide_step : Step obs divideChecked divideRewritten :=
  .reciprocal (pre := [arg0, arg1]) rfl
    (.guarded (chk := tests 3 0 1 2 3) (post := [write 9]) (r := 9) (g := 8) (e := 42) rfl (by decide +kernel) (by kernel_rfl))
    (by decide) rfl (by decide) ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem reciprocal_checked : Permitted tag obs divideChecked (reciprocal N N) := by
  refine ⟨by decide, _, .step divide_step (.refl _), ?_⟩
  refine refines rfl rfl (by kernel_rfl) fun env so sn r0 r1 r2 ns => ?_
  refine ⟨[0, 0, 0, ns.tail.tail.tail.headD 0, ns.tail.tail.tail.tail.headD 0], _, _, rfl, rfl, ?_⟩
  exact cast_refines (checked_refines 3 (so 32 vgpr0) (so 32 vgpr1) (site env .div 0 (so 32 vgpr0) (so 32 vgpr1))
    (siteValue₂_refines (run := arithRun env .mul S) (ns.tail.tail.tail.tail.headD 0 % 2 ^ S.coins) r0
      (siteValue₂_refines (run := arithRun env .div S) (ns.tail.tail.tail.headD 0 % 2 ^ S.coins) (.refl (.val 0x3f800000#32)) r1)))
    (by kernel_rfl) (by kernel_rfl)

/-- `a + (b + c)` in the place of `(a + b) + c`. The tests still read the original sum. -/
def leftRewritten : Flagged :=
  [arg0, arg1, arg2, (.arith .add S 3 0 1 13, R), (.arith .add S 41 1 2 43, R), (.arith .add S 42 0 41 44, R),
    (.arith .add S 4 3 2 14, RI)] ++ (tests 516 3 2 4 5 ++ select 32 11 10 42 :: [write 11])
theorem left_step : Step obs leftChecked leftRewritten :=
  .reassoc (pre := [arg0, arg1, arg2]) (mid := []) rfl
    (.guarded (chk := tests 516 3 2 4 5) (post := [write 11]) (r := 11) (g := 10) (e := 42) rfl (by decide +kernel) (by kernel_rfl))
    (by decide) ⟨rfl, rfl⟩ (by decide +kernel) (.here rfl) ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem reassociate_checked : Permitted tag obs leftChecked (right N N) := by
  refine ⟨by decide, _, .step left_step (.refl _), ?_⟩
  refine refines rfl rfl (by kernel_rfl) fun env so sn r0 r1 r2 ns => ?_
  refine ⟨[0, 0, 0, 0, ns.tail.tail.tail.headD 0, ns.tail.tail.tail.tail.headD 0], _, _, rfl, rfl, ?_⟩
  exact cast_refines (checked_refines 516 (site env .add 0 (so 32 vgpr0) (so 32 vgpr1)) (so 32 vgpr2)
      (site env .add 0 (site env .add 0 (so 32 vgpr0) (so 32 vgpr1)) (so 32 vgpr2))
    (siteValue₂_refines (run := arithRun env .add S) (ns.tail.tail.tail.tail.headD 0 % 2 ^ S.coins) r0
      (siteValue₂_refines (run := arithRun env .add S) (ns.tail.tail.tail.headD 0 % 2 ^ S.coins) r1 r2)))
    (by kernel_rfl) (by kernel_rfl)

/-- With the largest number M, (-M + M) + M is M, and -M + (M + M) is an infinity. The rewritten function returns the
    infinity. A function with `ninf` on the new sum returns poison, so this rewrite does not permit it. -/
theorem ninf_not_moved : (oneBlock tag obs (erase leftRewritten)).Refuted (oneBlock tag obs (erase rightMoved)) := by
  refine refuted_of_run (entry 0xff7fffff 0x7f7fffff 0x7f7fffff) [] rfl rfl fun env => ?_
  have inner (n : Nat) : site env .add n (.val 0x7f7fffff#32) (.val 0x7f7fffff#32) = .val 0x7f800000#32 :=
    site_value (r := 0x7f800000) env .add n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have outer (n : Nat) : site env .add n (.val 0xff7fffff#32) (.val 0x7f800000#32) = .val 0x7f800000#32 :=
    site_value (r := 0x7f800000) env .add n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have zero (n : Nat) : site env .add n (.val 0xff7fffff#32) (.val 0x7f7fffff#32) = .val 0#32 :=
    site_value (r := 0) env .add n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have last (n : Nat) : site env .add n (.val 0#32) (.val 0x7f7fffff#32) = .val 0x7f7fffff#32 :=
    site_value (r := 0x7f7fffff) env .add n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨_, rfl, fun ns => ⟨_, rfl, fun h => ?_⟩⟩
  refine not_refines_poison (a := 0x7f800000#32) ?_ ?_ (h (32, vgpr0) (by decide))
  · refine Eq.trans (b := checkedValue 516 (site env .add (ns.tail.tail.tail.headD 0) (.val 0xff7fffff#32) (.val 0x7f7fffff#32))
      (.val 0x7f7fffff#32) (site env .add (ns.tail.tail.tail.tail.tail.tail.headD 0)
        (site env .add (ns.tail.tail.tail.headD 0) (.val 0xff7fffff#32) (.val 0x7f7fffff#32)) (.val 0x7f7fffff#32))
      (site env .add (ns.tail.tail.tail.tail.tail.headD 0) (.val 0xff7fffff#32)
        (site env .add (ns.tail.tail.tail.tail.headD 0) (.val 0x7f7fffff#32) (.val 0x7f7fffff#32)))) (by kernel_rfl) ?_
    rw [inner, outer, zero, last]
    kernel_rfl
  · refine Eq.trans (b := checkedValue 516 (.val 0xff7fffff#32) (site env .add 0 (.val 0x7f7fffff#32) (.val 0x7f7fffff#32))
      (site env .add 0 (.val 0xff7fffff#32) (site env .add 0 (.val 0x7f7fffff#32) (.val 0x7f7fffff#32)))
      (site env .add 0 (.val 0xff7fffff#32) (site env .add 0 (.val 0x7f7fffff#32) (.val 0x7f7fffff#32)))) (by kernel_rfl) ?_
    rw [inner, outer]
    kernel_rfl

/-- The tests of `ninf` around the new sum. No sequence of rewrites gives this function. -/
def leftWrong : Flagged :=
  [arg0, arg1, arg2, (.arith .add S 3 0 1 13, R), (.arith .add S 41 1 2 43, R), (.arith .add S 4 0 41 44, R)] ++
    (tests 516 3 2 4 5 ++ select 32 11 10 4 :: [write 11])
theorem ninf_tests_stay : ¬ Steps obs leftChecked leftWrong := fun h => by
  have := h.checked (x := (.arith .add S 4 3 2 14, RI)) rfl (by simp [leftChecked])
  simp [leftWrong, arg0, arg1, arg2, det, tests, select, write, R, RI] at this

/-- The same for `nnan` and `arcp`: +0 / 2^-149 is +0, and the product of +0 and the infinite inverse is a NaN. -/
def divideWrong : Flagged :=
  [arg0, arg1, lit 40 ONE, (.arith .div S 41 40 1 43, A), (.arith .mul S 2 0 41 44, A)] ++
    (tests 3 0 1 2 3 ++ select 32 9 8 2 :: [write 9])
theorem nnan_tests_stay : ¬ Steps obs divideChecked divideWrong := fun h => by
  have := h.checked (x := (.arith .div S 2 0 1 11, AN)) rfl (by simp [divideChecked])
  simp [divideWrong, arg0, arg1, lit, litInst, det, tests, select, write, A, AN] at this

/-- `fast` on a product and a sum permits the fused operation. The tests of both instructions stay. -/
theorem fuse_checked : Permitted tag obs separateFast (fused N) := by
  refine ⟨by decide, _, .step (.contract (pre := [arg0, arg1, arg2, (.flip S 3 0 24, N), (.flip S 4 1 25, N)])
    (mid := tests 519 0 1 5 6 ++ select 32 12 11 5 :: [(.flip S 13 12 27, N), (.flip S 14 2 28, N)]) (v := 43) rfl
    (.guarded (chk := tests 519 12 2 15 16) (post := [write 22]) (r := 22) (g := 21) (e := 42) rfl (by decide +kernel)
      (by kernel_rfl)) (by decide) ⟨rfl, rfl⟩ (by decide +kernel)
    (.select (chk := tests 519 0 1 5 6) (mid := [(.flip S 13 12 27, N), (.flip S 14 2 28, N)]) (by decide +kernel)
      (.flip (chk := []) (mid := [(.flip S 14 2 28, N)]) rfl (.here (by decide +kernel)))) (by kernel_rfl)) (.refl _), ?_⟩
  refine refines rfl rfl (by kernel_rfl) fun env so sn r0 r1 r2 ns => ?_
  refine ⟨List.replicate 15 0 ++ [ns.tail.tail.tail.headD 0], _, _, rfl, rfl, ?_⟩
  let m := checkedValue 519 (so 32 vgpr0) (so 32 vgpr1)
    (site env .mul 0 (flipped 0 (so 32 vgpr0)) (flipped 0 (so 32 vgpr1)))
    (site env .mul 0 (flipped 0 (so 32 vgpr0)) (flipped 0 (so 32 vgpr1)))
  have value : Refines
      (siteValue₃ 32 (fusedRun env .fma S) (ns.tail.tail.tail.headD 0 % 2 ^ FPFused.fma.coins S) (flipped 0 (so 32 vgpr0))
        (flipped 0 (so 32 vgpr1)) (flipped 0 (so 32 vgpr2)))
      (siteValue₃ 32 (fusedRun env .fma S) (ns.tail.tail.tail.headD 0 % 2 ^ FPFused.fma.coins S) (sn 32 vgpr0) (sn 32 vgpr1)
        (sn 32 vgpr2)) := by
    simp only [flipped_zero]; exact siteValue₃_refines _ r0 r1 r2
  exact cast_refines (checked_refines 519 m (so 32 vgpr2) (site env .add 0 (flipped 0 m) (flipped 0 (so 32 vgpr2))) value)
    (by kernel_rfl) (by kernel_rfl)

/-! ## Report -/

/-- tests/test_region_fastmath.py compares this table with the import of `LICENCES`. -/
def cases : List Case :=
  [⟨"fuse", some true, separate C C, fused N, fuse C C N rfl rfl rfl (by decide)⟩,
   ⟨"fuse_keeps_flag", some true, separate C C, fused C, fuse C C C rfl rfl rfl (by decide)⟩,
   ⟨"fuse_without", some false, separate N N, fused N, no_fuse N N (by decide)⟩,
   ⟨"fuse_only_mul", some false, separate C N, fused N, no_fuse C N (by decide)⟩,
   ⟨"fuse_only_add", some false, separate N C, fused N, no_fuse N C (by decide)⟩,
   ⟨"fuse_not_required", some true, separate C C, separate N N, .ignore tag obs rfl (by decide)⟩,
   ⟨"contract_added", some false, separate N N, separate C C, contract_added⟩,
   ⟨"contract_is_not_reassoc", some false, left C C, right C C, no_order C C C C (by decide)⟩,
   ⟨"reassociate", some true, left R R, right N N, reassociate⟩,
   ⟨"reassociate_without", some false, left N N, right N N, no_order N N N N (by decide)⟩,
   ⟨"reassoc_not_required", some true, left R R, left N N, .ignore tag obs rfl (by decide)⟩,
   ⟨"reassociate_one_flag", none, left N R, right N N, .inl (by decide)⟩,
   ⟨"reciprocal", some true, divide A, reciprocal N N, reciprocal_permitted⟩,
   ⟨"reciprocal_without", some false, divide N, reciprocal N N, reciprocal_without⟩,
   ⟨"arcp_not_required", some true, divide A, divide N, .ignore tag obs rfl (by decide)⟩,
   ⟨"arcp_other_value", none, third A, product, .inl (by decide)⟩,
   ⟨"afn_not_used", some true, root F, root N, .ignore tag obs rfl (by decide)⟩,
   ⟨"afn_other_value", none, divide F, reciprocal N N, .inl (by decide)⟩,
   ⟨"afn_added", none, root N, root F, .inr (by decide)⟩,
   ⟨"no_union", some false, separate C A, fused N, no_fuse C A (by decide)⟩,
   ⟨"intersection", some true, separate CA CR, fused C, fuse CA CR C rfl rfl rfl (by decide)⟩,
   ⟨"fuse_fast", some true, separateFast, fused N, fuse_checked⟩,
   ⟨"reassociate_ninf", some true, leftChecked, right N N, reassociate_checked⟩,
   ⟨"reassociate_ninf_moved", none, leftChecked, rightMoved, .inl (by decide)⟩,
   ⟨"reciprocal_nnan", some true, divideChecked, reciprocal N N, reciprocal_checked⟩,
   ⟨"reciprocal_nnan_moved", none, divideChecked, reciprocalMoved, .inl (by decide)⟩]

#print axioms cases
#print axioms Steps.checked
#print axioms ninf_not_moved
#print axioms ninf_tests_stay
#print axioms nnan_tests_stay
#print axioms Step.not_idle
#print axioms Permitted.not_forbidden
#print axioms refines_of_runs
#print axioms refuted_of_run

open Lean in
/-- The rewrite flags as `FPProgram.licences` of integration/region_float.py gives them. -/
def flags (P : Flagged) : Json :=
  toJson (P.zipIdx.filterMap fun ((_, G), k) =>
    let names := (if G.contract then ["contract"] else []) ++ (if G.reassoc then ["reassoc"] else []) ++
      (if G.arcp then ["arcp"] else []) ++ (if G.afn then ["afn"] else [])
    if names.isEmpty then none
    else some (toJson [toJson 0, toJson k, toJson (names ++ if G.checked then ["checked"] else [])]))

open Lean in
#eval IO.println (Json.mkObj (cases.map fun c => (c.name, toJson [toJson c.expected,
  (oneBlock tag obs (erase c.old)).json, flags c.old, (oneBlock tag obs (erase c.new)).json, flags c.new]))).compress

end RegionLicenceTest
