import GMIR.FPFlags
import GMIR.FPWideRules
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

The theorems with `not_moved` are the regressions for a value flag: a test of `nnan` or `ninf` never reads a rewritten value.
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
/-- The observed register. -/
def o : Nat × Nat := (32, vgpr0)
def tag : String := "fixture-end"
/-- The first new register, 2^46. It is larger than each register of the programs. -/
abbrev K : Nat := 70368744177664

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
  [arg0, arg1, arg2, (.arith .mul S 3 0 1, m), (.arith .add S 4 3 2, a), write 4]
def fused (g : Flags) : Flagged := [arg0, arg1, arg2, (.wide (.fma S) 3 0 1 2, g), write 3]
def left (i o : Flags) : Flagged := [arg0, arg1, arg2, (.arith .add S 3 0 1, i), (.arith .add S 4 3 2, o), write 4]
def right (i o : Flags) : Flagged := [arg0, arg1, arg2, (.arith .add S 3 1 2, i), (.arith .add S 4 0 3, o), write 4]
def divide (g : Flags) : Flagged := [arg0, arg1, (.arith .div S 2 0 1, g), write 2]
def reciprocal (i o : Flags) : Flagged :=
  [arg0, arg1, lit 2 ONE, (.arith .div S 3 2 1, i), (.arith .mul S 4 0 3, o), write 4]
def third (g : Flags) : Flagged := [arg0, lit 1 0x40400000, (.arith .div S 2 0 1, g), write 2]
def product : Flagged := [arg0, lit 1 0x3eaaaaaa, (.arith .mul S 2 0 1, N), write 2]
def root (g : Flags) : Flagged := [arg0, (.root S 1 0, g), write 1]

/-! With a value flag. `mask` is 3 for `nnan`, 516 for `ninf` and 519 for both. -/

def FAST : Flags := { contract := true, reassoc := true, arcp := true, afn := true }

/-- The last instruction of a value flag: register `r` is `d`, or poison if the condition `g` is poison. -/
def select (w r g d : Nat) : FPInst × Flags := (.base (.det ⟨w, r, .select (.input g) (.input d) (.input d)⟩), {})

/-- The tests of an operation with the operands `x` and `y` and the result `v`. `r` is the first new register, and `r + 5`
    is the condition. -/
def tests (mask x y v r : Nat) : Flagged :=
  [det ⟨1, r, .fpClass mask (.input x : Expr 32)⟩, det ⟨1, r + 1, .fpClass mask (.input y : Expr 32)⟩,
   det ⟨1, r + 2, .fpClass mask (.input v : Expr 32)⟩, det ⟨1, r + 3, .bin .or (.input r) (.input (r + 1))⟩,
   det ⟨1, r + 4, .bin .or (.input (r + 3)) (.input (r + 2))⟩, det ⟨1, r + 5, guardExpr (.input (r + 4))⟩]

def divideChecked : Flagged :=
  [arg0, arg1, (.arith .div S 2 0 1, A)] ++ (tests 3 0 1 2 3 ++ select 32 9 8 2 :: [write 9])
/-- `nnan` moved to the new product. -/
def reciprocalMoved : Flagged :=
  [arg0, arg1, lit 2 ONE, (.arith .div S 3 2 1, N), (.arith .mul S 4 0 3, N)] ++
    (tests 3 0 3 4 5 ++ select 32 11 10 4 :: [write 11])
def leftChecked : Flagged :=
  [arg0, arg1, arg2, (.arith .add S 3 0 1, R), (.arith .add S 4 3 2, R)] ++
    (tests 516 3 2 4 5 ++ select 32 11 10 4 :: [write 11])
/-- `ninf` moved to the new outer sum. -/
def rightMoved : Flagged :=
  [arg0, arg1, arg2, (.arith .add S 3 1 2, N), (.arith .add S 4 0 3, N)] ++
    (tests 516 0 3 4 5 ++ select 32 11 10 4 :: [write 11])
/-- `((x + y) + y) + x`, with `ninf` on the last sum. -/
def twice : Flagged :=
  [arg0, arg1, (.arith .add S 2 0 1, R), (.arith .add S 3 2 1, R), (.arith .add S 4 3 0, R)] ++
    (tests 516 3 0 4 5 ++ select 32 11 10 4 :: [write 11])
/-- `x + (y + (y + x))`. -/
def nested : Flagged :=
  [arg0, arg1, (.arith .add S 2 1 0, N), (.arith .add S 3 1 2, N), (.arith .add S 4 0 3, N), write 4]
/-- `(x + (y + y)) + x`, with `ninf` on the last sum. -/
def twiceMoved : Flagged :=
  [arg0, arg1, (.arith .add S 2 1 1, N), (.arith .add S 3 0 2, N), (.arith .add S 4 3 0, N)] ++
    (tests 516 3 0 4 5 ++ select 32 11 10 4 :: [write 11])
/-- `fast` on both instructions. -/
def separateFast : Flagged :=
  [arg0, arg1, arg2, (.flip S 3 0, N), (.flip S 4 1, N), (.arith .mul S 5 3 4, FAST)] ++
    ((tests 519 0 1 5 6 ++ select 32 12 11 5 :: [(.flip S 13 12, N), (.flip S 14 2, N)]) ++
      (.arith .add S 15 13 14, FAST) :: (tests 519 12 2 15 16 ++ select 32 22 21 15 :: [write 22]))

def Claim (expected : Option Bool) (old new : Flagged) : Prop :=
  match expected with
  | some true => Permitted tag o old new
  | some false => Forbidden tag o old new
  | none => idle old = false ∨ idle new = false

structure Case where
  name : String
  expected : Option Bool
  old : Flagged
  new : Flagged
  holds : Claim expected old new

/-! ## The form of a claim -/

def entry (x y z : Nat) : Regs := entryRegs [(32, vgpr0, x), (32, vgpr1, y), (32, vgpr2, z)]

/-- Both functions have one result for the input `z`, and the results differ. -/
theorem differs {X Y : List FPInst} {dx : X.all FPInst.direct = true} {dy : Y.all FPInst.direct = true} (z : Regs) (a b : BitVec 32)
    (H : ∀ env, (∃ tn, fpRun env Y [] z = some tn ∧ tn 32 vgpr0 = .val b) ∧
      ∀ ns, ∃ to, fpRun env X ns z = some to ∧ to 32 vgpr0 = .val a) (ne : a ≠ b) :
    (oneBlock tag [o] X dx).Refuted (oneBlock tag [o] Y dy) :=
  refuted_of_run z [] fun env => by
    obtain ⟨⟨tn, run, e⟩, old⟩ := H env
    refine ⟨tn, run, fun ns => ?_⟩
    obtain ⟨to, run', e'⟩ := old ns
    exact ⟨to, run', fun h => not_refines_val e' e ne (h (32, vgpr0) (by decide))⟩

/-- One arithmetic site on constants. -/
def site (env : FPEnv) (op : FPArithOp) (n : Nat) (x y : Value 32) : Value 32 :=
  siteValue₂ 32 (arithRun env op S) (n % 2 ^ S.coins) x y

theorem site_value (env : FPEnv) (op : FPArithOp) (n : Nat) {x y : BitVec 32} {r : Nat} (nx : S.isNaN x.toNat = false)
    (ny : S.isNaN y.toNat = false) (value : S.arith op x.toNat y.toNat = some r) :
    site env op n (.val x) (.val y) = .val (BitVec.ofNat 32 r) := by
  simp only [site, siteValue₂, arithRun, nx, ny, value, Bool.or_self, Bool.false_eq_true, ite_false]

/-- Only `bf16` has two readings of G_FMA. -/
theorem fmaValue_single (twice : Bool) (x y z : Nat) : fmaValue twice S x y z = S.fused x y z := by
  unfold fmaValue
  split
  · next h => exact absurd h.2 (by decide)
  · rfl

/-- One G_FMA on constants. -/
def fusedSite (env : FPEnv) (n : Nat) (x y z : Value 32) : Value 32 :=
  siteValue₃ 32 ((FPWide.fma S).run env) (n % 2 ^ (FPWide.fma S).coins) x y z

theorem fusedSite_value (env : FPEnv) (n : Nat) {x y z : BitVec 32} {r : Nat} (nx : S.isNaN x.toNat = false)
    (ny : S.isNaN y.toNat = false) (nz : S.isNaN z.toNat = false) (value : S.fused x.toNat y.toNat z.toNat = some r) :
    fusedSite env n (.val x) (.val y) (.val z) = .val (BitVec.ofNat 32 r) := by
  simp only [fusedSite, siteValue₃, FPWide.run, fmaRun, fmaValue_single, nx, ny, nz, value, Bool.or_self, Bool.false_eq_true,
    ite_false]

/-- The fused operation on the operands of 29B10. -/
theorem fused_number (env : FPEnv) :
    fusedSite env 0 (.val 0x3f800001#32) (.val 0x3f7ffffe#32) (.val 0xbf800000#32) = .val 0xa8800000#32 :=
  fusedSite_value (r := 0xa8800000) env 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## 29C11: `contract` -/

/-- The copy of `separate`. A COPY has no instruction in it. -/
def productSum (g h : Flags) : Flagged :=
  [(.arith .mul S K vgpr0 vgpr1, g), (.arith .add S (K + 1) K vgpr2, h)]
def productFused (g h : Flags) : Flagged :=
  [(.arith .mul S K vgpr0 vgpr1, g), (.wide (.fma S) (K + 1) vgpr0 vgpr1 vgpr2, g.inter h)]
theorem fuse_step (X : Flagged) (g h : Flags) (hg : g.contract = true) (hh : h.contract = true) :
    Step o (32, K + 1) X (productSum g h) (productFused g h) :=
  .contract (pre := []) (mid := []) rfl (by decide) ⟨hg, hh⟩ (by kernel_rfl) (.here rfl)

/-- One rewrite, and then the same operation with other register numbers. The product stays for its other uses. -/
theorem fuse (g h k : Flags) (hg : g.contract = true) (hh : h.contract = true) (hk : idle (fused k) = true) :
    Permitted tag o (separate g h) (fused k) := by
  refine .of_copy (k := K) (Q := productSum g h) (q := K + 1) hk (by kernel_rfl) (by kernel_rfl)
    (fuse_step _ g h hg hh) (.refl _) fun env s ns => ?_
  exact ⟨[0, ns.tail.tail.tail.headD 0], _, _, rfl, rfl,
    siteValue₃_refines (x := s 32 vgpr0) (y := s 32 vgpr1) (z := s 32 vgpr2) _ (.refl _) (.refl _) (.refl _)⟩

/-- 29B10: the separate operations give 0, and the fused one gives -2^-46. -/
theorem fused_differs (g h k : Flags) :
    (oneBlock tag [o] (erase (separate g h))).Refuted (oneBlock tag [o] (erase (fused k))) :=
  differs (entry 0x3f800001 0x3f7ffffe 0xbf800000) 0 0xa8800000#32
    (fun env => ⟨⟨_, rfl, Eq.trans (b := fusedSite env 0 (.val 0x3f800001#32) (.val 0x3f7ffffe#32) (.val 0xbf800000#32))
        (by kernel_rfl) (fused_number env)⟩, fun _ => ⟨_, rfl, by kernel_rfl⟩⟩) (by decide)

theorem no_fuse (g h : Flags) (i : idle (separate g h) = true) : Forbidden tag o (separate g h) (fused N) :=
  ⟨i, _, .same, by fp_direct, by fp_direct, fused_differs g h N⟩

/-- The new flags permit a fusion that the old function does not permit. -/
theorem contract_added : Forbidden tag o (separate N N) (separate C C) := by
  refine ⟨by decide, _, .rewritten (k := K) (Q := productSum C C) (q := K + 1) (by kernel_rfl) (by kernel_rfl)
    (fuse_step _ C C rfl rfl) (.refl _), by fp_direct, by fp_direct, ?_⟩
  exact differs (entry 0x3f800001 0x3f7ffffe 0xbf800000) 0 0xa8800000#32
    (fun env => ⟨⟨_, rfl, Eq.trans (b := fusedSite env 0 (.val 0x3f800001#32) (.val 0x3f7ffffe#32) (.val 0xbf800000#32))
        (by kernel_rfl) (fused_number env)⟩, fun _ => ⟨_, rfl, by kernel_rfl⟩⟩) (by decide)

/-! ## 29C12: `reassoc` -/

/-- (2^24 + 1) - 2^24 is 0, and 2^24 + (1 - 2^24) is 1. -/
theorem order_differs (g h k l : Flags) :
    (oneBlock tag [o] (erase (left g h))).Refuted (oneBlock tag [o] (erase (right k l))) :=
  differs (entry 0x4b800000 0x3f800000 0xcb800000) 0#32 0x3f800000#32
    (fun env => ⟨⟨_, rfl, Eq.trans (b := site env .add 0 (.val 0x4b800000#32) (site env .add 0 (.val 0x3f800000#32)
        (.val 0xcb800000#32))) (by kernel_rfl) (by
          rw [site_value (r := 0xcb7fffff) env .add 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
          exact site_value (r := 0x3f800000) env .add 0 (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩,
      fun ns => ⟨_, rfl, Eq.trans (b := site env .add (ns.tail.tail.tail.tail.headD 0) (site env .add (ns.tail.tail.tail.headD 0)
        (.val 0x4b800000#32) (.val 0x3f800000#32)) (.val 0xcb800000#32)) (by kernel_rfl) (by
          rw [site_value (r := 0x4b800000) env .add _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]
          exact site_value (r := 0) env .add _ (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩) (by decide)

theorem no_order (g h k l : Flags) (i : idle (left g h) = true) : Forbidden tag o (left g h) (right k l) :=
  ⟨i, _, .same, by fp_direct, by fp_direct, order_differs g h k l⟩

/-- The copy of `left` and of `leftChecked`. It has no tests. -/
def sums : Flagged := [(.arith .add S K vgpr0 vgpr1, R), (.arith .add S (K + 1) K vgpr2, R)]
def sums' : Flagged :=
  [(.arith .add S K vgpr0 vgpr1, R), (.arith .add S (K + 2) vgpr1 vgpr2, R), (.arith .add S (K + 1) vgpr0 (K + 2), R)]
theorem sums_step (X : Flagged) (new : fresh o (32, K + 1) X sums (32, K + 2) = true) : Step o (32, K + 1) X sums sums' :=
  .reassoc (pre := []) (mid := []) rfl (by decide) ⟨rfl, rfl⟩ (by kernel_rfl) (.here rfl) new

/-- `a + (b + c)` in the place of `(a + b) + c`. -/
theorem sums_permitted {X : Flagged} (copied : copy K X o = some (sums, K + 1)) (sep : apart o (K + 1) X sums = true)
    (new : fresh o (32, K + 1) X sums (32, K + 2) = true) (direct : (erase X).all FPInst.direct = true := by fp_direct) :
    Permitted tag o X (right N N) := by
  refine .of_copy (by decide) copied sep (sums_step _ new) (.refl _) fun env s ns => ?_
  exact ⟨[0, ns.tail.tail.tail.headD 0, ns.tail.tail.tail.tail.headD 0], _, _, rfl, rfl,
    siteValue₂_refines (x := s 32 vgpr0) _ (.refl _)
      (siteValue₂_refines (x := s 32 vgpr1) (y := s 32 vgpr2) _ (.refl _) (.refl _))⟩

theorem reassociate : Permitted tag o (left R R) (right N N) :=
  sums_permitted (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-! ## 29C13: `arcp` -/

/-- The copy of `divide` and of `divideChecked`. -/
def quotients : Flagged := [(.arith .div S K vgpr0 vgpr1, A)]
def quotients' : Flagged :=
  [(.base (.det ⟨S.width, K + 1, .lit (BitVec.ofNat S.width S.oneBits)⟩), {}), (.arith .div S (K + 2) (K + 1) vgpr1, A),
    (.arith .mul S K vgpr0 (K + 2), A)]

/-- `a * (1 / b)` in the place of `a / b`. -/
theorem quotients_permitted {X : Flagged} (copied : copy K X o = some (quotients, K)) (sep : apart o K X quotients = true)
    (new : fresh o (32, K) X quotients (32, K + 1) = true ∧ fresh o (32, K) X quotients (32, K + 2) = true)
    (direct : (erase X).all FPInst.direct = true := by fp_direct) :
    Permitted tag o X (reciprocal N N) := by
  refine .of_copy (S := quotients') (by decide) copied sep
    (.reciprocal (pre := []) rfl (by decide) rfl (by decide) new) (.refl _) fun env s ns => ?_
  exact ⟨[0, ns.tail.tail.tail.headD 0, ns.tail.tail.tail.tail.headD 0], _, _, rfl, rfl,
    siteValue₂_refines (x := s 32 vgpr0) _ (.refl _) (siteValue₂_refines (y := s 32 vgpr1) _ (.refl _) (.refl _))⟩

theorem reciprocal_permitted : Permitted tag o (divide A) (reciprocal N N) :=
  quotients_permitted (by kernel_rfl) (by kernel_rfl) ⟨by kernel_rfl, by kernel_rfl⟩

/-- 5 / 3 and 5 * (1 / 3) differ in the last bit. -/
theorem reciprocal_without : Forbidden tag o (divide N) (reciprocal N N) :=
  ⟨by decide, _, .same, by fp_direct, by fp_direct, differs (entry 0x40a00000 0x40400000 0) 0x3fd55555#32 0x3fd55556#32
    (fun env => ⟨⟨_, rfl, Eq.trans (b := site env .mul 0 (.val 0x40a00000#32) (site env .div 0 (.val 0x3f800000#32)
        (.val 0x40400000#32))) (by kernel_rfl) (by
          rw [site_value (r := 0x3eaaaaab) env .div 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
          exact site_value (r := 0x3fd55556) env .mul 0 (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩,
      fun ns => ⟨_, rfl, Eq.trans (b := site env .div (ns.tail.tail.headD 0) (.val 0x40a00000#32) (.val 0x40400000#32))
        (by kernel_rfl) (site_value (r := 0x3fd55555) env .div _ (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩)
    (by decide)⟩

/-! ## 29C15: a rewrite flag and a value flag on one instruction

The original function stays complete, and its tests read original values only. The value of the copy has no test. -/

theorem reciprocal_checked : Permitted tag o divideChecked (reciprocal N N) :=
  quotients_permitted (by kernel_rfl) (by kernel_rfl) ⟨by kernel_rfl, by kernel_rfl⟩

theorem reassociate_checked : Permitted tag o leftChecked (right N N) :=
  sums_permitted (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

def flipped (n : Nat) (x : Value 32) : Value 32 := siteValue 32 (flipRun S) (n % 2 ^ 1) x
theorem flipped_zero (x : Value 32) : flipped 0 x = x := by
  cases x with
  | poison => rfl
  | val b => simp only [flipped, siteValue, Nat.zero_mod, flipRun_even, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The copy of `separateFast`. It has the choices of `nsz`, and no test. -/
def fastCopy : Flagged :=
  [(.flip S K vgpr0, N), (.flip S (K + 1) vgpr1, N), (.arith .mul S (K + 2) K (K + 1), FAST),
    (.flip S (K + 3) (K + 2), N), (.flip S (K + 4) vgpr2, N), (.arith .add S (K + 5) (K + 3) (K + 4), FAST)]

/-- `fast` on a product and a sum permits the fused operation. -/
theorem fuse_checked : Permitted tag o separateFast (fused N) := by
  refine .of_copy (k := K) (Q := fastCopy) (q := K + 5) (by decide) (by kernel_rfl) (by kernel_rfl)
    (.contract (pre := [(.flip S K vgpr0, N), (.flip S (K + 1) vgpr1, N)])
      (mid := [(.flip S (K + 3) (K + 2), N), (.flip S (K + 4) vgpr2, N)]) (post := []) rfl
      (by decide) ⟨rfl, rfl⟩ (by kernel_rfl) (.flip (pre := []) (mid := [(.flip S (K + 4) vgpr2, N)]) rfl
        (.here (by kernel_rfl)))) (.refl _)
    fun env s ns => ?_
  refine ⟨[0, 0, 0, 0, 0, ns.tail.tail.tail.headD 0], _, _, rfl, rfl, ?_⟩
  have value : Refines
      (siteValue₃ 32 ((FPWide.fma S).run env) (ns.tail.tail.tail.headD 0 % 2 ^ (FPWide.fma S).coins) (flipped 0 (s 32 vgpr0))
        (flipped 0 (s 32 vgpr1)) (flipped 0 (s 32 vgpr2)))
      (siteValue₃ 32 ((FPWide.fma S).run env) (ns.tail.tail.tail.headD 0 % 2 ^ (FPWide.fma S).coins) (s 32 vgpr0) (s 32 vgpr1)
        (s 32 vgpr2)) := by
    simp only [flipped_zero]; exact .refl _
  exact value

/-! ## No sequence of rewrites moves a value flag

`M` is the largest number. In each case the original result is a number, and the new function gives poison, because its test
reads a rewritten value. `not_permitted_of_poison` covers each sequence of rewrites. -/

/-- The value that the tests of a value flag give. They read the operands `x` and `y` and the result `v`. -/
def checkedValue (mask : Nat) (x y v : Value 32) : Value 32 :=
  let bad := Op.or.eval (Op.or.eval (FPBits.classify mask x) (FPBits.classify mask y)) (FPBits.classify mask v)
  choose (GMIR.requireBit (compareVal .eq (Overflow.uadd.eval bad bad).2 (.val 0#1)) (Op.add.eval bad bad)) v v

/-- A claim holds for each environment, so one environment is sufficient against it. -/
def someEnv : FPEnv := FPEnv.none

theorem defined_value {x : Value 32} (b : BitVec 32) (e : x = .val b) : x ≠ .poison := by rw [e]; simp

theorem zero_div (n : Nat) : site someEnv .div n (.val 0#32) (.val 1#32) = .val 0#32 :=
  site_value (r := 0) _ .div n (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem add_zero (n : Nat) : site someEnv .add n (.val 0xff7fffff#32) (.val 0x7f7fffff#32) = .val 0#32 :=
  site_value (r := 0) _ .add n (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem add_zero' (n : Nat) : site someEnv .add n (.val 0x7f7fffff#32) (.val 0xff7fffff#32) = .val 0#32 :=
  site_value (r := 0) _ .add n (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem add_same (n : Nat) : site someEnv .add n (.val 0#32) (.val 0x7f7fffff#32) = .val 0x7f7fffff#32 :=
  site_value (r := 0x7f7fffff) _ .add n (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The first counterexample: +0 / 2^-149 is +0, and the product of +0 and the infinite inverse is a NaN. -/
theorem nnan_not_moved : ¬ Permitted tag o divideChecked reciprocalMoved := by
  refine not_permitted_of_poison (entry 0 1 0) someEnv [] (fun ns => ⟨_, rfl, defined_value 0#32 ?_⟩)
    ⟨_, rfl, by kernel_rfl⟩
  refine Eq.trans (b := checkedValue 3 (.val 0#32) (.val 1#32) (site someEnv .div (ns.tail.tail.headD 0) (.val 0#32) (.val 1#32)))
    (by kernel_rfl) ?_
  rw [zero_div]; kernel_rfl

/-- (-M + M) + M is M, and -M + (M + M) is an infinity. -/
theorem ninf_not_moved : ¬ Permitted tag o leftChecked rightMoved := by
  refine not_permitted_of_poison (entry 0xff7fffff 0x7f7fffff 0x7f7fffff) someEnv []
    (fun ns => ⟨_, rfl, defined_value 0x7f7fffff#32 ?_⟩) ⟨_, rfl, by kernel_rfl⟩
  refine Eq.trans (b := checkedValue 516 (site someEnv .add (ns.tail.tail.tail.headD 0) (.val 0xff7fffff#32) (.val 0x7f7fffff#32))
    (.val 0x7f7fffff#32) (site someEnv .add (ns.tail.tail.tail.tail.headD 0)
      (site someEnv .add (ns.tail.tail.tail.headD 0) (.val 0xff7fffff#32) (.val 0x7f7fffff#32)) (.val 0x7f7fffff#32)))
    (by kernel_rfl) ?_
  rw [add_zero, add_same]; kernel_rfl

/-- For x = -M and y = M, `twice` is 0 and no test finds an infinity. -/
theorem twice_defined (ns : List Nat) : ∃ a, fpRun someEnv (erase twice) ns (entry 0xff7fffff 0x7f7fffff 0) = some a ∧
    a o.1 o.2 ≠ .poison := by
  refine ⟨_, rfl, defined_value 0#32 ?_⟩
  refine Eq.trans (b := checkedValue 516
    (site someEnv .add (ns.tail.tail.tail.headD 0)
      (site someEnv .add (ns.tail.tail.headD 0) (.val 0xff7fffff#32) (.val 0x7f7fffff#32)) (.val 0x7f7fffff#32))
    (.val 0xff7fffff#32) (site someEnv .add (ns.tail.tail.tail.tail.headD 0)
      (site someEnv .add (ns.tail.tail.tail.headD 0)
        (site someEnv .add (ns.tail.tail.headD 0) (.val 0xff7fffff#32) (.val 0x7f7fffff#32)) (.val 0x7f7fffff#32))
      (.val 0xff7fffff#32))) (by kernel_rfl) ?_
  rw [add_zero, add_same, add_zero']; kernel_rfl
theorem twice_moved : ∃ b, fpRun someEnv (erase twiceMoved) [] (entry 0xff7fffff 0x7f7fffff 0) = some b ∧
    b o.1 o.2 = .poison := ⟨_, rfl, by kernel_rfl⟩

/-- The second counterexample, with two rewrites: first the last sum becomes `s + (y + x)`, then its old operand `t` becomes
    `x + (y + y)`, which is an infinity. -/
theorem ninf_not_moved_twice : ¬ Permitted tag o twice twiceMoved :=
  not_permitted_of_poison _ someEnv [] twice_defined twice_moved

/-! One sequence of three rewrites, with its programs. -/

/-- The copy of `twice`. -/
def three0 : Flagged :=
  [(.arith .add S K vgpr0 vgpr1, R), (.arith .add S (K + 1) K vgpr1, R), (.arith .add S (K + 2) (K + 1) vgpr0, R)]
/-- `t + x` is now `s + (y + x)`. -/
def three1 : Flagged :=
  [(.arith .add S K vgpr0 vgpr1, R), (.arith .add S (K + 1) K vgpr1, R), (.arith .add S (K + 3) vgpr1 vgpr0, R),
    (.arith .add S (K + 2) K (K + 3), R)]
/-- `t = s + y` is now `x + (y + y)`. No test reads it. -/
def three2 : Flagged :=
  [(.arith .add S K vgpr0 vgpr1, R), (.arith .add S (K + 4) vgpr1 vgpr1, R), (.arith .add S (K + 1) vgpr0 (K + 4), R),
    (.arith .add S (K + 3) vgpr1 vgpr0, R), (.arith .add S (K + 2) K (K + 3), R)]
/-- `s + (y + x)` is now `x + (y + (y + x))`. -/
def three3 : Flagged :=
  [(.arith .add S K vgpr0 vgpr1, R), (.arith .add S (K + 4) vgpr1 vgpr1, R), (.arith .add S (K + 1) vgpr0 (K + 4), R),
    (.arith .add S (K + 3) vgpr1 vgpr0, R), (.arith .add S (K + 5) vgpr1 (K + 3), R),
    (.arith .add S (K + 2) vgpr0 (K + 5), R)]
theorem step1 : Step o (32, K + 2) twice three0 three1 :=
  .reassoc (pre := [(.arith .add S K vgpr0 vgpr1, R)]) (mid := []) rfl (by decide) ⟨rfl, rfl⟩ (by kernel_rfl) (.here rfl)
    (by kernel_rfl)
theorem step2 : Step o (32, K + 2) twice three1 three2 :=
  .reassoc (pre := []) (mid := []) rfl (by decide) ⟨rfl, rfl⟩ (by kernel_rfl) (.here rfl) (by kernel_rfl)
theorem step3 : Step o (32, K + 2) twice three2 three3 :=
  .reassoc (pre := []) (mid := [(.arith .add S (K + 4) vgpr1 vgpr1, R), (.arith .add S (K + 1) vgpr0 (K + 4), R),
      (.arith .add S (K + 3) vgpr1 vgpr0, R)]) (post := []) rfl (by decide) ⟨rfl, rfl⟩ (by kernel_rfl)
    (.here (by kernel_rfl)) (by kernel_rfl)

theorem three_allowed : Allowed o twice (joined three3 twice o (K + 2)) :=
  .rewritten (k := K) (by kernel_rfl) (by kernel_rfl) step1 (.step step2 (.step step3 (.refl _)))

theorem reassociate_three : Permitted tag o twice nested := by
  refine .of_copy (k := K) (Q := three0) (q := K + 2) (by decide) (by kernel_rfl) (by kernel_rfl) step1
    (.step step2 (.step step3 (.refl _))) fun env s ns => ?_
  exact ⟨[0, 0, 0, ns.tail.tail.headD 0, ns.tail.tail.tail.headD 0, ns.tail.tail.tail.tail.headD 0], _, _, rfl, rfl,
    siteValue₂_refines (x := s 32 vgpr0) _ (.refl _) (siteValue₂_refines (x := s 32 vgpr1) _ (.refl _)
      (siteValue₂_refines (x := s 32 vgpr1) (y := s 32 vgpr0) _ (.refl _) (.refl _)))⟩

/-- After the three rewrites the program still does not permit the poison. -/
theorem three_steps_not_moved :
    ¬ (oneBlock tag [o] (joined three3 twice o (K + 2))).Refines (oneBlock tag [o] (erase twiceMoved)) :=
  three_allowed.not_refines_of_poison _ someEnv [] twice_defined twice_moved

/-! ## Report -/

/-- tests/test_region_fastmath.py compares this table with the import of `LICENCES`. -/
def cases : List Case :=
  [⟨"fuse", some true, separate C C, fused N, fuse C C N rfl rfl (by decide)⟩,
   ⟨"fuse_keeps_flag", some true, separate C C, fused C, fuse C C C rfl rfl (by decide)⟩,
   ⟨"fuse_without", some false, separate N N, fused N, no_fuse N N (by decide)⟩,
   ⟨"fuse_only_mul", some false, separate C N, fused N, no_fuse C N (by decide)⟩,
   ⟨"fuse_only_add", some false, separate N C, fused N, no_fuse N C (by decide)⟩,
   ⟨"fuse_not_required", some true, separate C C, separate N N, .ignore tag o rfl (by decide)⟩,
   ⟨"contract_added", some false, separate N N, separate C C, contract_added⟩,
   ⟨"contract_is_not_reassoc", some false, left C C, right C C, no_order C C C C (by decide)⟩,
   ⟨"reassociate", some true, left R R, right N N, reassociate⟩,
   ⟨"reassociate_without", some false, left N N, right N N, no_order N N N N (by decide)⟩,
   ⟨"reassoc_not_required", some true, left R R, left N N, .ignore tag o rfl (by decide)⟩,
   ⟨"reassociate_one_flag", none, left N R, right N N, .inl (by decide)⟩,
   ⟨"reciprocal", some true, divide A, reciprocal N N, reciprocal_permitted⟩,
   ⟨"reciprocal_without", some false, divide N, reciprocal N N, reciprocal_without⟩,
   ⟨"arcp_not_required", some true, divide A, divide N, .ignore tag o rfl (by decide)⟩,
   ⟨"arcp_other_value", none, third A, product, .inl (by decide)⟩,
   ⟨"afn_not_used", some true, root F, root N, .ignore tag o rfl (by decide)⟩,
   ⟨"afn_other_value", none, divide F, reciprocal N N, .inl (by decide)⟩,
   ⟨"afn_added", none, root N, root F, .inr (by decide)⟩,
   ⟨"no_union", some false, separate C A, fused N, no_fuse C A (by decide)⟩,
   ⟨"intersection", some true, separate CA CR, fused C, fuse CA CR C rfl rfl (by decide)⟩,
   ⟨"fuse_fast", some true, separateFast, fused N, fuse_checked⟩,
   ⟨"reassociate_ninf", some true, leftChecked, right N N, reassociate_checked⟩,
   ⟨"reassociate_ninf_moved", none, leftChecked, rightMoved, .inl (by decide)⟩,
   ⟨"reassociate_three", some true, twice, nested, reassociate_three⟩,
   ⟨"reassociate_three_moved", none, twice, twiceMoved, .inl (by decide)⟩,
   ⟨"reciprocal_nnan", some true, divideChecked, reciprocal N N, reciprocal_checked⟩,
   ⟨"reciprocal_nnan_moved", none, divideChecked, reciprocalMoved, .inl (by decide)⟩]

#print axioms cases
#print axioms nnan_not_moved
#print axioms ninf_not_moved
#print axioms ninf_not_moved_twice
#print axioms three_steps_not_moved
#print axioms Steps.apart
#print axioms Allowed.poison
#print axioms Allowed.keeps_poison
#print axioms copy_allowed
#print axioms Step.not_idle
#print axioms Permitted.of_copy
#print axioms Permitted.not_forbidden
#print axioms refuted_of_run

open Lean in
/-- The rewrite flags as `FPProgram.licences` of integration/region_float.py gives them. -/
def flags (P : Flagged) : Json :=
  toJson (P.zipIdx.filterMap fun ((_, G), k) =>
    let names := (if G.contract then ["contract"] else []) ++ (if G.reassoc then ["reassoc"] else []) ++
      (if G.arcp then ["arcp"] else []) ++ (if G.afn then ["afn"] else [])
    if names.isEmpty then none else some (toJson [toJson 0, toJson k, toJson names]))

open Lean in
def shown (P : Flagged) : Json :=
  if h : (erase P).all FPInst.direct = true then (oneBlock tag [o] (erase P) h).json else Json.null

open Lean in
#eval IO.println (Json.mkObj (cases.map fun c => (c.name, toJson [toJson c.expected,
  shown c.old, flags c.old, shown c.new, flags c.new]))).compress

end RegionLicenceTest
