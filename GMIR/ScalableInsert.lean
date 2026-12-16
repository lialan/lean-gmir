import GMIR.Legalizer
import GMIR.Integer

namespace GMIR.Legalizer

/-- Abstract the XLEN index by its unsigned value. Invalid indices poison
    the source vector. Only in-range indices constrain a lowering. -/
def insertLane {w n : Nat} (v : Fin n → Value w) (x : Value w) (idx : Nat)
    (i : Fin n) : Value w :=
  if idx < n then if i.val = idx then x else v i else .poison

def lowMask (x : Value 8) : Value 1 :=
  compareVal .ne (band x (.val 1)) (.val 0)

theorem insertMask {n : Nat} (v : Fin n → Value 1) (x : Value 1) (idx : Nat)
    (fill : BitVec 8) (i : Fin n) :
    lowMask (insertLane (fun j => resizeVal false (v j)) (anyext x fill) idx i) =
      insertLane v x idx i := by
  unfold insertLane
  split
  · split
    · cases x with
      | poison => rfl
      | val x => exact (by decide : ∀ (a : BitVec 1) (b : BitVec 8),
          lowMask (anyext (.val a) b) = .val a) x fill
    · dsimp only
      cases v i with
      | poison => rfl
      | val a => exact (by decide : ∀ a : BitVec 1,
          lowMask (resizeVal false (.val a)) = .val a) a
  · rfl

/-- RV32, all-ones mask, VL = 2. Model the two active words and the
    undisturbed tail separately, including a wholly undefined temporary. -/
def down2 (tail src : Nat → Value 32) (x : Value 32) (j : Nat) :=
  if j = 0 then src 1 else if j = 1 then x else tail j

def half (hi : Bool) : Value 64 → Value 32
  | .poison => .poison
  | .val x => .val ((if hi then x >>> 32 else x).setWidth 32)

def pack : Value 32 → Value 32 → Value 64
  | .val lo, .val hi => .val (hi ++ lo)
  | _, _ => .poison

def words32 (v : Nat → Value 64) (j : Nat) := half (j % 2 == 1) (v (j / 2))

def twoSlides (tail src : Nat → Value 64) (x : Value 64) (j : Nat) :=
  let lo := down2 (words32 tail) (words32 src) (half false x)
  let hi := down2 lo lo (half true x)
  pack (hi (2*j)) (hi (2*j+1))

private theorem rejoin (x : Value 64) : pack (half false x) (half true x) = x := by
  cases x with
  | poison => rfl
  | val x => simp [pack, half]; bv_decide

theorem slideZero (tail src : Nat → Value 64) (x : Value 64) (j : Nat) :
    twoSlides tail src x j = if j = 0 then x else tail j := by
  by_cases h : j = 0
  · subst j; exact rejoin x
  · simp [twoSlides, down2, words32, h, show 2*j ≠ 1 by omega,
      show 2*j ≠ 0 by omega, show (2*j+1)/2 = j by omega, rejoin]

theorem slideInsert {n : Nat} (v : Nat → Value 64)
    (tmp : Nat → Value 64) (x : Value 64) (idx : Fin (n)) :
    slide (fun i => v i.val) (twoSlides tmp v x) idx.val (idx.val+1) =
      insertLane (fun i => v i.val) x idx.val (n := n) := by
  funext i
  by_cases he : i.val = idx.val
  · simp [slide, insertLane, idx.isLt, he, slideZero]
  · simp [slide, insertLane, idx.isLt, he, show ¬(idx.val ≤ i.val ∧ i.val < idx.val + 1) by omega]


theorem slideRV32 {n : Nat} (hn : n < 2^32) (v tmp : Nat → Value 64)
    (x : Value 64) (idx : BitVec 32) (i : Fin n) :
    Refines (insertLane (fun j => v j.val) x idx.toNat i)
      (slide (fun j => v j.val) (twoSlides tmp v x) idx.toNat (idx+1).toNat i) := by
  by_cases h : idx.toNat < n
  · have hvl : (idx + 1).toNat = idx.toNat + 1 := by
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show idx.toNat + 1 < 2^32 by omega)]
    rw [hvl]
    have eq := slideInsert v tmp x (⟨idx.toNat, h⟩ : Fin n)
    rw [eq]
    exact selfRefines _
  · simp [insertLane, h, Refines]

theorem insertSelf {w n : Nat} (v : Fin n → Value w) (x : Value w) (idx : Nat) (i : Fin n) :
    Refines (insertLane v x idx i) (insertLane v x idx i) :=
  selfRefines _

end GMIR.Legalizer
