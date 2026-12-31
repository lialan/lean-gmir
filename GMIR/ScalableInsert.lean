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

/-- Each of the two slides reads a value of its own for the undefined tail. -/
def undefSlides (first second src : Nat → Value 64) (x : Value 64) (j : Nat) :=
  let lo := down2 (words32 first) (words32 src) (half false x)
  let hi := down2 (words32 second) lo (half true x)
  pack (hi (2*j)) (hi (2*j+1))

theorem undefSlides_zero (first second src : Nat → Value 64) (x : Value 64) :
    undefSlides first second src x 0 = x := rejoin x

theorem slideInsert {n : Nat} (v : Nat → Value 64)
    (first second : Nat → Value 64) (x : Value 64) (idx : Fin (n)) :
    slide (fun i => v i.val) (undefSlides first second v x) idx.val (idx.val+1) =
      insertLane (fun i => v i.val) x idx.val (n := n) := by
  funext i
  by_cases he : i.val = idx.val
  · simp [slide, insertLane, idx.isLt, he, undefSlides_zero]
  · simp [slide, insertLane, idx.isLt, he, show ¬(idx.val ≤ i.val ∧ i.val < idx.val + 1) by omega]


theorem slideRV32 {n : Nat} (hn : n < 2^32) (v first second : Nat → Value 64)
    (x : Value 64) (idx : BitVec 32) (i : Fin n) :
    Refines (insertLane (fun j => v j.val) x idx.toNat i)
      (slide (fun j => v j.val) (undefSlides first second v x) idx.toNat (idx+1).toNat i) := by
  by_cases h : idx.toNat < n
  · have hvl : (idx + 1).toNat = idx.toNat + 1 := by
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show idx.toNat + 1 < 2^32 by omega)]
    rw [hvl]
    have eq := slideInsert v first second x (⟨idx.toNat, h⟩ : Fin n)
    rw [eq]
    exact selfRefines _
  · simp [insertLane, h, Refines]

theorem insertSelf {w n : Nat} (v : Fin n → Value w) (x : Value w) (idx : Nat) (i : Fin n) :
    Refines (insertLane v x idx i) (insertLane v x idx i) :=
  selfRefines _

/-- A poison index poisons the entire result, including the untouched lanes. -/
def insertResult {w iw n : Nat} (v : Fin n → BitVec w) (x : Value w) (idx : Value iw)
    (i : Fin n) : Value w :=
  match idx with
  | .poison => .poison
  | .val k => insertLane (fun j => .val (v j)) x k.toNat i

/-- The return observes every lane of the insert into a single implicit def.
    Match a whole source vector to each target choice before observing any lane. -/
def insertReturns (factor : Nat) (elt idx : Output) : Prop :=
  ∀ (e : Env), e.Sound → ∀ (scale : Nat), 0 < scale →
    ∀ dst : Fin (scale * factor) → BitVec elt.width,
    ∃ src : Fin (scale * factor) → BitVec elt.width, ∀ i,
      Refines (insertResult src (elt.src.eval e) (idx.src.eval e) i)
        (insertResult dst (elt.dst.eval e) (idx.dst.eval e) i)

theorem insertReturns_of_valid (factor : Nat) (elt idx : Output) (inputs : List Nat)
    (h : (Rule.mk inputs .always [elt, idx]).Valid) : insertReturns factor elt idx := by
  intro e he scale _ dst
  refine ⟨dst, fun i => ?_⟩
  have hx := h e he rfl elt (by simp)
  have hk := h e he rfl idx (by simp)
  cases hs : idx.src.eval e with
  | poison => trivial
  | val k =>
    rw [hs] at hk
    cases ht : idx.dst.eval e with
    | poison => rw [ht] at hk; exact False.elim hk
    | val j =>
      rw [ht] at hk
      change k = j at hk
      subst j
      simp only [insertResult, insertLane]
      split
      · split
        · exact hx
        · exact selfRefines _
      · exact selfRefines _

/-- A mismatch at the inserted lane is independent of every possible source choice. -/
theorem insertReturns_mismatch (factor : Nat) (elt idx : Output) (e : Env) (he : e.Sound)
    (scale : Nat) (hs : 0 < scale) (k : BitVec idx.width) (hk : k.toNat < scale * factor)
    (ha : idx.src.eval e = .val k) (hb : idx.dst.eval e = .val k)
    (bad : ¬ Refines (elt.src.eval e) (elt.dst.eval e)) : ¬ insertReturns factor elt idx := by
  intro h
  obtain ⟨src, hr⟩ := h e he scale hs (fun _ => 0)
  apply bad
  simpa [ha, hb, insertResult, insertLane, hk] using hr ⟨k.toNat, hk⟩

end GMIR.Legalizer
