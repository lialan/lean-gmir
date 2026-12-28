import GMIR.BitOps
import GMIR.Flagged
import GMIR.Joint

namespace GMIR

/-- Match the upper bits chosen by the target COPY at the sole outside use. -/
theorem extendTruncated (w : Nat) (x : BitVec 32) :
    ∃ fill, anyext (.val (x.setWidth w)) fill = Value.val x := by
  refine ⟨x, ?_⟩
  simp only [anyext, Value.val.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < w <;> simp [hi, h]

private theorem cancelLiteral (a : BitVec 8) :
    bxor (anyext (.val a) 0x1200#16) (.val 0x1200) = .val (a.setWidth 16) := by
  simp only [anyext, bxor, strict, Value.val.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 8
  · have z : ∀ j : Fin 8, (4608#16).getLsbD j.val = false := by decide
    simp [show (4608#16).getLsbD i = false from z ⟨i,h⟩]
  · simp [BitVec.getLsbD_of_ge a i (by omega)]

/-- A private ANYEXT may set its upper byte to cancel the literal. -/
theorem xorFill (a : BitVec 8) :
    ∃ fill, bxor (anyext (.val a) fill) (.val 0x1200#16) = .val (a.setWidth 16) := by
  exact ⟨_, cancelLiteral a⟩

theorem badFill (a : BitVec 8) :
    ¬ ∃ fill, bxor (anyext (.val a) fill) (.val 0x1201#16) = .val (a.setWidth 16) := by
  rintro ⟨fill, h⟩
  simp only [anyext, bxor, strict, Value.val.injEq] at h
  have := congrArg (fun x : BitVec 16 => x.getLsbD 0) h
  simp at this

private theorem fillByte (a b : BitVec 8) :
    ∃ x, anyext (.val a) (b.setWidth 16 <<< 8) = .val x ∧
      (x >>> 8).setWidth 8 = b := by
  refine ⟨_, rfl, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have z : ∀ j : Fin 8, (65280#16).getLsbD (8 + j.val) = true := by decide
  simp [hi, show 8 + i < 16 by omega, show ¬ 8 + i < 8 by omega, show i < 16 by omega,
    show (65280#16).getLsbD (8 + i) = true from z ⟨i,hi⟩]

/-- The low byte after a 16-bit BSWAP is the original high byte. -/
theorem swapFill (a : BitVec 8) :
    ∃ fill : BitVec 16, ∃ x, anyext (.val a) fill = .val x ∧
      (x >>> 8).setWidth 8 = a := by
  exact ⟨_, fillByte a a⟩

/-- A visible second use observes the very same upper byte. -/
theorem sharedFill (a b c : BitVec 8) :
    (∃ fill : BitVec 16, ∃ x, anyext (.val a) fill = .val x ∧
      (x >>> 8).setWidth 8 = b ∧ (x >>> 8).setWidth 8 = c) ↔ b = c := by
  constructor
  · rintro ⟨_, _, _, rfl, rfl⟩
    rfl
  · rintro rfl
    obtain ⟨x, hx, h⟩ := fillByte a b
    exact ⟨_, x, hx, h, h⟩

private theorem readHighByte (x : BitVec 16) :
    (resizeVal false (reverseVal true (.val x)) : Value 8) =
      .val ((x >>> 8).setWidth 8) := by
  simp only [reverseVal, swapBytes, show List.range (16 / 8) = [0, 1] by decide, ↓reduceIte,
    List.foldl_cons, List.foldl_nil, resizeVal, Value.val.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 16 by omega]
  have low : ∀ j : Fin 8, (255#8).getLsbD j.val = true := by decide
  exact fun _ => by simpa [hi] using low ⟨i, hi⟩

theorem sharedSwap (a b : BitVec 8) :
    (∃ fill : BitVec 16,
      let v := anyext (.val a) fill
      (resizeVal false (reverseVal true v), v) =
        (Value.val a, anyext (.val a) (b.setWidth 16 <<< 8))) ↔ a = b := by
  obtain ⟨x, hx, h⟩ := fillByte a b
  constructor
  · rintro ⟨fill, he⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    rw [h₂, hx, readHighByte, h] at h₁
    exact (Value.val.inj h₁).symm
  · rintro rfl
    refine ⟨a.setWidth 16 <<< 8, ?_⟩
    simp only [hx, readHighByte, h]

theorem sharedXor (a b : BitVec 8) :
    (∃ fill : BitVec 16,
      let v := anyext (.val a) fill
      (bxor v (.val 0x1200), v) =
        (Value.val (a.setWidth 16), anyext (.val a) (b.setWidth 16 <<< 8))) ↔ b = 0x12 := by
  constructor
  · rintro ⟨fill, he⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    obtain ⟨x, hx, h⟩ := fillByte a b
    rw [h₂, hx] at h₁
    obtain ⟨y, hy, high⟩ := fillByte a 0x12
    have same := (cancelLiteral a).trans h₁.symm
    change anyext (.val a) 0x1200#16 = .val y at hy
    rw [hy] at same
    simp only [bxor, strict, Value.val.injEq, BitVec.xor_left_inj] at same
    rw [← h, ← same, high]
  · rintro rfl
    exact ⟨0x1200, Prod.ext (cancelLiteral a) rfl⟩

theorem andSubNSW (x : BitVec 64) :
    let m := band (.val x) (.val 15)
    PairRefines (m, subNSW (.val x) m) (jointTarget (.val x)) := by
  simp only [band, strict, jointTarget, BitVec.and_comm x 15]
  constructor
  · rfl
  · simp only [subNSW]
    split
    · trivial
    · exact (andSub x).2

end GMIR
