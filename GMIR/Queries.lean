import GMIR.Scalar

namespace GMIR
variable {w : Nat}

/-- A cube is the set of defined values with these required zero and one bits. -/
def cube (f : Facts w) (x : BitVec w) :=
  (x &&& f.zero == 0) && (x &&& f.one == f.one)

theorem cubeSound (f : Facts w) (x : BitVec w) :
    cube f x ↔ f.Contains (.val x) := by
  simp [cube,Facts.Contains]
  intro a b
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h := congrArg (·.getLsbD i) a
  have k := congrArg (·.getLsbD i) b
  simp at *
  grind

theorem cubeFeasible (f : Facts w) :
    (∃ x, cube f x) ↔ f.zero &&& f.one = 0 := by
  constructor
  · rintro ⟨x,h⟩
    exact ((cubeSound f x).mp h).1
  · intro h
    exact ⟨f.one, by simp [cube,BitVec.and_comm f.one f.zero,h]⟩

theorem cubeImplies (f g : Facts w) (h : f.zero &&& f.one = 0) :
    (∀ x, cube f x → cube g x) ↔ cube g f.one ∧ cube g (~~~f.zero) := by
  constructor
  · intro k
    constructor
    · exact k _ (by simp [cube,BitVec.and_comm f.one f.zero,h])
    · apply k
      simp [cube]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have a := congrArg (·.getLsbD i) h
      simp [hi] at *
      grind
  · rintro ⟨lo,hi⟩ x hx
    simp only [cube,Bool.and_eq_true,beq_iff_eq] at lo hi hx ⊢
    obtain ⟨a,b⟩ := hx
    obtain ⟨c,_⟩ := hi
    obtain ⟨_,d⟩ := lo
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i l <;>
      have ha := congrArg (·.getLsbD i) a <;>
      have hb := congrArg (·.getLsbD i) b <;>
      have hc := congrArg (·.getLsbD i) c <;>
      have hd := congrArg (·.getLsbD i) d <;>
      simp [l] at * <;> grind

end GMIR
