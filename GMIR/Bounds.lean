import GMIR.Integer
namespace GMIR
variable {w : Nat} {x : BitVec w} {f : Facts w}

theorem lower (h : f.Contains (.val x)) : f.min ≤ x.toNat := by
  unfold Facts.min
  have eq : x &&& f.one = f.one := h.2.2
  rw [← eq,BitVec.toNat_and]
  exact Nat.and_le_left

theorem upper (h : f.Contains (.val x)) : x.toNat ≤ f.max := by
  have eq : x &&& ~~~f.zero = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hv := congrArg (fun z : BitVec w => z.getLsbD i) h.2.1
    simp [hi] at hv ⊢
    grind
  rw [← eq,BitVec.toNat_and]
  exact Nat.and_le_right

theorem bitZero (h : f.Contains (.val x)) {i : Nat} (hz : f.zero.getLsbD i) :
    x.getLsbD i = false := by
  have hv := congrArg (fun z : BitVec w => z.getLsbD i) h.2.1
  simpa [hz] using hv

theorem bitOne (h : f.Contains (.val x)) {i : Nat} (ho : f.one.getLsbD i) :
    x.getLsbD i = true := by
  have hv := congrArg (fun z : BitVec w => z.getLsbD i) h.2.2
  simpa only [BitVec.getLsbD_and,ho,Bool.and_true] using hv

theorem topBit {i n : Nat} (h : top x n) (hi : i < w) (hn : w ≤ i + n) :
    x.getLsbD i := by
  simp [top,List.all_eq_true] at h
  exact (h.2 i hi).resolve_left (by omega)

theorem lowBit {i n : Nat} (h : bottom x n) (hn : i < n) : x.getLsbD i := by
  simp [bottom,List.all_eq_true] at h
  exact (h.2 i (by omega)).resolve_left (by omega)

theorem maskBridge (z o a : BitVec w) (hc : z &&& o = 0) :
    (a &&& z = 0 ∧ a &&& o = o) ↔ o ||| (a &&& ~~~(z ||| o)) = a := by
  constructor
  · rintro ⟨hz,ho⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 := congrArg (·.getLsbD i) hz
    have h2 := congrArg (·.getLsbD i) ho
    simp [hi] at *
    grind
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have h1 := congrArg (·.getLsbD i) h <;>
      have h2 := congrArg (·.getLsbD i) hc <;>
      simp [hi] at * <;> grind

end GMIR
