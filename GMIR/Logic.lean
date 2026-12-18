import GMIR.WordTactic

namespace GMIR

variable {w : Nat}

theorem maskZero (x : BitVec w) (f : Facts w) (h : f.Contains (.val x))
    (hz : f.zero = BitVec.allOnes w) : x = 0 := by
  have hx : x &&& f.zero = 0 := h.2.1
  simpa [hz] using hx

theorem xorZero (a b : Value w) (f : Facts w) (h : f.Contains b)
    (hz : f.zero = BitVec.allOnes w) :
    Refines (bxor a b) a ∧ Refines (bxor b a) a := by
  cases b with
  | poison => cases a <;> simp [bxor, strict, Refines]
  | val x =>
    obtain rfl := maskZero x f h hz
    cases a <;> simp [bxor, strict, Refines]

/-- The single retained read can match the target observation. Every admissible
    observation of the dropped operand is zero or poison, including aliases. -/
theorem xorObservations {ι : Type} (a b : ι → Value w) (f : Facts w)
    (h : ∀ i, f.Contains (b i)) (hz : f.zero = BitVec.allOnes w) :
    ∀ i, ∃ j, Refines (bxor (a j) (b j)) (a i) ∧ Refines (bxor (b j) (a j)) (a i) :=
  fun i => ⟨i, xorZero _ _ f (h i) hz⟩

theorem xorCancel (a b : Value w) : Refines (bxor (bxor a b) a) b := by
  cases a <;> cases b <;> wordRefine

theorem orXor (a b : Value w) : Refines (bor (bxor a b) a) (bor a b) := by
  cases a <;> cases b <;> wordRefine

theorem absorb (a b c : Value w) : Refines (bor (band (band a b) c) a) a := by
  cases a <;> cases b <;> cases c <;> wordRefine

theorem orDist (a b c : Value w) :
    Refines (bor (band a b) (band a c)) (band (bor b c) a) := by
  cases a <;> cases b <;> cases c <;> wordRefine

theorem xorDist (a b c : Value w) :
    Refines (bxor (band a b) (band a c)) (band (bxor b c) a) := by
  cases a <;> cases b <;> cases c <;> wordRefine

theorem maskedAnd (a b c : Value w) (fa fb : Facts w)
    (ha : fa.Contains a) (hb : fb.Contains b)
    (guard : fa.zero ||| fb.one = BitVec.allOnes w) :
    Refines (band (bxor a b) (bxor a c)) (band (bxor a b) c) := by
  cases a <;> cases b <;> cases c <;> wordRefine

theorem weakenedMask :
    (Facts.mk 0xfe#8 1#8).Contains (.val 1) ∧
    ¬ Refines (bxor (.val 0#8) (.val 1)) (.val 0) := by
  simp [Facts.Contains, Refines, bxor, strict]

end GMIR
