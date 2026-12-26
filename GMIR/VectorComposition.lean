import GMIR.EntryContract
import GMIR.VectorLanes

namespace GMIR
open RegionCore

/-- Split a returned vector into observations only after choosing the entire
    execution. All lanes, including repeated reads, still see the same coins. -/
def jointReturn : Step Config Obs → Step Config Obs → Prop
  | .done a, .done b => ObsRefines a b
  | _, _ => False

theorem ChoiceProgram.refinesOn_of_jointReturn {p q : ChoiceProgram} {A : Regs → Prop}
    (joint : ∀ z, A z → ∀ ns, ∃ ms,
      jointReturn (p.next ms (Program.init z)) (q.next ns (Program.init z))) :
    p.RefinesOn q A := by
  refine TargetSim.behaviorRefines (Ms := p.machine) (Mt := q.machine) (R := ObsRefines)
    (is := Program.init) (it := Program.init) (A := A)
    { V := fun s t => ∃ z, A z ∧ s = Program.init z ∧ t = Program.init z
      rank := fun _ _ => 0, log := fun _ => rfl, answer := ?_ } fun z hz => ⟨z, hz, rfl, rfl⟩
  rintro _ _ ⟨z, hz, rfl, rfl⟩
  have all : ∀ r, q.StepTo (Program.init z) r →
      ∃ ms, jointReturn (p.next ms (Program.init z)) r := by
    rintro r (⟨e, rfl⟩ | ⟨b, m, e, run, rfl⟩)
    · simpa only [next, e] using joint z hz []
    · obtain ⟨ns, rfl⟩ := runs_iff.mp run
      simpa only [next, e] using joint z hz ns
  refine .inr ⟨fun h => ?_, fun o h => ?_, fun t h => ?_⟩
  · obtain ⟨ms, a⟩ := all .undef h
    cases e : p.next ms (Program.init z) <;> simp [e, jointReturn] at a
  · obtain ⟨ms, a⟩ := all (.done o) h
    have st := p.stepTo_next ms (Program.init z)
    cases e : p.next ms (Program.init z) <;> simp [e, jointReturn] at a
    rw [e] at st
    exact ⟨_, ⟨Program.init z, ⟨0, .refl _⟩, st, rfl⟩, a⟩
  · obtain ⟨ms, a⟩ := all (.next t) h
    cases e : p.next ms (Program.init z) <;> simp [e, jointReturn] at a

theorem seenLane {w i j : Nat} {a b : Value w} (loc : place i = place j)
    (lane : Refines a b) : SeenRefines ⟨w, i, a⟩ ⟨w, j, b⟩ :=
  ⟨loc, rfl, lane⟩

def laneBits {w : Nat} : Value w → Nat
  | .val b => b.toNat
  | .poison => 0

/-- A source pick forwarded to output k can copy the corresponding target
    bits. This is just a witness. The theorem still checks every other use. -/
def returnBits (k : Nat) : Step Config Obs → Nat
  | .done o => match o.values[k]? with
    | some s => laneBits s.value
    | _ => 0
  | _ => 0

/-- A wider intermediate keeps more low bits. Forward the entire target
    result to the source site, including those bits and the target choice. -/
theorem forwardAnyextLane {u v w : Nat} (x : Value u) (y : Value v) (c : BitVec w)
    (narrow : u ≤ v) (low : Refines x (resizeVal false y : Value u)) :
    let z := anyext y c
    Refines (anyext x (BitVec.ofNat w (laneBits z))) z := by
  cases x with
  | poison => trivial
  | val a =>
    cases y with
    | poison => contradiction
    | val b =>
      simp [Refines, resizeVal] at low
      subst a
      simp only [anyext, laneBits, BitVec.ofNat_toNat, BitVec.setWidth_eq, Refines]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases h : i < u
      · simp [h, hi, show i < v by omega]
      · simp [h, hi]

/-- A low slice of a packed word needs only the first piece. The value-level
    rule applies only after proving definedness of the entire pack. -/
theorem packedLow {v w u : Nat} (a : BitVec v) (b : BitVec w) (hu : u ≤ v) (fits : u ≤ w) :
    (a.setWidth w ||| (b <<< v)).setWidth u = a.setWidth u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < v by omega, show i < w by omega]

/-- Skip one piece without splitting the input into concrete lane values. -/
theorem packedDrop {v w u : Nat} (a : BitVec v) (b : BitVec w) (d : Nat)
    (skip : v ≤ d) (fits : d + u ≤ w) :
    ((a.setWidth w ||| (b <<< v)) >>> d).setWidth u = (b >>> (d - v)).setWidth u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or,
    hi, BitVec.getLsbD_of_ge a (d + i) (show v ≤ d + i by omega), show d + i < w by omega,
    show ¬ d + i < v by omega, show d + i - v = d - v + i by omega]

/-- Two reads of one defined word cannot form a constant with unequal halves. -/
theorem repeatedHalves {v w : Nat} (x : BitVec v) (c : BitVec w)
    (fits : v + v ≤ w) (different : c.setWidth v ≠ (c >>> v).setWidth v) :
    compareVal .eq (mergeStep v (.val x) (resizeVal false (.val x))) (.val c) = .val 0 := by
  have ne : x.setWidth w ||| (x.setWidth w <<< v) ≠ c := by
    intro h
    apply different
    rw [← h, packedLow _ _ (by omega) (by omega), packedDrop _ _ _ (by omega) fits]
    simp [BitVec.setWidth_setWidth_of_le _ (show v ≤ w by omega)]
  simp [mergeStep, resizeVal, compareVal, ne, BitVec.ofBool]

theorem packedRotate {v w : Nat} (x y : BitVec v) (fits : w = 2 * v) :
    let p := x.setWidth w ||| (y.setWidth w <<< v)
    (p <<< v) ||| (p >>> v) = y.setWidth w ||| (x.setWidth w <<< v) := by
  dsimp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
  by_cases h : i < v
  · simp [h, hi, show v + i < w by omega]
  · simp [h, hi, show ¬ v + i < w by omega, show i - v < v by omega,
      show i - v < w by omega, BitVec.getLsbD_of_ge y i (by omega)]

/-- Moving a shift before zero extension is legal if the mask excludes
    every bit that the narrower operation would discard. -/
theorem maskedLaneShift {v w : Nat} (x mask : BitVec v) (s : Nat)
    (wide : v ≤ w) (safe : mask.toNat <<< s < 2^v) :
    (x &&& mask).setWidth w <<< s = ((x &&& mask) <<< s).setWidth w := by
  have h : (x &&& mask).toNat <<< s < 2^v := by
    rw [BitVec.toNat_and, Nat.shiftLeft_eq]
    rw [Nat.shiftLeft_eq] at safe
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ Nat.and_le_right) safe
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le wide, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth_of_le wide, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) wide))]

theorem maskedLaneNoCarry {w : Nat} (x mask y : BitVec w) (safe : mask.toNat + y.toNat < 2^w) :
    (x &&& mask).uaddOverflow y = false := by
  have h : (x &&& mask).toNat ≤ mask.toNat := Nat.and_le_right
  simp only [BitVec.uaddOverflow, decide_eq_false_iff_not, ge_iff_le]
  omega

theorem dropLaneFlag {w : Nat} (guard : Value 1) (x : Value w) :
    Refines (requireBit guard x) x := by
  cases guard with
  | poison => trivial
  | val c =>
    simp only [requireBit, choose]
    split
    · exact Refines.refl _
    · trivial

end GMIR
