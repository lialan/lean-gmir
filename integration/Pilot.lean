import GMIR
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.Pilot

variable {w : Nat}

/-- Filling only unknown bits describes exactly the defined values of a
    consistent KnownBits pair. It makes no assertion of definedness. -/
theorem fillKnown (f : Facts w) (disjoint : f.zero &&& f.one = 0) (x : BitVec w) :
    f.Contains (.val x) ↔ ∃ fill, x = f.one ||| (fill &&& ~~~(f.zero ||| f.one)) := by
  constructor
  · rintro ⟨_, hz, ho⟩
    refine ⟨x, BitVec.eq_of_getLsbD_eq ?_⟩
    intro i hi
    have z := congrArg (·.getLsbD i) hz
    have o := congrArg (·.getLsbD i) ho
    simp [hi] at z o ⊢
    grind
  · rintro ⟨fill, rfl⟩
    refine ⟨disjoint, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have h := congrArg (·.getLsbD i) disjoint <;> simp [hi] at h ⊢ <;> grind

/-- Retaining an operand projects away the dropped reads. The same frame
    constrains both assignments, including aliases and outside observers.
    Equal sites share a read. Distinct sites can vary per use. -/
theorem xorUses {Frame Site Use : Type} (frame : Frame) (site : Use → Site)
    (allowed : Frame → (Site → Value w) → (Site → Value w) → Prop) (f : Facts w)
    (sound : ∀ a b, allowed frame a b → ∀ i, f.Contains (b i))
    (zero : f.zero = BitVec.allOnes w) :
    ∀ target, (∃ b, allowed frame target b) →
      ∃ b, allowed frame target b ∧ ∀ u,
        Refines (bxor (target (site u)) (b (site u))) (target (site u)) ∧
        Refines (bxor (b (site u)) (target (site u))) (target (site u)) := by
  rintro target ⟨b, h⟩
  exact ⟨b, h, fun u => xorZero _ _ f (sound target b h (site u)) zero⟩

/-- A shared defined XOR cannot witness two independent reads of its
    replacement. The known-zero guard alone does not imply this coupling. -/
theorem incompatibleReads :
    (Facts.mk 255#8 0).Contains (.val 0) ∧
    ¬ ∃ a : BitVec 8, let x := bxor (.val a) (.val 0)
                      PairRefines (x, x) (.val 0, .val 1) := by
  simp [Facts.Contains, PairRefines, bxor, strict, Refines]

def mask (b c : Value w) (k : BitVec w) :=
  band (shift (· <<< ·) b (.val k)) (shift (· >>> ·) c (.val k))

/-- The two shifts have disjoint support. No value-tracking assumption is needed. -/
theorem maskFacts (b c : Value w) (k : BitVec w) (h : w ≤ 2 * k.toNat) :
    (Facts.mk (BitVec.allOnes w) 0).Contains (mask b c k) := by
  cases b <;> cases c <;> simp [mask, band, strict, shift, Facts.Contains]
  rename_i x y
  by_cases valid : k.toNat < w
  · have disjoint : (x <<< k.toNat) &&& (y >>> k.toNat) = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases small : i < k.toNat
      · simp [BitVec.getLsbD_shiftLeft, small]
      · simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge y (k.toNat+i) (by omega)]
    simp [valid, disjoint]
  · simp [valid]

theorem wide (a b c : Value w) (k : BitVec w) (h : w ≤ 2 * k.toNat) :
    Refines (bxor a (mask b c k)) a ∧ Refines (bxor (mask b c k) a) a :=
  xorZero a _ _ (maskFacts b c k h) rfl

theorem shared (a b c : Value w) (k : BitVec w) (h : w ≤ 2 * k.toNat) :
    let z := mask b c k
    PairRefines (bxor a z, bxor a z) (a, a) ∧
    PairRefines (bxor z a, bxor z a) (a, a) := by
  let allowed := fun (z : Value w) (_ y : Unit → Value w) => y () = z
  obtain ⟨y, hy, both⟩ := xorUses (mask b c k) (fun _ : Bool => ()) allowed _
    (fun _ y eq _ => by rw [show y () = _ from eq]; exact maskFacts b c k h)
    rfl (fun _ => a) ⟨fun _ => mask b c k, rfl⟩
  rw [← show y () = _ from hy]
  exact ⟨⟨(both false).1, (both true).1⟩, ⟨(both false).2, (both true).2⟩⟩

/-- One fill witnesses the sole observable COPY in either commutation. -/
theorem narrow (a : Value 32) (b c : Value w) (k : BitVec w) (h : w ≤ 2 * k.toNat) :
    ∃ fill : BitVec 32,
      Refines (anyext (bxor (resizeVal false a) (mask b c k)) fill) a ∧
      Refines (anyext (bxor (mask b c k) (resizeVal false a)) fill) a := by
  have both := wide (resizeVal false a) b c k h
  cases a with
  | poison => exact ⟨0, by cases mask b c k <;> constructor <;> trivial⟩
  | val x =>
    obtain ⟨fill,hfill⟩ := extendTruncated w x
    refine ⟨fill, ?_⟩
    have extend (y : Value w) (hy : Refines y (resizeVal false (.val x))) :
        Refines (anyext y fill) (.val x) := by
      cases y with
      | poison => trivial
      | val y =>
        change y = x.setWidth w at hy
        rw [hy, hfill]
        rfl
    exact ⟨extend _ both.1, extend _ both.2⟩

open Lean in
run_cmd do
  for name in [``fillKnown, ``xorUses, ``incompatibleReads, ``wide, ``shared, ``narrow] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end GMIR.Pilot
