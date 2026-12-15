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

/-- Both XOR users and the existing observer of the frozen operand retain
    one choice. It can be any choice made by the target. -/
theorem frozen (input b c : Value w) (k choice : BitVec w) (h : w ≤ 2 * k.toNat) :
    ∃ sourceChoice,
      let a := freeze input sourceChoice
      let t := freeze input choice
      let z := mask b c k
      Refines a t ∧ PairRefines (bxor a z, bxor a z) (t, t) ∧
        PairRefines (bxor z a, bxor z a) (t, t) :=
  ⟨choice, sameValue _, shared _ b c k h⟩

/-- Re-freezing a poison input at the second use can return a different word.
    With both shift inputs zero the mask is defined and cannot hide the split. -/
theorem splitFrozen :
    ¬ ∃ choice : BitVec 32,
      let a := freeze .poison choice
      let r := bxor a (mask (.val 0) (.val 0) 16)
      PairRefines (r, r) (freeze .poison 0, freeze .poison 1) ∧
        Refines a (freeze .poison 0) := by
  simp [freeze, mask, shift, band, bxor, strict, PairRefines, Refines]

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

/-- Two G_UNMERGE_VALUES feed the four return registers in order. -/
def halves (x : Value 64) : Value 32 × Value 32 :=
  (extractBits 0 x, extractBits 32 x)

def returns (swap : Bool) (p : Value 64 × Value 64) :=
  if swap then (halves p.2, halves p.1) else (halves p.1, halves p.2)

theorem splitRefines {x y : Value 64} (h : Refines x y) :
    PairRefines (halves x) (halves y) := by
  cases x <;> cases y <;> simp_all [Refines, PairRefines, halves, extractBits]

/-- The original users may be reversed. The replacement must preserve
    that order, including both halves of the retained mask. -/
theorem jointReturns (x : BitVec 64) (nsw commuted swap : Bool) :
    let a := Value.val x
    let m := if commuted then band (.val 15) a else band a (.val 15)
    let src := returns swap (m, if nsw then subNSW a m else sub a m)
    let dst := returns swap (m, bxor a m)
    PairRefines src.1 dst.1 ∧ PairRefines src.2 dst.2 := by
  have eq : band (.val x) (.val 15) = band (.val 15) (.val x) := by
    simp [band, strict, BitVec.and_comm]
  have h := andSubNSW x
  simp only [eq] at h ⊢
  have step : Refines
      (if nsw then subNSW (.val x) (band (.val 15) (.val x))
       else sub (.val x) (band (.val 15) (.val x)))
      (bxor (.val x) (band (.val 15) (.val x))) := by
    cases nsw
    · exact (andSub x).2
    · exact h.2
  simp only [ite_self]
  cases swap
  · exact ⟨splitRefines h.1, splitRefines step⟩
  · exact ⟨splitRefines step, splitRefines h.1⟩

theorem wrongRegisters :
    let s := returns false (jointSource (.val 17))
    let t := returns true (jointTarget (.val 17))
    ¬ (PairRefines s.1 t.1 ∧ PairRefines s.2 t.2) := by
  simp [returns, halves, extractBits, jointSource, jointTarget, band, sub, bxor,
    strict, PairRefines, Refines]

/-- Both UADDO results are observed, with the carry zero extended to s32. -/
theorem carryReturns (a b : Value 32) :
    let s := add a b
    let c := compareVal .ult s a
    let t := uaddo a b
    PairRefines (s, (resizeVal false c : Value 32)) (t.1, resizeVal false t.2) := by
  suffices h : PairRefines (add a b, compareVal .ult (add a b) a) (uaddo a b) by
    refine ⟨h.1, ?_⟩
    have carry := h.2
    generalize compareVal .ult (add a b) a = x, (uaddo a b).2 = y at carry ⊢
    cases x <;> cases y <;> simp_all [Refines, resizeVal]
  cases a <;> cases b
  · exact sumAndCarry _ _
  all_goals exact ⟨trivial, trivial⟩

open Lean in
run_cmd do
  for name in [``fillKnown, ``xorUses, ``incompatibleReads, ``wide, ``shared, ``frozen, ``splitFrozen, ``narrow,
      ``jointReturns, ``wrongRegisters, ``carryReturns] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end GMIR.Pilot
