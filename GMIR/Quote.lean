import GMIR.Decode
import Lean
open Lean GMIR
deriving instance ToExpr for GMIR.Overflow
deriving instance ToExpr for GMIR.Count
deriving instance ToExpr for GMIR.Carry
deriving instance ToExpr for GMIR.Op
deriving instance ToExpr for GMIR.Pred
deriving instance ToExpr for GMIR.SaturatingTrunc
deriving instance ToExpr for GMIR.FixOp
deriving instance ToExpr for GMIR.Expr, GMIR.Pieces
deriving instance ToExpr for GMIR.ValueFact
deriving instance ToExpr for GMIR.Guard
deriving instance ToExpr for GMIR.Output
deriving instance ToExpr for GMIR.Rule

private def quoteRule (decodeRule : Json → Result Rule) (input : String) :
    Elab.Term.TermElabM Lean.Expr := do
  let .ok j := Json.parse input | throwError "invalid GMIR JSON"
  let .ok r := decodeRule j | throwError "invalid GMIR DAG"
  return toExpr r

/-- Elaborate only a canonical, well-typed DAG. The proposition uses the
    resulting Rule constructor term, including its guard and output order. -/
elab "gmir% " input:str : term => quoteRule decode input.getString

/-- Program cuts may expand a shared carry chain under multiple selects. Allow up to
    1024 terms per expression within the same 4096-term total. A choice plan can
    have 32 entry lanes plus 32 target choices. The width limit is WideScalarLimit of
    mir-infra/gmir/Binding.h. Worker limits are unchanged. -/
elab "gmirProgram% " input:str : term =>
  quoteRule (decodeBounded 64 256 2048 (instructionBounded 1024)) input.getString

namespace GMIR

/-- Each entry carries the proof that the reported facts admit this value. -/
structure Binding (w : Nat) where
  value : Value w
  facts : Facts w
  sound : facts.Contains value

abbrev Assignment := (w i : Nat) → Binding w

def Assignment.empty : Assignment := fun _ _ => ⟨.poison, ⟨0,0⟩, by simp [Facts.Contains]⟩

def Assignment.bind (a : Assignment) (w i : Nat) (b : Binding w) : Assignment :=
  fun v j => if h : w = v then if i = j then h ▸ b else a v j else a v j

def Assignment.env (a : Assignment) : Env :=
  ⟨fun w i => (a w i).value, fun w i => (a w i).facts⟩

def bitsOf {w : Nat} : Value w → Option Nat
  | .poison => none
  | .val x => some x.toNat

def Rule.observations (r : Rule) (a : Assignment) : List (Option Nat × Option Nat) :=
  r.outputs.map fun o => (bitsOf (o.src.eval a.env), bitsOf (o.dst.eval a.env))

theorem Assignment.refute (a : Assignment) (r : Rule) (i : Nat)
    (hi : i < r.outputs.length) (hg : r.guard.holds a.env = true)
    (bad : let o := r.outputs[i]
           let s := o.src.eval a.env
           (s != .poison && s != o.dst.eval a.env) = true) : ¬r.Valid := by
  intro h
  have hr := h a.env (fun w j => (a w j).sound) hg _ (List.getElem_mem hi)
  dsimp only at bad
  cases hs : r.outputs[i].src.eval a.env <;>
    cases ht : r.outputs[i].dst.eval a.env <;>
    simp_all [Refines]

theorem sameValue (x : Value w) : Refines x x := by cases x <;> simp [Refines]

-- Reassociate modular additions directly on values, including poison.
theorem addAssoc (x y z : Value w) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> simp [add, strict, BitVec.add_assoc]

theorem addComm (x y : Value w) : add x y = add y x := by
  cases x <;> cases y <;> simp [add, strict, BitVec.add_comm]

theorem addLeftComm (x y z : Value w) : add x (add y z) = add y (add x z) := by
  rw [← addAssoc, addComm x y, addAssoc]

theorem dropCheck {a b : Value w} (c : Value 1) (h : Refines a b) :
    Refines (requireBit c a) b := by
  cases c with
  | poison => trivial
  | val x => simp only [requireBit, choose]; split <;> first | exact h | trivial

theorem refineCheck {a b : Value w} (c : Value 1) (h : Refines a b) :
    Refines (requireBit c a) (requireBit c b) := by
  cases c with
  | poison => trivial
  | val x => simp only [requireBit, choose]; split <;> first | exact h | trivial

theorem refineBin (op : Op) {a b x y : Value w} (ha : Refines a x) (hb : Refines b y) :
    Refines (op.eval a b) (op.eval x y) := by
  cases a with
  | poison => cases op <;> trivial
  | val a =>
    cases b with
    | poison => cases op <;> trivial
    | val b =>
      cases x <;> cases y <;> simp_all [Refines] <;> exact sameValue _

/-- The masked result is fixed when every selected bit is known. -/
theorem knownAnd (e : Env) (w i : Nat) (z o mask result : BitVec w)
    (he : (e.facts w i).Contains (e.read w i))
    (hg : (Guard.knownBits w i z o).holds e)
    (covered : mask &&& (z ||| o) = mask) (value : mask &&& o = result) :
    Refines (band (e.read w i) (.val mask)) (.val result) := by
  cases h : e.read w i with
  | poison => exact True.intro
  | val x =>
    rw [h] at he
    obtain ⟨_, hz, ho⟩ := he
    simp only [Guard.holds, Bool.and_eq_true, beq_iff_eq] at hg
    subst result
    change x &&& mask = mask &&& o
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    let atBit := fun b : BitVec w => b.getLsbD j
    have a := congrArg atBit hz
    have b := congrArg atBit ho
    have c := congrArg atBit hg.1
    have d := congrArg atBit hg.2
    have f := congrArg atBit covered
    simp [atBit] at a b c d f ⊢
    grind

theorem knownAndLeft (e : Env) (w i : Nat) (z o mask result : BitVec w)
    (he : (e.facts w i).Contains (e.read w i))
    (hg : (Guard.knownBits w i z o).holds e)
    (covered : mask &&& (z ||| o) = mask) (value : mask &&& o = result) :
    Refines (band (.val mask) (e.read w i)) (.val result) := by
  have h := knownAnd e w i z o mask result he hg covered value
  cases hx : e.read w i <;> simp [hx, band, strict, BitVec.and_comm] at h ⊢ <;> exact h

theorem knownZero (e : Env) (w i : Nat)
    (hg : (Guard.knownBits w i (BitVec.allOnes w) 0).holds e) :
    (e.facts w i).zero = BitVec.allOnes w := by
  simpa [Guard.holds] using hg

abbrev Op.rightUnit {w : Nat} (op : Op) (c : BitVec w) : Bool :=
  match op with
  | .add | .sub | .or | .xor => c == 0
  | .and => c == BitVec.allOnes w
  | .mul => c == 1
  | _ => false

abbrev Op.leftUnit {w : Nat} (op : Op) (c : BitVec w) : Bool :=
  match op with
  | .add | .or | .xor => c == 0
  | .and => c == BitVec.allOnes w
  | .mul => c == 1
  | _ => false

/-- One local proof step for scalar expressions at arbitrary widths. -/
theorem neutralRight (op : Op) (x : Value w) (c : BitVec w)
    (h : op.rightUnit c = true) : Refines (op.eval x (.val c)) x := by
  cases op <;> simp [Op.rightUnit] at h <;> subst c <;> cases x <;>
    simp [Refines, Op.eval, band, bor, bxor, add, sub, strict]

theorem neutralLeft (op : Op) (c : BitVec w) (x : Value w)
    (h : op.leftUnit c = true) : Refines (op.eval (.val c) x) x := by
  cases op <;> simp [Op.leftUnit] at h <;> subst c <;> cases x <;>
    simp [Refines, Op.eval, band, bor, bxor, add, strict]

theorem introduceNeutralRight (op : Op) (x : Value w) (c : BitVec w)
    (h : op.rightUnit c = true) : Refines x (op.eval x (.val c)) := by
  cases op <;> simp [Op.rightUnit] at h <;> subst c <;> cases x <;>
    simp [Refines, Op.eval, band, bor, bxor, add, sub, strict]

theorem introduceNeutralLeft (op : Op) (c : BitVec w) (x : Value w)
    (h : op.leftUnit c = true) : Refines x (op.eval (.val c) x) := by
  cases op <;> simp [Op.leftUnit] at h <;> subst c <;> cases x <;>
    simp [Refines, Op.eval, band, bor, bxor, add, strict]

theorem refineEq {x y : Value w} (h : x = y) : Refines x y :=
  h ▸ sameValue x

theorem mulShift {v : Nat} (x : Value w) (c : BitVec w) (k : BitVec v)
    (hk : k.toNat < w) (hc : c = BitVec.twoPow w k.toNat) :
    Op.mul.eval x (.val c) = shift (· <<< ·) x (.val k) := by
  cases x <;> simp [Op.eval, strict, shift, hk, hc]

theorem lowField (x : Value w) (size : Nat) (c : BitVec w)
    (hc : c = (BitVec.allOnes size).setWidth w) :
    bitField false 0 size x = Op.and.eval x (.val c) := by
  cases x <;> simp [Op.eval, band, strict, bitField, hc]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, Bool.and_comm]

/-- The highest `size` bits of a word are the word after a logical right shift. -/
theorem topField (x : Value w) (offset size : Nat) (k : BitVec w) (sum : offset + size = w)
    (hk : k = BitVec.ofNat w offset) (small : offset < w) :
    bitField false offset size x = shift (· >>> ·) x (.val k) := by
  have fits : offset % 2 ^ w = offset := Nat.mod_eq_of_lt (Nat.lt_trans small Nat.lt_two_pow_self)
  cases x with
  | poison => simp [bitField, shift]
  | val x =>
    simp [bitField, shift, hk, fits, small]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    intro h
    have := BitVec.lt_of_getLsbD h
    omega

theorem lowFieldMasked (x : Value w) (size : Nat) (c : BitVec w)
    (hc : c &&& (BitVec.allOnes size).setWidth w = c) :
    bitField false 0 size (Op.and.eval x (.val c)) = Op.and.eval x (.val c) := by
  rw [lowField _ _ _ rfl]
  cases x <;> simp [Op.eval, band, strict, BitVec.and_assoc, hc]

theorem fullField (x : Value w) : bitField false 0 w x = x := by
  cases x <;> simp [bitField]

end GMIR
