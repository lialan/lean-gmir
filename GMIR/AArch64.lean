import GMIR.BFloatLower
import GMIR.Legalizer

namespace GMIR.AArch64

/-- NaN choices for ordinary binary arithmetic on extended bf16 inputs.
    The profile allows either sign, default NaN and quieted operand payloads.
    The non-NaN result need not be computed to prove the rounding step. -/
inductive Arithmetic (x y : BitVec 16) : BitVec 32 → Prop where
  | number (z) (h : ¬FloatingFold.nan z) : Arithmetic x y z
  | preferred (s) : Arithmetic x y (BFloat.payload 0x7fc0 s)
  | left (s) : Arithmetic x y (BFloat.payload x s)
  | right (s) : Arithmetic x y (BFloat.payload y s)

theorem roundArithmetic (x y : BitVec 16) (z : BitVec 32) (h : Arithmetic x y z) :
    BFloat.truncate z = BFloat.roundBits z := by
  apply BFloat.arithmeticBits x y
  intro hn
  cases h with
  | number _ h => contradiction
  | preferred s => exact ⟨s, .inl rfl⟩
  | left s => exact ⟨s, .inr (.inl rfl)⟩
  | right s => exact ⟨s, .inr (.inr rfl)⟩

open FloatingFold

private theorem notNan (s : Bool) (a : Nat) (h : a ≤ infinity 32) :
    ¬nan (withSign s a : BitVec 32) := by
  have he : FPBits.magnitude (withSign s a : BitVec 32) = a := by
    simp [infinity, hidden, fraction] at h
    cases s <;> simp [FPBits.magnitude, withSign] <;> omega
  simp only [nan, FPBits.classBit, he, decide_eq_true_eq]
  simp [infinity, hidden, fraction] at h ⊢
  split
  · omega
  repeat' split
  all_goals decide

private theorem packed (rm a b : Nat) (s : Bool) :
    ¬nan (pack 32 rm s a b).1 := by
  have aux (bits flags : Nat) (finite : Bool) :
      ¬nan ((if bits ≥ infinity 32 then
        if finite then (withSign s (infinity 32 - 1), 16)
        else (withSign s (infinity 32), 20)
        else (withSign s bits, flags) : Observation 32).1) := by
    split
    · split <;> apply notNan <;> decide
    · apply notNan
      omega
  let shift := (a / b).log2 - fraction 32
  let d := b <<< shift
  let bits := shift * hidden 32 + roundQuotient rm s a d
  exact aux bits (if a % d == 0 then 0 else if bits < hidden 32 then 24 else 16)
    (rm == 0 || (rm == 2 && s) || (rm == 3 && !s))

private theorem quietBf (x : BitVec 16) :
    quiet (x ++ (0#16)) = BFloat.payload x (BitVec.ofBool x.msb) := by
  have e : BitVec.ofBool x.msb ++ x.setWidth 15 = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
    split
    · simp_all
    · have : i = 15 := by omega
      subst i
      rw [BitVec.getLsbD_ofBool, BitVec.msb_eq_getLsbD_last]; rfl
  unfold BFloat.payload
  rw [e]
  rfl

/-- The concrete binary fold chooses a quieted operand, the default NaN
    or a number. Only the value is observed, with arbitrary rounding mode. -/
theorem roundBinary (op : String) (rm : Nat) (x y : BitVec 16) :
    let z := (binary op rm (x ++ 0#16) (y ++ 0#16)).1
    BFloat.truncate z = BFloat.roundBits z := by
  apply roundArithmetic x y
  simp only [binary, Id.run, pure]
  split
  · simp only [propagate]
    split
    · rw [quietBf]; exact .left _
    · rw [quietBf]; exact .right _
  · rename_i h
    have hx : ¬nan (x ++ 0#16) := by simp only [Bool.or_eq_true, not_or] at h; exact h.1
    have inv : Arithmetic x y (invalid 32).1 := .preferred 0
    have rounded (s : Bool) (a b : Nat) :
        Arithmetic x y (pack 32 rm s a b).1 := .number _ (packed rm a b s)
    have special (s : Bool) (a : Nat) (h : a ≤ infinity 32) :
        Arithmetic x y (withSign s a) := .number _ (notNan s a h)
    repeat' split
    all_goals
      try unfold addExact
      first
      | with_reducible apply rounded
      | with_reducible apply special; decide
      | exact inv
      | exact .number _ hx

/-- Model a 64-bit GPR to scalar SIMD copy by the low lane of a 128-bit
    register. The unrelated upper bits cannot affect the return value. -/
def sqadd (a b : BitVec 128) : BitVec 64 :=
  sat 64 true ((a.setWidth 64).toInt + (b.setWidth 64).toInt)

theorem sqaddCopies (x y hiX hiY : BitVec 64) :
    Op.saddsat.eval (.val x) (.val y) = .val (sqadd (hiX ++ x) (hiY ++ y)) := by
  rw [sqadd, BitVec.setWidth_append_eq_right, BitVec.setWidth_append_eq_right]
  rfl

/-- Only the low lane of each SIMD operand is used. Its upper bits are
    arbitrary for both live-ins and copies from general-purpose registers. -/
theorem neonCopies (w : Nat) (signed sub : Bool) (x y : BitVec w)
    (hiX hiY : BitVec (128 - w)) :
    let op : Op := if sub then (if signed then .ssubsat else .usubsat)
                   else (if signed then .saddsat else .uaddsat)
    let lane := fun v : BitVec (128 - w + w) =>
      if signed then (v.setWidth w).toInt else ((v.setWidth w).toNat : Int)
    let a := lane (hiX ++ x)
    let b := lane (hiY ++ y)
    op.eval (.val x) (.val y) = .val (sat w signed (if sub then a - b else a + b)) := by
  dsimp only
  simp only [BitVec.setWidth_append_eq_right]
  cases signed <;> cases sub <;> rfl

/-- An explicit target policy for a non-native v3i16 load at alignment 8.
    Each event records its relative offset, size and guaranteed alignment. -/
def loadEvents (offset size align : Nat) : List (Nat × Nat × Nat) :=
  if size = 6 ∧ align = 8 then
    [(offset,2,8), (offset+2,2,2), (offset+4,2,4)]
  else [(offset,size,align)]

theorem volatileSplit :
    loadEvents 0 6 8 = loadEvents 0 2 8 ++ loadEvents 2 2 2 ++ loadEvents 4 2 4 ∧
    loadEvents 0 6 8 ≠ loadEvents 0 8 8 ∧
    Legalizer.bytes [(0,2),(2,2),(4,2)] = Legalizer.bytes [(0,6)] := by decide

/-- Each volatile event may return a different halfword. Only the three
    little-endian lanes of the return register are observable. -/
theorem volatileResult (a b c padding : BitVec 16) :
    let d := padding ++ c ++ b ++ a
    loadEvents 0 6 8 = loadEvents 0 2 8 ++ loadEvents 2 2 2 ++ loadEvents 4 2 4 ∧
    d.extractLsb' 0 16 = a ∧ d.extractLsb' 16 16 = b ∧ d.extractLsb' 32 16 = c := by
  refine ⟨volatileSplit.1, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add, ite_true]
    repeat' split
    all_goals first | omega | congr 1 <;> omega

/-- Map each little-endian store byte to its input lane. Memory outside
    the ordinary, non-wrapping store is unchanged. -/
def storeWords (mem : Nat → BitVec 8) (ptr : Nat) (input : Nat → BitVec 32)
    (indices : List Nat) (addr : Nat) : BitVec 8 :=
  if ptr ≤ addr then
    match indices[(addr - ptr) / 4]? with
    | none => mem addr
    | some i => (input i).extractLsb' (((addr - ptr) % 4) * 8) 8
  else mem addr

/-- ST2, ST3 and ST4 emit one element per operand before advancing
    to the next lane. Part numbers refer to the concatenated inputs. -/
def interleave (lanes : Nat) (parts : List Nat) : List Nat :=
  (List.range lanes).flatMap fun i => parts.map fun p => p * lanes + i

/-- One ordinary, non-wrapping store of little-endian vector elements.
    Input lanes are numbered in physical register order. Only an explicit
    undef in the final shuffle may choose an independent output value. -/
def vectorStore (bytes : Nat) (mem : Nat → BitVec 8) (ptr : Nat)
    (values : List (BitVec (bytes * 8))) (addr : Nat) : BitVec 8 :=
  if ptr ≤ addr then
    match values[(addr - ptr) / bytes]? with
    | none => mem addr
    | some v => v.extractLsb' (((addr - ptr) % bytes) * 8) 8
  else mem addr

def shuffleValues {w : Nat} (mask : List (Option Nat))
    (input choice : Nat → BitVec w) : List (BitVec w) :=
  mask.zipIdx.map fun (lane, i) => (lane.map input).getD (choice i)

/-- The source shuffle may choose a different value at each undefined
    output. In the reverse direction all such choices must be covered. -/
def storeRefines (bytes lanes : Nat) (parts : List Nat) (mask : List (Option Nat))
    (reverse : Bool) : Prop :=
  ∀ (mem : Nat → BitVec 8) (ptr : Nat) (input : Nat → BitVec (bytes * 8)),
    let result := fun choice => vectorStore bytes mem ptr (shuffleValues mask input choice)
    let target := vectorStore bytes mem ptr ((interleave lanes parts).map input)
    if reverse then ∀ choice, result choice = target else ∃ choice, result choice = target

theorem storeInterleave (bytes lanes : Nat) (parts : List Nat) (mask : List (Option Nat))
    (h : ∀ input : Nat → BitVec (bytes * 8),
      shuffleValues mask input (fun i => input ((interleave lanes parts)[i]?.getD 0)) =
      (interleave lanes parts).map input) :
    storeRefines bytes lanes parts mask false := by
  intro mem ptr input
  exact Exists.intro _ (congrArg (vectorStore bytes mem ptr) (h input))

theorem interleavedStore (lanes : Nat) (parts mask : List Nat)
    (h : mask = interleave lanes parts)
    (mem : Nat → BitVec 8) (ptr : Nat) (input : Nat → BitVec 32) :
    storeWords mem ptr input mask = storeWords mem ptr input (interleave lanes parts) := by
  rw [h]

theorem swappedStore :
    let x := fun i => BitVec.ofNat 32 i
    storeWords (fun _ => 0) 8 x [2,0,3,1] 8 ≠
      storeWords (fun _ => 0) 8 x (interleave 2 [0,1]) 8 := by decide

end GMIR.AArch64
