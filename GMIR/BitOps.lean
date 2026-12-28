import GMIR.Overflow

namespace GMIR

variable {w v : Nat}

inductive Count where
  | leading | trailing | leadingNZ | trailingNZ | sign | population

def Count.all : List Count := [.leading,.trailing,.leadingNZ,.trailingNZ,.sign,.population]

def Count.name : Count → String
  | .leading => "G_CTLZ"
  | .trailing => "G_CTTZ"
  | .leadingNZ => "G_CTLZ_ZERO_POISON"
  | .trailingNZ => "G_CTTZ_ZERO_POISON"
  | .sign => "G_CTLS"
  | .population => "G_CTPOP"

def Count.eval (op : Count) : Value w → Value v
  | .poison => .poison
  | .val x =>
    match op with
    | .leading => .val (x.clz.setWidth v)
    | .trailing => .val (x.ctz.setWidth v)
    | .leadingNZ => if x == 0 then .poison else .val (x.clz.setWidth v)
    | .trailingNZ => if x == 0 then .poison else .val (x.ctz.setWidth v)
    | .sign => .val (((if x.msb then ~~~x else x).clz - 1).setWidth v)
    | .population => .val (x.cpop.setWidth v)

/-- A count that has a defined result for each defined operand. -/
def Count.total : Count → Bool
  | .leadingNZ | .trailingNZ => false
  | _ => true

/-- Count at input width before checking whether a literal result fits. -/
def Count.fits (op : Count) (out : Nat) (x : BitVec w) : Bool :=
  match (op.eval (.val x) : Value w) with
  | .val n => decide (n.toNat < 2^out)
  | .poison => false

theorem Count.dropZeroPoison (x : Value w) :
    Refines (Count.leadingNZ.eval x : Value v) (Count.leading.eval x) ∧
    Refines (Count.trailingNZ.eval x : Value v) (Count.trailing.eval x) := by
  cases x with
  | poison => exact ⟨trivial,trivial⟩
  | val b => by_cases h : b = 0#w <;> simp [Count.eval,h,Refines]

/-- Reverse the low n bytes, starting with the least significant byte. -/
def swapBytes (x : BitVec w) (n : Nat) : BitVec w :=
  (List.range n).foldl (fun b i => (b <<< 8) ||| ((x >>> (8*i)) &&& 255)) 0

theorem getLsbD_swapBytes {w : Nat} (x : BitVec w) (n i : Nat) (h : 8 * n ≤ w) :
    (swapBytes x n).getLsbD i =
      (decide (i < 8 * n) && x.getLsbD (8 * (n - 1 - i / 8) + i % 8)) := by
  unfold swapBytes
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have mask : (255 : BitVec w) = (BitVec.allOnes 8).setWidth w := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth]
      rfl
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      mask, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    grind

def reverseVal (bytes : Bool) : Value w → Value w
  | .poison => .poison
  | .val x => if bytes then .val (swapBytes x (w / 8)) else .val x.reverse

def funnel (left : Bool) : Value w → Value w → Value v → Value w
  | .val x, .val y, .val z =>
    let i := z.toNat % w
    if left then .val ((x <<< i) ||| (y >>> (w-i)))
    else .val ((x <<< (w-i)) ||| (y >>> i))
  | _, _, _ => .poison

inductive Carry where
  | uadd | sadd | usub | ssub

def Carry.all : List Carry := [.uadd,.sadd,.usub,.ssub]

def Carry.name : Carry → String
  | .uadd => "G_UADDE" | .sadd => "G_SADDE"
  | .usub => "G_USUBE" | .ssub => "G_SSUBE"

/-- Compute the exact sum or difference once. The carry input is unsigned
    even for signed overflow, and subtraction consumes a borrow. -/
def Carry.eval (op : Carry) : Value w → Value w → Value 1 → Value w × Value 1
  | .val x, .val y, .val c =>
    let read : BitVec w → Int := match op with
      | .sadd | .ssub => BitVec.toInt
      | _ => fun b => b.toNat
    let rhs := read y + c.toNat
    let exact := match op with
      | .uadd | .sadd => read x + rhs
      | .usub | .ssub => read x - rhs
    let low := BitVec.ofInt w exact
    (.val low, .val (BitVec.ofBool (read low != exact)))
  | _, _, _ => (.poison,.poison)

theorem Carry.poison (op : Carry) (x y : Value w) (c : Value 1) :
    op.eval .poison y c = ((.poison : Value w),.poison) ∧
    op.eval x .poison c = (.poison,.poison) ∧
    op.eval x y .poison = (.poison,.poison) := by
  cases x <;> cases y <;> exact ⟨rfl,rfl,rfl⟩

/-- A zero carry or borrow preserves both results, including poison. -/
theorem Carry.zero (op : Carry) (x y : Value w) :
    op.eval x y (.val 0#1) =
      (match op with
       | .uadd => Overflow.uadd | .sadd => Overflow.sadd
       | .usub => Overflow.usub | .ssub => Overflow.ssub).eval x y := by
  cases x with
  | poison => cases op <;> rfl
  | val x =>
    cases y with
    | poison => cases op <;> rfl
    | val y =>
      cases op <;> simp only [Carry.eval, Overflow.eval, uaddo, add, strict,
        BitVec.toNat_zero, Int.natCast_zero, Int.add_zero, Int.sub_eq_add_neg,
        BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.sub_eq_add_neg]
      all_goals
        apply congrArg (fun b => (_, Value.val (BitVec.ofBool b)))
        apply Bool.eq_iff_iff.mpr
        simp only [bne_iff_ne, ← Int.sub_eq_add_neg]
      · by_cases h : x.uaddOverflow y
        · have hl := (x + y).isLt
          simp only [BitVec.uaddOverflow, decide_eq_true_eq] at h ⊢
          omega
        · rw [BitVec.toNat_add_of_not_uaddOverflow h]
          simp [h]
      · by_cases h : x.saddOverflow y
        · have hl := (x + y).le_toInt
          have hu := BitVec.toInt_lt (x := x + y)
          simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
          omega
        · rw [BitVec.toInt_add_of_not_saddOverflow h]
          simp [h]
      · by_cases h : x.usubOverflow y
        · simp only [BitVec.usubOverflow, decide_eq_true_eq] at h ⊢
          omega
        · rw [BitVec.toNat_sub_of_not_usubOverflow h]
          simp only [BitVec.usubOverflow, decide_eq_true_eq] at h ⊢
          omega
      · by_cases h : x.ssubOverflow y
        · have hl := (x - y).le_toInt
          have hu := BitVec.toInt_lt (x := x - y)
          simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
          omega
        · rw [BitVec.toInt_sub_of_not_ssubOverflow h]
          simp [h]

inductive SaturatingTrunc where
  | signed | signedToUnsigned | unsigned

def SaturatingTrunc.all : List SaturatingTrunc := [.signed,.signedToUnsigned,.unsigned]

def SaturatingTrunc.name : SaturatingTrunc → String
  | .signed => "G_TRUNC_SSAT_S"
  | .signedToUnsigned => "G_TRUNC_SSAT_U"
  | .unsigned => "G_TRUNC_USAT_U"

def SaturatingTrunc.eval (op : SaturatingTrunc) : Value w → Value v
  | .poison => .poison
  | .val x => .val (match op with
    | .signed => sat v true x.toInt
    | .signedToUnsigned => sat v false x.toInt
    | .unsigned => sat v false x.toNat)

def extractBits (offset : Nat) : Value w → Value v
  | .poison => .poison
  | .val x => .val ((x >>> offset).setWidth v)

def insertBits (offset : Nat) : Value w → Value v → Value w
  | .val x, .val y =>
    let mask := (BitVec.allOnes v).setWidth w <<< offset
    .val ((x &&& ~~~mask) ||| (y.setWidth w <<< offset))
  | _, _ => .poison

def bitField (signed : Bool) (offset size : Nat) : Value w → Value w
  | .poison => .poison
  | .val x =>
    let field := (x >>> offset).setWidth size
    .val (if signed then field.signExtend w else field.setWidth w)

end GMIR
