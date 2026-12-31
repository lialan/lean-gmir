import GMIR.BitOps
import GMIR.Region

/-! A sum or a difference that is computed lane by lane, with the carry of each lane in the next lane. -/
namespace GMIR.CarryChain

/-- The carry into bit `i` of a sum. -/
def carry (i : Nat) (x y : BitVec n) : Bool := decide (2 ^ i ≤ x.toNat % 2 ^ i + y.toNat % 2 ^ i)

/-- The borrow from bit `i` of a difference. -/
def borrow (i : Nat) (x y : BitVec n) : Bool := decide (x.toNat % 2 ^ i < y.toNat % 2 ^ i)

theorem parts (X i m : Nat) : X % 2 ^ (i + m) = X % 2 ^ i + 2 ^ i * (X / 2 ^ i % 2 ^ m) := by
  rw [Nat.pow_add, Nat.mod_mul]

theorem div_add (X Y i : Nat) :
    (X + Y) / 2 ^ i = X / 2 ^ i + Y / 2 ^ i + (decide (2 ^ i ≤ X % 2 ^ i + Y % 2 ^ i)).toNat := by
  have p := Nat.two_pow_pos i
  rw [Nat.add_div p]
  by_cases h : 2 ^ i ≤ X % 2 ^ i + Y % 2 ^ i <;> simp [h]

theorem lane (x : BitVec n) (i m : Nat) (h : i + m ≤ n) (X : Nat) (e : x.toNat = X % 2 ^ n) :
    ((x >>> i).setWidth m).toNat = X / 2 ^ i % 2 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]
  rw [Nat.add_assoc, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.mod_mul_right_mod]

theorem carry_next (i m : Nat) (x y : BitVec n) :
    carry (i + m) x y = decide (2 ^ m ≤ x.toNat / 2 ^ i % 2 ^ m + y.toNat / 2 ^ i % 2 ^ m + (carry i x y).toNat) := by
  unfold carry
  rw [parts x.toNat, parts y.toNat, Nat.pow_add]
  have a := Nat.mod_lt x.toNat (Nat.two_pow_pos i)
  have b := Nat.mod_lt y.toNat (Nat.two_pow_pos i)
  generalize x.toNat % 2 ^ i = r at *
  generalize y.toNat % 2 ^ i = s at *
  generalize x.toNat / 2 ^ i % 2 ^ m = p
  generalize y.toNat / 2 ^ i % 2 ^ m = q
  generalize 2 ^ i = P at *
  generalize 2 ^ m = M
  rw [decide_eq_decide]
  have e : r + P * p + (s + P * q) = (r + s) + P * (p + q) := by rw [Nat.mul_add]; omega
  rw [e]
  by_cases h : P ≤ r + s
  · simp only [h, decide_true, Bool.toNat_true]
    constructor
    · intro g
      refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := P) ?_)
      rw [Nat.mul_succ, Nat.mul_add]; omega
    · intro g
      have := Nat.mul_le_mul_left P g
      rw [Nat.mul_add P (p + q)] at this; omega
  · simp only [h, decide_false, Bool.toNat_false, Nat.add_zero]
    constructor
    · intro g
      refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := P) ?_)
      rw [Nat.mul_succ]; omega
    · intro g
      have := Nat.mul_le_mul_left P g
      omega

theorem sum_lane (i m : Nat) (h : i + m ≤ n) (x y : BitVec n) :
    (((x + y) >>> i).setWidth m).toNat =
      (((x >>> i).setWidth m).toNat + ((y >>> i).setWidth m).toNat + (carry i x y).toNat) % 2 ^ m := by
  rw [lane (x + y) i m h (x.toNat + y.toNat) (BitVec.toNat_add x y), div_add,
    lane x i m h x.toNat (Nat.mod_eq_of_lt x.isLt).symm, lane y i m h y.toNat (Nat.mod_eq_of_lt y.isLt).symm, carry]
  simp [Nat.add_mod]

theorem ofInt_nat (m : Nat) (z : Int) (r : Nat) (l : r < 2 ^ m) (k : Int) (e : z = r + (2 ^ m : Nat) * k) :
    (BitVec.ofInt m z).toNat = r := by
  rw [BitVec.toNat_ofInt, e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

theorem add_step (a b : BitVec m) (c : Bool) (r : BitVec m)
    (e : r.toNat = (a.toNat + b.toNat + c.toNat) % 2 ^ m) :
    Carry.uadd.eval (.val a) (.val b) (.val (BitVec.ofBool c)) =
      (.val r, .val (BitVec.ofBool (decide (2 ^ m ≤ a.toNat + b.toNat + c.toNat)))) := by
  have z : (a.toNat : Int) + (b.toNat + (BitVec.ofBool c).toNat) = ((a.toNat + b.toNat + c.toNat : Nat) : Int) := by
    cases c <;> simp [Int.add_assoc]
  have l : BitVec.ofInt m ((a.toNat + b.toNat + c.toNat : Nat) : Int) = r :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, e])
  simp only [Carry.eval, z, l]
  congr 3
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  have p := Nat.two_pow_pos m
  by_cases h : a.toNat + b.toNat + c.toNat < 2 ^ m
  · rw [Nat.mod_eq_of_lt h] at e; omega
  · have := r.isLt; omega

theorem sub_step (d b : BitVec m) (c : Bool) (a : BitVec m)
    (e : a.toNat = (d.toNat + b.toNat + c.toNat) % 2 ^ m) :
    Carry.usub.eval (.val a) (.val b) (.val (BitVec.ofBool c)) =
      (.val d, .val (BitVec.ofBool (decide (2 ^ m ≤ d.toNat + b.toNat + c.toNat)))) := by
  have cl : c.toNat ≤ 1 := by cases c <;> decide
  have cc : (BitVec.ofBool c).toNat = c.toNat := by cases c <;> rfl
  have dl := d.isLt
  have bl := b.isLt
  have k : (a.toNat : Int) - (b.toNat + c.toNat) =
      d.toNat + (2 ^ m : Nat) * (if 2 ^ m ≤ d.toNat + b.toNat + c.toNat then -1 else 0) := by
    split
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at e; omega
  have l : BitVec.ofInt m ((a.toNat : Int) - (b.toNat + c.toNat)) = d :=
    BitVec.eq_of_toNat_eq (ofInt_nat m _ _ dl _ k)
  simp only [Carry.eval, cc, l]
  congr 3
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, k]
  split <;> omega

/-- One lane of a sum. -/
theorem uadde (i m : Nat) (h : i + m ≤ n) (x y : BitVec n) :
    Carry.uadd.eval (w := m) (extractBits i (.val x)) (extractBits i (.val y)) (.val (BitVec.ofBool (carry i x y))) =
      (extractBits i (.val (x + y)), .val (BitVec.ofBool (carry (i + m) x y))) := by
  rw [carry_next, ← lane x i m h x.toNat (Nat.mod_eq_of_lt x.isLt).symm,
    ← lane y i m h y.toNat (Nat.mod_eq_of_lt y.isLt).symm]
  exact add_step _ _ _ _ (sum_lane i m h x y)

theorem borrow_add (i : Nat) (h : i ≤ n) (d y : BitVec n) : borrow i (d + y) y = carry i d y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold borrow carry
  rw [BitVec.toNat_add, Nat.pow_add, Nat.mod_mul_right_mod, Nat.add_mod, decide_eq_decide]
  have a := Nat.mod_lt d.toNat (Nat.two_pow_pos i)
  have b := Nat.mod_lt y.toNat (Nat.two_pow_pos i)
  by_cases g : 2 ^ i ≤ d.toNat % 2 ^ i + y.toNat % 2 ^ i
  · rw [Nat.mod_eq_sub_mod g, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- One lane of a difference. -/
theorem usube (i m : Nat) (h : i + m ≤ n) (x y : BitVec n) :
    Carry.usub.eval (w := m) (extractBits i (.val x)) (extractBits i (.val y)) (.val (BitVec.ofBool (borrow i x y))) =
      (extractBits i (.val (x - y)), .val (BitVec.ofBool (borrow (i + m) x y))) := by
  obtain ⟨d, rfl⟩ : ∃ d, x = d + y := ⟨x - y, (BitVec.sub_add_cancel x y).symm⟩
  rw [borrow_add i (by omega), borrow_add _ h, BitVec.add_sub_cancel, carry_next,
    ← lane d i m h d.toNat (Nat.mod_eq_of_lt d.isLt).symm, ← lane y i m h y.toNat (Nat.mod_eq_of_lt y.isLt).symm]
  exact sub_step _ _ _ _ (sum_lane i m h d y)

/-- The first lane of a sum has no carry. -/
theorem uaddo (m : Nat) (h : m ≤ n) (x y : BitVec n) :
    Overflow.uadd.eval (w := m) (extractBits 0 (.val x)) (extractBits 0 (.val y)) =
      (extractBits 0 (.val (x + y)), .val (BitVec.ofBool (carry m x y))) := by
  have s := uadde 0 m (by omega) x y
  rw [show carry 0 x y = false by simp [carry, Nat.mod_one], show BitVec.ofBool false = 0#1 from rfl, Carry.zero,
    Nat.zero_add] at s
  exact s

/-- The first lane of a difference has no borrow. -/
theorem usubo (m : Nat) (h : m ≤ n) (x y : BitVec n) :
    Overflow.usub.eval (w := m) (extractBits 0 (.val x)) (extractBits 0 (.val y)) =
      (extractBits 0 (.val (x - y)), .val (BitVec.ofBool (borrow m x y))) := by
  have s := usube 0 m (by omega) x y
  rw [show borrow 0 x y = false by simp [borrow, Nat.mod_one], show BitVec.ofBool false = 0#1 from rfl, Carry.zero,
    Nat.zero_add] at s
  exact s

/-- Two adjacent fields of a word are one field. -/
theorem join (i m k : Nat) (x : BitVec n) :
    ((x >>> i).setWidth m).setWidth k ||| ((x >>> (i + m)).setWidth k) <<< m = (x >>> i).setWidth k := by
  ext j hj
  by_cases g : j < m
  · simp [g]
  · simp [g, show i + m + (j - m) = i + j by omega]

/-- The last field of a word. -/
theorem last (i m k : Nat) (x : BitVec n) (h : n ≤ i + m) :
    ((x >>> i).setWidth m).setWidth k = (x >>> i).setWidth k := by
  ext j hj
  by_cases g : j < m
  · simp [g]
  · simp [g, BitVec.getLsbD_of_ge x (i + j) (by omega)]

/-- A chain of lanes and the wide operation that it computes. The first alternative is for a poison operand. -/
syntax "carryChain" : tactic
macro_rules
  | `(tactic| carryChain) => `(tactic| first
    | (simp only [*, add, sub, strict, extractBits, resizeVal, Overflow.eval, Carry.eval, Refines]; done)
    | (try simp only [*]
       simp (disch := decide) only [Nat.reduceMul, CarryChain.uaddo, CarryChain.usubo]
       repeat simp (disch := decide) only [CarryChain.uadde, CarryChain.usube, Nat.reduceAdd]
       simp (disch := decide) only [extractBits, resizeVal, CarryChain.last, Bool.false_eq_true, ↓reduceIte]
       repeat rw [CarryChain.join _ _ _ _]
       simp [add, sub, strict, Refines]
       done))
end GMIR.CarryChain
