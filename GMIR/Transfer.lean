import GMIR.Region

namespace GMIR.Transfer

variable {w : Nat}

def intersect (a b : Facts w) : Facts w :=
  ⟨a.zero &&& b.zero, a.one &&& b.one⟩

theorem intersect_left (a b : Facts w) (x : Value w) (h : a.Contains x) :
    (intersect a b).Contains x := by
  cases x <;> simp [Facts.Contains, intersect] at *
  all_goals grind [BitVec.and_assoc, BitVec.and_comm]

theorem intersect_right (a b : Facts w) (x : Value w) (h : b.Contains x) :
    (intersect a b).Contains x := by
  rw [show intersect a b = intersect b a by simp [intersect, BitVec.and_comm]]
  exact intersect_left b a x h

/-- A lower bound on the number of copies of the sign bit including itself. -/
def signBits (n : Nat) : Value w → Prop
  | .poison => True
  | .val x => ∀ i, i < w → w ≤ i + n → x.getLsbD i = x.msb

theorem weaken {i j : Nat} {x : Value w} (h : signBits i x) (le : j ≤ i) :
    signBits j x := by
  cases x with
  | poison => trivial
  | val v => exact fun k hk h' => h k hk (by omega)

def extreme (s high : Bool) : Op :=
  if s then (if high then .smax else .smin) else (if high then .umax else .umin)

theorem extreme_member (s high : Bool) (x y : Value w) :
    (extreme s high).eval x y = x ∨ (extreme s high).eval x y = y := by
  cases s <;> cases high <;> cases x <;> cases y <;>
    simp [extreme, Op.eval, strict] <;> grind

/-- The shared AMDGPU MIN3/MAX3 transfer, for all four signedness and order choices. -/
theorem minMax3 (s high : Bool) (a b c : Facts w) (x y z : Value w) (i j k : Nat)
    (ax : a.Contains x) (by' : b.Contains y) (cz : c.Contains z)
    (ix : signBits i x) (jy : signBits j y) (kz : signBits k z) :
    let op := extreme s high
    let r := op.eval (op.eval x y) z
    (intersect (intersect a b) c).Contains r ∧ signBits (min (min i j) k) r := by
  dsimp only
  rcases extreme_member s high ((extreme s high).eval x y) z with h | h <;> rw [h]
  · rcases extreme_member s high x y with h' | h' <;> rw [h']
    · exact ⟨intersect_left _ _ _ (intersect_left _ _ _ ax), weaken ix (by omega)⟩
    · exact ⟨intersect_left _ _ _ (intersect_right _ _ _ by'), weaken jy (by omega)⟩
  · exact ⟨intersect_right _ _ _ cz, weaken kz (by omega)⟩

/-- GORC with shift mask 7 never moves a bit across byte boundaries. -/
def stage (x mask : BitVec 8) (i : Nat) :=
  x ||| ((x &&& mask) <<< i) ||| ((x >>> i) &&& mask)

def gorc7 (x : BitVec 8) :=
  stage (stage (stage x 0x55 1) 0x33 2) 0x0f 4

def orcByte (x : BitVec 8) : BitVec 8 := if x = 0 then 0 else 0xff

theorem gorc7_eq (x : BitVec 8) : gorc7 x = orcByte x := by
  have h : ∀ i : Fin 256, gorc7 (BitVec.ofNat 8 i.val) = orcByte (BitVec.ofNat 8 i.val) :=
    by decide +kernel
  simpa using h ⟨x.toNat, x.isLt⟩

theorem orcKnown (a : Facts 8) (x : BitVec 8) (h : a.Contains (.val x)) :
    (Facts.mk (~~~gorc7 (~~~a.zero)) (gorc7 a.one)).Contains (.val (orcByte x)) := by
  simp only [Facts.Contains] at h
  rw [gorc7_eq, gorc7_eq]
  simp only [Facts.Contains, orcByte]
  have h₀ : ~~~a.zero = 0 → a.zero = BitVec.allOnes 8 := by
    intro hz
    simpa using congrArg (fun z : BitVec 8 => ~~~z) hz
  by_cases hz : ~~~a.zero = 0
  · have ha := h₀ hz
    simp only [ha, BitVec.allOnes_and, BitVec.and_allOnes] at h
    simp only [hz,h.1,h.2.1]; decide
  · by_cases hx : x = 0
    · have ho : a.one = 0 := by simpa [hx] using h.2.2.symm
      simp only [hx, ho, hz, ↓reduceIte]; decide
    · simp only [hz, hx, ↓reduceIte]
      by_cases ho : a.one = 0
      · rw [ite_eq_left ho]; decide
      · rw [ite_eq_right ho]; decide

/-- Transfer a property of all operands to their signed or unsigned extreme. -/
theorem preserve (s high : Bool) (x y z : Value w) (p : Value w → Prop)
    (hx : p x) (hy : p y) (hz : p z) :
    p ((extreme s high).eval ((extreme s high).eval x y) z) := by
  rcases extreme_member s high ((extreme s high).eval x y) z with h | h <;> rw [h]
  · rcases extreme_member s high x y with h | h <;> rwa [h]
  · exact hz

/-- The high w-k bits replicate the sign of bit k-1. -/
theorem signRoundTrip {k : Nat} (h : k ≤ w) (x : Value k) :
    let a : Value w := resizeVal true x
    Refines (resizeVal true (resizeVal false a : Value k)) a := by
  cases x with
  | poison => trivial
  | val v =>
    have eq : (v.signExtend w).setWidth k = v := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < w by omega, decide_true, Bool.true_and, ↓reduceIte]
    simp [resizeVal, Refines, eq]

theorem orcBit (x : BitVec w) (i : Nat) (hi : i < w) :
    (orcWord x).getLsbD i = (x.extractLsb' (i / 8 * 8) 8 != 0) := by
  unfold orcWord
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp [hi]

/-- A selected bit of ORC.B is known when its entire byte is known zero
    or at least one bit of the byte is known one. -/
def byteCovered (z o m r : BitVec w) (i : Fin w) : Bool :=
  let j := i.val / 8 * 8
  !m.getLsbD i.val && !r.getLsbD i.val ||
    m.getLsbD i.val && (if r.getLsbD i.val then o.extractLsb' j 8 != 0
      else z.extractLsb' j 8 == BitVec.allOnes 8)

/-- The same for a word with known bits. -/
theorem orcWordMask (x z o m r : BitVec w) (hxz : x &&& z = 0) (hxo : x &&& o = o)
    (hc : ∀ j, byteCovered z o m r j = true) : orcWord x &&& m = r := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, orcBit x j hj]
  have a := congrArg (fun v : BitVec w => v.extractLsb' (j / 8 * 8) 8) hxz
  have b := congrArg (fun v : BitVec w => v.extractLsb' (j / 8 * 8) 8) hxo
  simp only [BitVec.extractLsb'_and] at a b
  specialize hc ⟨j,hj⟩
  cases hm : m.getLsbD j <;> cases hr : r.getLsbD j <;>
    simp [byteCovered, hm, hr] at hc ⊢
  · rw [show (255#8) = BitVec.allOnes 8 from rfl] at hc
    rw [hc, BitVec.and_allOnes] at a
    simpa using a
  · intro h
    exact hc (by simpa [h] using b.symm)

/-- One bits of an operand of `G_OR` are known. -/
theorem orcOr (v : Value w) (o m r : BitVec w) (hc : ∀ j, byteCovered 0 o m r j = true) :
    Refines (band (orcVal (bor v (.val o))) (.val m)) (.val r) := by
  cases v with
  | poison => trivial
  | val x =>
    refine orcWordMask (x ||| o) 0 o m r (by simp) ?_ hc
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases x.getLsbD i <;> cases o.getLsbD i <;> rfl

theorem orcMask (e : Env) (w i : Nat) (z o m r : BitVec w)
    (he : (e.facts w i).Contains (e.read w i))
    (hg : (Guard.knownBits w i z o).holds e)
    (hc : ∀ j, byteCovered z o m r j = true) :
    Refines (band (orcVal (e.read w i)) (.val m)) (.val r) := by
  cases h : e.read w i with
  | poison => trivial
  | val x =>
    rw [h] at he
    obtain ⟨_, hz, ho⟩ := he
    simp only [Guard.holds, Bool.and_eq_true, beq_iff_eq] at hg
    have hxz : x &&& z = 0 := by rw [← hg.1, ← BitVec.and_assoc, hz]; simp
    have hxo : x &&& o = o := by rw [← hg.2, ← BitVec.and_assoc, ho]
    exact orcWordMask x z o m r hxz hxo hc

end GMIR.Transfer
