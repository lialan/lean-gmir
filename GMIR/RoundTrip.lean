import GMIR.Bounds

namespace GMIR.Binary32

theorem normalize {n e m : Nat} (h : n * unit = m * 2^e)
    (lo : unit ≤ m) (hi : m < 2 * unit) : n ≠ 0 ∧ n.log2 = e := by
  have a := Nat.mul_le_mul_right (2^e) lo
  have b := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos e)
  rw [← h, Nat.mul_comm unit] at a
  rw [← h, Nat.mul_comm 2, Nat.mul_assoc, ← Nat.pow_succ', Nat.mul_comm unit] at b
  have hn := Nat.le_of_mul_le_mul_right a (by decide)
  have nz : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos e) hn)
  exact ⟨nz,(Nat.log2_eq_iff nz).mpr ⟨hn,(Nat.mul_lt_mul_right (by decide : 0 < unit)).mp b⟩⟩

theorem encode {i : Int} {e m : Nat} (h : i.natAbs * unit = m * 2^e)
    (lo : unit ≤ m) (hi : m < 2 * unit) (he : e < 128) :
    fromInteger 32 i = BitVec.ofNat 32
      ((if i < 0 then sign else 0) + ((126 + e) * unit + m)) := by
  obtain ⟨nz,log⟩ := normalize h lo hi
  have ne : i ≠ 0 := by omega
  have release : i.natAbs % 2^(e-23) = 0 ∧ i.natAbs / 2^(e-23) * 2^(23-e) = m := by
    rcases Nat.le_total 23 e with l | l
    · have f : i.natAbs = m * 2^(e-23) := by
        unfold unit at h
        rw [show 2^e = 2^(e-23)*2^23 by rw [← Nat.pow_add,Nat.sub_add_cancel l],
            ← Nat.mul_assoc] at h
        exact Nat.eq_of_mul_eq_mul_right (by decide) h
      simp [f, Nat.sub_eq_zero_of_le l,Nat.two_pow_pos]
    · have f : i.natAbs * 2^(23-e) = m := by
        unfold unit at h
        rw [show 2^23 = 2^(23-e)*2^e by rw [← Nat.pow_add,Nat.sub_add_cancel l],
            ← Nat.mul_assoc] at h
        exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h
      simp [f,Nat.mod_one,Nat.sub_eq_zero_of_le l]
  have pos := Nat.two_pow_pos (e-23)
  have small : (126 + e) * 8388608 + m ≤ 2139095040 := by unfold unit at hi; omega
  simp [fromInteger, ne, log, release.1, Nat.ne_of_gt pos |>.symm,
        release.2, Nat.not_lt.mpr (Nat.zero_le _), sign, unit, Nat.min_eq_right small,
        show 127 + e - 1 = 126 + e by omega]

theorem reencode (x : BitVec 32) (g : integral (.val x)) :
    fromInteger 32 (decodeInt x) = x := by
  simp only [integral,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at g
  rcases g with rfl | ⟨⟨lo,hi⟩,exactly⟩
  · rfl
  let a := magnitude x
  let e := a / unit - 127
  let m := unit + a % unit
  have ml : unit ≤ m := Nat.le_add_right _ _
  have mh : m < 2 * unit := by unfold m unit; omega
  have eh : e < 128 := by unfold e a; unfold unit at *; omega
  have value : (decodeInt x).natAbs = scaled a / unit := by
    simp only [decodeInt, Nat.not_lt.mpr lo, ite_false]
    split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;> rfl
  have eq : (decodeInt x).natAbs * unit = m * 2^e := by
    rw [value, Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr exactly)]
    rfl
  have nz := (normalize eq ml mh).1
  have ne : decodeInt x ≠ 0 := fun he => nz (by rw [he]; rfl)
  rw [encode eq ml mh eh]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have signBit : decodeInt x < 0 ↔ ¬x.toNat < sign := by
    simp only [decodeInt, Nat.not_lt.mpr lo, ite_false] at ne ⊢
    have hn : (0:Int) ≤ ↑(scaled (magnitude x) / unit) := Int.natCast_nonneg _
    by_cases hs : x.toNat < sign <;> simp only [hs,ite_true,ite_false] at ne ⊢ <;> simp only [not_true,not_false_eq_true,iff_false,iff_true] <;> omega
  simp only [signBit]
  unfold e m a magnitude sign unit at *
  have hx := x.isLt
  split <;> omega

theorem floatIntFloat (s : Bool) (x : Value 32) (g : integral x) :
    Refines (convert s (toInteger s x) : Value 32) x := by
  cases x with
  | poison => trivial
  | val x =>
    have he := reencode x g
    cases s
    · simp only [toInteger,Bool.false_eq_true,ite_false]
      split
      · rename_i h
        simp only [convert,Refines,Bool.false_eq_true,ite_false,BitVec.toNat_ofInt]
        rw [Int.emod_eq_of_lt (b := (↑(2^32 : Nat))) h.2.1 h.2.2, Int.toNat_of_nonneg h.2.1,he]
      · trivial
    · simp only [toInteger,ite_true]
      split
      · rename_i h
        simp only [convert,Refines,ite_true,BitVec.toInt_ofInt]
        rw [Int.bmod_eq_of_le (by omega) (by omega),he]
      · trivial

theorem exactScale (n e : Nat) (h : 2^(e-23) ∣ n) :
    ∃ m, n * unit = m * 2^e := by
  unfold unit
  rcases Nat.le_total 23 e with l | l
  · refine ⟨n / 2^(e-23), ?_⟩
    rw [show 2^e = 2^(e-23)*2^23 by rw [← Nat.pow_add,Nat.sub_add_cancel l],
        ← Nat.mul_assoc, Nat.div_mul_cancel h]
  · refine ⟨n * 2^(23-e), ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_add,Nat.sub_add_cancel l]

theorem decodeEncode (i : Int) (bound : i.natAbs < 2^32)
    (div : 2^(i.natAbs.log2-23) ∣ i.natAbs) :
    magnitude (fromInteger 32 i) < 255 * unit ∧ decodeInt (fromInteger 32 i) = i := by
  by_cases hz : i = 0
  · subst i
    decide
  have nz : i.natAbs ≠ 0 := by omega
  let e := i.natAbs.log2
  obtain ⟨m,eq⟩ := exactScale _ e div
  have he : e < 32 := (Nat.log2_lt nz).mpr bound
  have lo : unit ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos e)
    rw [← eq, Nat.mul_comm unit]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le nz)
  have hi : m < 2 * unit := by
    apply (Nat.mul_lt_mul_right (Nat.two_pow_pos e)).mp
    rw [← eq, Nat.mul_comm 2, Nat.mul_assoc, ← Nat.pow_succ', Nat.mul_comm unit]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by decide)
  rw [encode eq lo hi (by omega)]
  let x := BitVec.ofNat 32 ((if i < 0 then sign else 0) + ((126 + e) * unit + m))
  have mag : magnitude x = (126 + e) * unit + m := by
    unfold magnitude x
    rw [BitVec.toNat_ofNat]
    unfold sign unit at *
    split <;> omega
  have signBit : x.toNat < sign ↔ 0 ≤ i := by
    unfold x
    rw [BitVec.toNat_ofNat]
    unfold sign unit at *
    split <;> omega
  change magnitude x < _ ∧ decodeInt x = i
  have norm : 127 * unit ≤ magnitude x ∧ magnitude x < 255 * unit ∧
      magnitude x / unit - 127 = e ∧ unit + magnitude x % unit = m := by
    unfold unit at *
    omega
  obtain ⟨a,b,c,d⟩ := norm
  refine ⟨b,?_⟩
  simp only [decodeInt,Nat.not_lt.mpr a,ite_false,scaled,c,d,← eq,
             Nat.mul_div_cancel _ (by decide : 0 < unit)]
  split <;> omega

theorem within {f : Facts 32} {x : BitVec 32} (h : f.Contains (.val x)) (s : Bool) :
    (if s then x.toInt else (x.toNat : Int)).natAbs ≤ limit s f := by
  have lo := lower h
  have hi := upper h
  have a : f.min % 2^31 ≤ x.toNat % 2^31 := by
    have eq : x &&& f.one = f.one := h.2.2
    unfold Facts.min
    rw [← eq, BitVec.toNat_and, Nat.and_mod_two_pow]
    exact Nat.and_le_left
  have b : x.toNat % 2^31 ≤ f.max % 2^31 := by
    have eq : x &&& ~~~f.zero = x := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hv := congrArg (fun z : BitVec 32 => z.getLsbD j) h.2.1
      simp [hj] at hv ⊢
      grind
    rw [← eq, BitVec.toNat_and, Nat.and_mod_two_pow]
    exact Nat.and_le_right
  have h1 := x.isLt
  have h2 : f.max < 2^32 := (~~~f.zero).isLt
  have h3 : f.min < 2^32 := f.one.isLt
  cases s
  · exact hi
  · simp only [limit,sign,BitVec.toInt_eq_toNat_cond,ite_true,Bool.not_true,
              Bool.false_or]
    by_cases l : f.max < 2^31 <;> by_cases r : 2^31 ≤ f.min <;>
      simp [l,r] <;> split <;> omega

theorem aligned {x : BitVec 32} {f : Facts 32} (h : f.Contains (.val x))
    (s : Bool) (g : fits s f) :
    let i := if s then x.toInt else (x.toNat : Int)
    2^(i.natAbs.log2-23) ∣ i.natAbs := by
  let i := if s then x.toInt else (x.toNat : Int)
  change 2^(i.natAbs.log2-23) ∣ i.natAbs
  simp only [fits,List.any_eq_true,List.mem_range,Bool.and_eq_true,
             decide_eq_true_eq,beq_iff_eq] at g
  obtain ⟨n,hn,le,low⟩ := g
  have bound : i.natAbs ≤ 2^n := Nat.le_trans (within h s) le
  rcases Nat.eq_or_lt_of_le bound with eq | lt
  · rw [eq,Nat.log2_two_pow]
    exact Nat.pow_dvd_pow _ (by omega)
  by_cases z : i.natAbs = 0
  · rw [z]; exact Nat.dvd_zero _
  have lg := (Nat.log2_lt z).mpr lt
  apply Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i.natAbs.log2-23 ≤ n-24 by omega))
  have align : 2^(n-24) ∣ x.toNat := by
    have eq : x &&& f.zero = 0 := h.2.1
    have hz := congrArg (fun b : BitVec 32 => b.toNat % 2^(n-24)) eq
    simp only [BitVec.toNat_and,Nat.and_mod_two_pow,
               low,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod] at hz
    exact Nat.dvd_of_mod_eq_zero hz
  suffices (↑(2^(n-24) : Nat) : Int) ∣ i from Int.natAbs_dvd_natAbs.mpr this
  unfold i
  rw [BitVec.toInt_eq_toNat_cond]
  repeat' split
  all_goals first | exact Int.ofNat_dvd.mpr align
                  | exact Int.dvd_sub (Int.ofNat_dvd.mpr align)
                      (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow _ (by omega)))

theorem intFloatInt (s : Bool) (x : Value 32) (f : Facts 32)
    (h : f.Contains x) (g : fits s f) :
    Refines (toInteger s (convert s x)) x := by
  cases x with
  | poison => trivial
  | val x =>
    have bounds := x.isLt
    have signed := BitVec.toInt_eq_toNat_cond x
    have div := aligned h s g
    let i := if s then x.toInt else (x.toNat : Int)
    have size : i.natAbs < 2^32 := by unfold i; split <;> omega
    obtain ⟨fin,eq⟩ := decodeEncode i size div
    change Refines (toInteger s (.val (fromInteger 32 i))) (.val x)
    simp only [toInteger,eq,fin,true_and]
    cases s <;> simp only [i,ite_true,Bool.false_eq_true,ite_false]
    · rw [ite_eq_left (by omega)]
      simp [Refines]
    · rw [ite_eq_left (by omega)]
      simp [Refines]

open Expr

def roundTrips := [true,false].flatMap fun s =>
  let a : Expr 32 := input 0
  [Checked.mk (single [32] (.fits s) (fromFP s (toFP s a : Expr 32)) a) "intFloatInt" (by
      apply singleProof
      intro e h g
      exact intFloatInt s _ _ (h 32 0) g),
   Checked.mk (single [32] .integral (toFP s (fromFP s a : Expr 32)) a) "floatIntFloat" (by
      apply singleProof
      intro e _ g
      exact floatIntFloat s _ g)]

end GMIR.Binary32
