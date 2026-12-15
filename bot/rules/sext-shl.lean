import GMIR

open GMIR

def rule : Rule := gmir% r#"{
  "inputs": [32],
  "guard": ["knownbits",32,0,"80000000","00000000"],
  "nodes": [
    ["G_SEXT",[128],[["in",0,32]]],
    ["G_SHL",[128],[["n",0,0],["lit",128,"00000000000000000000000000000000"]]],
    ["G_SHL",[32],[["in",0,32],["lit",32,"00000000"]]],
    ["G_ZEXT",[128],[["n",2,0]]]
  ],
  "outputs": [[["n",1,0],["n",3,0]]]
}"#

theorem verified : rule.Valid := by
  unfold rule
  intro e he hg o h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst o
  simp only [Expr.eval]
  have hx := (he 32 0).2
  simp only [Guard.holds, Bool.and_eq_true, beq_iff_eq] at hg
  have hz := hg.1
  cases hh : e.read 32 0 with
  | poison => trivial
  | val x =>
    rw [hh] at hx
    have hzero : x &&& (e.facts 32 0).zero = 0 := hx.1
    have xmask : x &&& 2147483648#32 = 0 := by
      calc
        _ = x &&& ((e.facts 32 0).zero &&& 2147483648#32) := by rw [hz]
        _ = 0 := by rw [← BitVec.and_assoc, hzero]; rfl
    have bound : x.toNat ≤ 2147483647 := by
      have h : (Facts.mk 2147483648#32 0).Contains (.val x) := by simp [Facts.Contains,xmask]
      exact upper h
    simp [shift, resizeVal, Refines]
    apply BitVec.signExtend_eq_setWidth_of_msb_false
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    omega

#print axioms verified
