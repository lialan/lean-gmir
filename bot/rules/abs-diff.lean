import GMIR

open GMIR

def ruleS : Rule := gmir% r#"{
  "inputs": [32,32],
  "guard": ["true"],
  "nodes": [
    ["G_SMAX",[32],[["in",0,32],["in",1,32]]],
    ["G_SMIN",[32],[["in",0,32],["in",1,32]]],
    ["G_SUB",[32],[["n",0,0],["n",1,0]]],
    ["G_ABDS",[32],[["in",0,32],["in",1,32]]]
  ],
  "outputs": [[["n",2,0],["n",3,0]]]
}"#

def ruleU : Rule := gmir% r#"{
  "inputs": [32,32],
  "guard": ["true"],
  "nodes": [
    ["G_UMAX",[32],[["in",0,32],["in",1,32]]],
    ["G_UMIN",[32],[["in",0,32],["in",1,32]]],
    ["G_SUB",[32],[["n",0,0],["n",1,0]]],
    ["G_ABDU",[32],[["in",0,32],["in",1,32]]]
  ],
  "outputs": [[["n",2,0],["n",3,0]]]
}"#

theorem verified : ruleS.Valid ∧
    ruleU.Valid := by
  unfold ruleS ruleU
  refine ⟨?_, ?_⟩
  · intro e he hg o h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst o
    simp only [Expr.eval, Op.eval, sub]
    cases e.read 32 0 <;> cases e.read 32 1 <;>
      simp [strict, Refines, apply_ite]
    rename_i a b
    by_cases hc : a.slt b <;> simp [hc] <;>
      apply BitVec.eq_of_toNat_eq <;>
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] <;>
      simp only [BitVec.slt_iff_toInt_lt, BitVec.toInt] at * <;> omega
  · intro e he hg o h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst o
    simp only [Expr.eval, Op.eval, sub]
    cases e.read 32 0 <;> cases e.read 32 1 <;>
      simp [strict, Refines, apply_ite]
    rename_i a b
    by_cases hc : a.ult b <;> simp [hc] <;>
      apply BitVec.eq_of_toNat_eq <;>
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] <;>
      simp only [BitVec.ult_iff_toNat_lt] at * <;> omega

#print axioms verified
