import GMIR

open GMIR

def rule : Rule := gmir% r#"{
  "inputs": [32],
  "guard": ["true"],
  "nodes": [
    ["G_LSHR",[32],[["in",0,32],["lit",32,"00000008"]]],
    ["G_SHL",[32],[["n",0,0],["lit",32,"00000008"]]],
    ["G_AND",[32],[["in",0,32],["lit",32,"ffffff00"]]]
  ],
  "outputs": [[["n",1,0],["n",2,0]]]
}"#

theorem verified : rule.Valid := by
  unfold rule
  intro e he hg o h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst o
  simp only [Expr.eval, Op.eval, band]
  cases e.read 32 0 <;>
    simp [strict, shift, Refines]
  rename_i x
  change x >>> 8 <<< 8 = x &&& (BitVec.allOnes 32 <<< 8)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  by_cases h : i < 8
  · simp [hi,h]
  · have eq : 8 + (i-8) = i := by omega
    have lt : i-8 < 32 := by omega
    simp [hi, h, eq, lt]

#print axioms verified
