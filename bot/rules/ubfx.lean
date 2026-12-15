import GMIR

open GMIR

def rule : Rule := gmir% r#"{
  "inputs": [32],
  "guard": ["true"],
  "nodes": [
    ["G_UBFX",[32],[["in",0,32],["lit",32,"00000000"],["lit",32,"00000008"]]],
    ["G_SUB",[32],[["lit",32,"00000020"],["lit",32,"00000008"]]],
    ["G_LSHR",[32],[["lit",32,"ffffffff"],["n",1,0]]],
    ["G_AND",[32],[["in",0,32],["n",2,0]]]
  ],
  "outputs": [[["n",0,0],["n",3,0]]]
}"#

theorem verified : rule.Valid := by
  unfold rule
  intro e he hg o h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst o
  simp only [Expr.eval, Op.eval, band, sub]
  cases e.read 32 0 <;>
    simp [strict, shift, bitField, Refines]
  rename_i x
  change (x.setWidth 8).setWidth 32 = x &&& (BitVec.allOnes 32 >>> (32-8))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, BitVec.getLsbD_setWidth]
  simp [hi, Bool.and_comm, show 32 - 8 + i < 32 ↔ i < 8 by omega]

#print axioms verified
