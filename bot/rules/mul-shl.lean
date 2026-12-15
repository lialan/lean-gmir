import GMIR

open GMIR

def rule : Rule := gmir% r#"{
  "inputs": [64],
  "guard": ["true"],
  "nodes": [
    ["G_MUL",[64],[["in",0,64],["lit",64,"0000000000000004"]]],
    ["G_SHL",[64],[["in",0,64],["lit",32,"00000002"]]]
  ],
  "outputs": [[["n",0,0],["n",1,0]]]
}"#

theorem verified : rule.Valid := by
  unfold rule
  intro e he hg o h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst o
  simp only [Expr.eval, Op.eval]
  cases e.read 64 0 <;>
    simp [strict, shift, Refines]
  rename_i x
  exact BitVec.mul_twoPow_eq_shiftLeft x 2

#print axioms verified
