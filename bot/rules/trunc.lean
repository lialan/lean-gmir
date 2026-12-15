import GMIR

open GMIR

def rule : Rule := gmir% r#"{
  "inputs": [64],
  "guard": ["true"],
  "nodes": [
    ["G_TRUNC",[16],[["in",0,64]]],
    ["G_TRUNC",[32],[["in",0,64]]],
    ["G_TRUNC",[16],[["n",1,0]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

theorem verified : rule.Valid := by
  unfold rule
  intro e he hg o h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst o
  simp only [Expr.eval]
  cases e.read 64 0 <;>
    simp [resizeVal, Refines]

#print axioms verified
