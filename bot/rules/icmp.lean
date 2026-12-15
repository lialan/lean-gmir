import GMIR

open GMIR

def ruleEq : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:eq",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["n",1,0],["lit",1,"1"]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

def ruleNe : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:ne",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",0,1],["in",1,1]]]
  ],
  "outputs": [[["n",0,0],["n",1,0]]]
}"#

def ruleUlt : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:ult",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",0,1],["lit",1,"1"]]],
    ["G_AND",[1],[["n",1,0],["in",1,1]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

def ruleUgt : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:ugt",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",1,1],["lit",1,"1"]]],
    ["G_AND",[1],[["in",0,1],["n",1,0]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

def ruleUle : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:ule",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",0,1],["lit",1,"1"]]],
    ["G_OR",[1],[["n",1,0],["in",1,1]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

def ruleUge : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:uge",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",1,1],["lit",1,"1"]]],
    ["G_OR",[1],[["in",0,1],["n",1,0]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

def ruleSlt : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:slt",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",1,1],["lit",1,"1"]]],
    ["G_AND",[1],[["in",0,1],["n",1,0]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

def ruleSgt : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:sgt",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",0,1],["lit",1,"1"]]],
    ["G_AND",[1],[["n",1,0],["in",1,1]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

def ruleSle : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:sle",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",1,1],["lit",1,"1"]]],
    ["G_OR",[1],[["in",0,1],["n",1,0]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

def ruleSge : Rule := gmir% r#"{
  "inputs": [1,1],
  "guard": ["true"],
  "nodes": [
    ["G_ICMP:sge",[1],[["in",0,1],["in",1,1]]],
    ["G_XOR",[1],[["in",0,1],["lit",1,"1"]]],
    ["G_OR",[1],[["n",1,0],["in",1,1]]]
  ],
  "outputs": [[["n",0,0],["n",2,0]]]
}"#

theorem verified : ruleEq.Valid ∧
    ruleNe.Valid ∧
    ruleUlt.Valid ∧
    ruleUgt.Valid ∧
    ruleUle.Valid ∧
    ruleUge.Valid ∧
    ruleSlt.Valid ∧
    ruleSgt.Valid ∧
    ruleSle.Valid ∧
    ruleSge.Valid := by
  unfold ruleEq ruleNe ruleUlt ruleUgt ruleUle ruleUge ruleSlt ruleSgt ruleSle ruleSge
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro e he hg o h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst o
    simp only [Expr.eval, Op.eval, band, bxor, bor]
    cases e.read 1 0 <;> cases e.read 1 1 <;>
      simp [strict, compareVal, Refines]
    rename_i x y
    revert x y
    decide

#print axioms verified
