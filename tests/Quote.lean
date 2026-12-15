import GMIR
open GMIR

def weak : Rule := gmir% r#"{"guard":["required",8,1,"fe"],"inputs":[8,8],"nodes":[["G_XOR",[8],[["in",0,8],["in",1,8]]]],"outputs":[[["n",0,0],["in",0,8]]]}"#

def exampleInputs : Assignment :=
  Assignment.bind (Assignment.bind Assignment.empty
    8 0 ⟨.val 0, ⟨255, 0⟩, by unfold Facts.Contains; decide⟩)
    8 1 ⟨.val 1, ⟨254, 1⟩, by unfold Facts.Contains; decide⟩

example : ¬weak.Valid :=
  exampleInputs.refute weak 0 (by decide) (by decide) (by decide)

example : ∀ x : Value 37, Refines (add x (.val 0)) x :=
  fun x => neutralRight .add x 0 (by decide)
