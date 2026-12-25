import GMIR.Program

namespace GMIR

/-- A target instruction on already chosen operands. A successful expansion
    cannot trap or change any register outside its result and private SSA
    temporaries. Index the proof by the opcode as well as its value. -/
structure PureExpansion (opcode : String) (w dst : Nat) (temps : List Nat)
    (value : Regs → Value w) (code : List Inst) : Prop where
  correct : ∀ s : Regs, ∃ t : Regs, execInsts code s = some t ∧ t w dst = value s ∧
    ∀ v i, (v ≠ w ∨ (i ≠ dst ∧ i ∉ temps)) → t v i = s v i

end GMIR
