import GMIR.Choice
import GMIR.Facts

/-!
Facts and choice sites (27A16).

A fact is about one register. A choice site writes one register, so each other fact stays. The site gives no
equation for its result: two sites with the same operand can give different values, and a fact about the result of one
`G_FREEZE` says nothing about the result of another one.

WAITS FOR 26-C2: the production path has no composition for programs with choices. This lemma is the part that the
composition with facts needs from a site. No verdict uses it now.
-/

namespace GMIR
open RegionCore

/-- A fact holds after a site that does not write its registers, for each choice. -/
theorem Inst.On.site {f : Inst} {i : ChoiceInst} {s t : Regs} {n : Nat} (h : f.On s) (run : i.run s n = some t)
    (c : f.clear [i.def] = true) : f.On t :=
  h.keep c fun _ _ other => ChoiceInst.run_keep run fun e => other (List.mem_singleton.2 e)

end GMIR
