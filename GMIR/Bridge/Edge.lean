import GMIR.Bridge.GMIRToMachine

namespace GMIR.Bridge
open Machine

/-- Compose two register adds across a cut with the actual live register mapping.
The successor needs only Related, including the current memory and EXEC. -/
theorem addPair (m n : RegisterMapping) (a b : Add)
    (link : n.input = m.exit a.dst) {s : Source} {t : State} (h : Related m.input s t) :
    Exit n b (gAdd n b (gAdd m a s)) (observe (fun x => b.run (a.run x)) t) := by
  have step : Related n.input (gAdd m a s) (a.run t) := by
    rw [link]
    exact (add_related m a h).1
  exact add_related n b step

end GMIR.Bridge
