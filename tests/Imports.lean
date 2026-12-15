import Lean

open Lean

/-- Load just the requested roots, without the imports of the inspector itself. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun m => {module := m.toName}) {}
  for name in env.header.moduleNames do
    IO.println name
