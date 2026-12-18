import UnifiedSmoke

-- Exercise native linkage separately from the kernel proofs.
def main : IO Unit := do
  unless RjIsa.Machine.Routing.permlane64Source 0 == 32 do
    throw (IO.userError "Unexpected Wave64 source")
  IO.println "Unified native imports and Wave64 routing OK"
