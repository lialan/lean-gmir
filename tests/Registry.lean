import GMIR

open Lean GMIR

def main : IO Unit := do
  for c in checkedRules do
    IO.println (Json.mkObj [("lemma",.str c.lemmaName),("dag",c.rule.json)]).compress
