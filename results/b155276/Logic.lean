import GMIR.Catalog
import GMIR.Quote
open GMIR Lean

def rule0 : Rule := gmir% r#"{"guard":["masks",32,0,1,true],"inputs":[32,32,32],"nodes":[["G_XOR",[32],[["in",0,32],["in",1,32]]],["G_XOR",[32],[["in",0,32],["in",2,32]]],["G_AND",[32],[["n",0,0],["n",1,0]]],["G_AND",[32],[["n",0,0],["in",2,32]]]],"outputs":[[["n",2,0],["n",3,0]]]}"#
theorem verified0 : rule0.Valid := (catalog[30]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified0
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (0, axs.map Name.toString)).compress

def rule1 : Rule := gmir% r#"{"guard":["masks",8,0,1,true],"inputs":[8,8,8],"nodes":[["G_XOR",[8],[["in",0,8],["in",1,8]]],["G_XOR",[8],[["in",0,8],["in",2,8]]],["G_AND",[8],[["n",0,0],["n",1,0]]],["G_AND",[8],[["n",0,0],["in",2,8]]]],"outputs":[[["n",2,0],["n",3,0]]]}"#
theorem verified1 : rule1.Valid := (catalog[10]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified1
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (1, axs.map Name.toString)).compress

def rule2 : Rule := gmir% r#"{"guard":["masks",16,0,1,true],"inputs":[16,16,16],"nodes":[["G_XOR",[16],[["in",0,16],["in",1,16]]],["G_XOR",[16],[["in",0,16],["in",2,16]]],["G_AND",[16],[["n",0,0],["n",1,0]]],["G_AND",[16],[["n",0,0],["in",2,16]]]],"outputs":[[["n",2,0],["n",3,0]]]}"#
theorem verified2 : rule2.Valid := (catalog[20]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified2
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (2, axs.map Name.toString)).compress

def rule3 : Rule := gmir% r#"{"guard":["masks",64,0,1,true],"inputs":[64,64,64],"nodes":[["G_XOR",[64],[["in",0,64],["in",1,64]]],["G_XOR",[64],[["in",0,64],["in",2,64]]],["G_AND",[64],[["n",0,0],["n",1,0]]],["G_AND",[64],[["n",0,0],["in",2,64]]]],"outputs":[[["n",2,0],["n",3,0]]]}"#
theorem verified3 : rule3.Valid := (catalog[40]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified3
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (3, axs.map Name.toString)).compress

def rule4 : Rule := gmir% r#"{"guard":["true"],"inputs":[32,32],"nodes":[["G_XOR",[32],[["in",0,32],["in",1,32]]],["G_OR",[32],[["n",0,0],["in",0,32]]],["G_OR",[32],[["in",0,32],["in",1,32]]]],"outputs":[[["n",1,0],["n",2,0]]]}"#
theorem verified4 : rule4.Valid := (catalog[26]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified4
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (4, axs.map Name.toString)).compress

def rule5 : Rule := gmir% r#"{"guard":["true"],"inputs":[8,8],"nodes":[["G_XOR",[8],[["in",0,8],["in",1,8]]],["G_OR",[8],[["n",0,0],["in",0,8]]],["G_OR",[8],[["in",0,8],["in",1,8]]]],"outputs":[[["n",1,0],["n",2,0]]]}"#
theorem verified5 : rule5.Valid := (catalog[6]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified5
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (5, axs.map Name.toString)).compress

def rule6 : Rule := gmir% r#"{"guard":["true"],"inputs":[16,16],"nodes":[["G_XOR",[16],[["in",0,16],["in",1,16]]],["G_OR",[16],[["n",0,0],["in",0,16]]],["G_OR",[16],[["in",0,16],["in",1,16]]]],"outputs":[[["n",1,0],["n",2,0]]]}"#
theorem verified6 : rule6.Valid := (catalog[16]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified6
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (6, axs.map Name.toString)).compress

def rule7 : Rule := gmir% r#"{"guard":["true"],"inputs":[64,64],"nodes":[["G_XOR",[64],[["in",0,64],["in",1,64]]],["G_OR",[64],[["n",0,0],["in",0,64]]],["G_OR",[64],[["in",0,64],["in",1,64]]]],"outputs":[[["n",1,0],["n",2,0]]]}"#
theorem verified7 : rule7.Valid := (catalog[36]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified7
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (7, axs.map Name.toString)).compress

def rule8 : Rule := gmir% r#"{"guard":["true"],"inputs":[32,32,32],"nodes":[["G_AND",[32],[["in",0,32],["in",1,32]]],["G_AND",[32],[["n",0,0],["in",2,32]]],["G_OR",[32],[["n",1,0],["in",0,32]]]],"outputs":[[["n",2,0],["in",0,32]]]}"#
theorem verified8 : rule8.Valid := (catalog[27]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified8
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (8, axs.map Name.toString)).compress

def rule9 : Rule := gmir% r#"{"guard":["true"],"inputs":[8,8,8],"nodes":[["G_AND",[8],[["in",0,8],["in",1,8]]],["G_AND",[8],[["n",0,0],["in",2,8]]],["G_OR",[8],[["n",1,0],["in",0,8]]]],"outputs":[[["n",2,0],["in",0,8]]]}"#
theorem verified9 : rule9.Valid := (catalog[7]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified9
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (9, axs.map Name.toString)).compress

def rule10 : Rule := gmir% r#"{"guard":["true"],"inputs":[16,16,16],"nodes":[["G_AND",[16],[["in",0,16],["in",1,16]]],["G_AND",[16],[["n",0,0],["in",2,16]]],["G_OR",[16],[["n",1,0],["in",0,16]]]],"outputs":[[["n",2,0],["in",0,16]]]}"#
theorem verified10 : rule10.Valid := (catalog[17]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified10
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (10, axs.map Name.toString)).compress

def rule11 : Rule := gmir% r#"{"guard":["true"],"inputs":[64,64,64],"nodes":[["G_AND",[64],[["in",0,64],["in",1,64]]],["G_AND",[64],[["n",0,0],["in",2,64]]],["G_OR",[64],[["n",1,0],["in",0,64]]]],"outputs":[[["n",2,0],["in",0,64]]]}"#
theorem verified11 : rule11.Valid := (catalog[37]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified11
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (11, axs.map Name.toString)).compress

def rule12 : Rule := gmir% r#"{"guard":["true"],"inputs":[32,32,32],"nodes":[["G_AND",[32],[["in",0,32],["in",1,32]]],["G_AND",[32],[["in",0,32],["in",2,32]]],["G_OR",[32],[["n",0,0],["n",1,0]]],["G_OR",[32],[["in",1,32],["in",2,32]]],["G_AND",[32],[["n",3,0],["in",0,32]]]],"outputs":[[["n",2,0],["n",4,0]]]}"#
theorem verified12 : rule12.Valid := (catalog[28]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified12
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (12, axs.map Name.toString)).compress

def rule13 : Rule := gmir% r#"{"guard":["true"],"inputs":[8,8,8],"nodes":[["G_AND",[8],[["in",0,8],["in",1,8]]],["G_AND",[8],[["in",0,8],["in",2,8]]],["G_OR",[8],[["n",0,0],["n",1,0]]],["G_OR",[8],[["in",1,8],["in",2,8]]],["G_AND",[8],[["n",3,0],["in",0,8]]]],"outputs":[[["n",2,0],["n",4,0]]]}"#
theorem verified13 : rule13.Valid := (catalog[8]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified13
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (13, axs.map Name.toString)).compress

def rule14 : Rule := gmir% r#"{"guard":["true"],"inputs":[16,16,16],"nodes":[["G_AND",[16],[["in",0,16],["in",1,16]]],["G_AND",[16],[["in",0,16],["in",2,16]]],["G_OR",[16],[["n",0,0],["n",1,0]]],["G_OR",[16],[["in",1,16],["in",2,16]]],["G_AND",[16],[["n",3,0],["in",0,16]]]],"outputs":[[["n",2,0],["n",4,0]]]}"#
theorem verified14 : rule14.Valid := (catalog[18]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified14
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (14, axs.map Name.toString)).compress

def rule15 : Rule := gmir% r#"{"guard":["true"],"inputs":[64,64,64],"nodes":[["G_AND",[64],[["in",0,64],["in",1,64]]],["G_AND",[64],[["in",0,64],["in",2,64]]],["G_OR",[64],[["n",0,0],["n",1,0]]],["G_OR",[64],[["in",1,64],["in",2,64]]],["G_AND",[64],[["n",3,0],["in",0,64]]]],"outputs":[[["n",2,0],["n",4,0]]]}"#
theorem verified15 : rule15.Valid := (catalog[38]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified15
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (15, axs.map Name.toString)).compress

def rule16 : Rule := gmir% r#"{"guard":["zero",8,1],"inputs":[8,8],"nodes":[["G_XOR",[8],[["in",0,8],["in",1,8]]]],"outputs":[[["n",0,0],["in",0,8]]]}"#
theorem verified16 : rule16.Valid := (catalog[3]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified16
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (16, axs.map Name.toString)).compress

def rule17 : Rule := gmir% r#"{"guard":["zero",16,1],"inputs":[16,16],"nodes":[["G_XOR",[16],[["in",0,16],["in",1,16]]]],"outputs":[[["n",0,0],["in",0,16]]]}"#
theorem verified17 : rule17.Valid := (catalog[13]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified17
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (17, axs.map Name.toString)).compress

def rule18 : Rule := gmir% r#"{"guard":["zero",32,1],"inputs":[32,32],"nodes":[["G_XOR",[32],[["in",0,32],["in",1,32]]]],"outputs":[[["n",0,0],["in",0,32]]]}"#
theorem verified18 : rule18.Valid := (catalog[23]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified18
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (18, axs.map Name.toString)).compress

def rule19 : Rule := gmir% r#"{"guard":["zero",64,1],"inputs":[64,64],"nodes":[["G_XOR",[64],[["in",0,64],["in",1,64]]]],"outputs":[[["n",0,0],["in",0,64]]]}"#
theorem verified19 : rule19.Valid := (catalog[33]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified19
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (19, axs.map Name.toString)).compress

def rule20 : Rule := gmir% r#"{"guard":["true"],"inputs":[1,1],"nodes":[["G_XOR",[1],[["in",0,1],["in",1,1]]],["G_XOR",[1],[["n",0,0],["in",0,1]]]],"outputs":[[["n",1,0],["in",1,1]]]}"#
theorem verified20 : rule20.Valid := (catalog[2]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified20
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (20, axs.map Name.toString)).compress

def rule21 : Rule := gmir% r#"{"guard":["true"],"inputs":[8,8],"nodes":[["G_XOR",[8],[["in",0,8],["in",1,8]]],["G_XOR",[8],[["n",0,0],["in",0,8]]]],"outputs":[[["n",1,0],["in",1,8]]]}"#
theorem verified21 : rule21.Valid := (catalog[5]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified21
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (21, axs.map Name.toString)).compress

def rule22 : Rule := gmir% r#"{"guard":["true"],"inputs":[16,16],"nodes":[["G_XOR",[16],[["in",0,16],["in",1,16]]],["G_XOR",[16],[["n",0,0],["in",0,16]]]],"outputs":[[["n",1,0],["in",1,16]]]}"#
theorem verified22 : rule22.Valid := (catalog[15]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified22
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (22, axs.map Name.toString)).compress

def rule23 : Rule := gmir% r#"{"guard":["true"],"inputs":[32,32],"nodes":[["G_XOR",[32],[["in",0,32],["in",1,32]]],["G_XOR",[32],[["n",0,0],["in",0,32]]]],"outputs":[[["n",1,0],["in",1,32]]]}"#
theorem verified23 : rule23.Valid := (catalog[25]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified23
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (23, axs.map Name.toString)).compress

def rule24 : Rule := gmir% r#"{"guard":["true"],"inputs":[64,64],"nodes":[["G_XOR",[64],[["in",0,64],["in",1,64]]],["G_XOR",[64],[["n",0,0],["in",0,64]]]],"outputs":[[["n",1,0],["in",1,64]]]}"#
theorem verified24 : rule24.Valid := (catalog[35]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified24
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (24, axs.map Name.toString)).compress

def rule25 : Rule := gmir% r#"{"guard":["true"],"inputs":[32,32,32],"nodes":[["G_AND",[32],[["in",0,32],["in",1,32]]],["G_AND",[32],[["in",0,32],["in",2,32]]],["G_XOR",[32],[["n",0,0],["n",1,0]]],["G_XOR",[32],[["in",1,32],["in",2,32]]],["G_AND",[32],[["n",3,0],["in",0,32]]]],"outputs":[[["n",2,0],["n",4,0]]]}"#
theorem verified25 : rule25.Valid := (catalog[29]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified25
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (25, axs.map Name.toString)).compress

def rule26 : Rule := gmir% r#"{"guard":["true"],"inputs":[8,8,8],"nodes":[["G_AND",[8],[["in",0,8],["in",1,8]]],["G_AND",[8],[["in",0,8],["in",2,8]]],["G_XOR",[8],[["n",0,0],["n",1,0]]],["G_XOR",[8],[["in",1,8],["in",2,8]]],["G_AND",[8],[["n",3,0],["in",0,8]]]],"outputs":[[["n",2,0],["n",4,0]]]}"#
theorem verified26 : rule26.Valid := (catalog[9]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified26
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (26, axs.map Name.toString)).compress

def rule27 : Rule := gmir% r#"{"guard":["true"],"inputs":[16,16,16],"nodes":[["G_AND",[16],[["in",0,16],["in",1,16]]],["G_AND",[16],[["in",0,16],["in",2,16]]],["G_XOR",[16],[["n",0,0],["n",1,0]]],["G_XOR",[16],[["in",1,16],["in",2,16]]],["G_AND",[16],[["n",3,0],["in",0,16]]]],"outputs":[[["n",2,0],["n",4,0]]]}"#
theorem verified27 : rule27.Valid := (catalog[19]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified27
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (27, axs.map Name.toString)).compress

def rule28 : Rule := gmir% r#"{"guard":["true"],"inputs":[64,64,64],"nodes":[["G_AND",[64],[["in",0,64],["in",1,64]]],["G_AND",[64],[["in",0,64],["in",2,64]]],["G_XOR",[64],[["n",0,0],["n",1,0]]],["G_XOR",[64],[["in",1,64],["in",2,64]]],["G_AND",[64],[["n",3,0],["in",0,64]]]],"outputs":[[["n",2,0],["n",4,0]]]}"#
theorem verified28 : rule28.Valid := (catalog[39]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified28
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (toJson (28, axs.map Name.toString)).compress
