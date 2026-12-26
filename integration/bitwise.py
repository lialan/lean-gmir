"""Generate kernel-checked proofs of per-bit equalities and poison conditions."""
import re

from family import atoms


def scalar_candidate(dag, layout):
    if layout and (
            layout.keys() != {"inputs", "outputs"}
            or any(n != 1 for _, n, _ in layout["inputs"])
            or any(n != 1 for n, _ in layout["outputs"])):
        return False
    widths = dag["inputs"]
    if dag["guard"] != ["true"]:
        guards = [g for g, _ in atoms(dag["guard"])]
        if not widths or any(g[0] != "defined" for g in guards):
            return False
        if len(guards) == 1:
            if guards[0] != ["defined", widths[-1], len(widths) - 1]:
                return False
            widths = widths[:-1]
        else:
            # Only the unguarded reads introduce poison branches.
            choices = {g[2] for g in guards}
            free = len(widths) - len(choices)
            return (len(guards) <= 4 and 1 <= free <= 4 and
                    len(dag["outputs"]) * 2**free <= 64)
    return 1 <= len(widths) <= 4


def mask(width, value):
    """Express runs of set bits using constants with getLsbD lemmas."""
    def low(n):
        return f"((BitVec.allOnes {n}).setWidth {width})"

    parts = []
    for run in re.finditer("1+", bin(value)[2:][::-1]):
        start, end = run.span()
        if start == 0:
            parts.append(low(end))
        elif end == width:
            parts.append(f"~~~{low(start)}")
        else:
            parts.append(f"({low(end)} &&& ~~~{low(start)})")
    return " ||| ".join(parts)


def narrow_shift(width, word, extended, left):
    """Reduce both masked counts modulo the return width, including negation."""
    amount = f"(0#{word} - s)" if left else "s"
    high = (1 << extended) - (1 << word)
    power = width.bit_length() - 1
    return f"""
  have count (a : Nat) : a &&& {width-1} < {word} := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have reduce (a : Nat) : a &&& {width-1} = a % {width} := Nat.and_two_pow_sub_one_eq_mod _ {power}
  have upper (a b : Nat) : (a ||| b &&& {high}) % {width} = a % {width} := by
    rw [show {width} = 2^{power} by rfl, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
    simp
  simp [count]
  simp only [reduce, Nat.mod_mod_of_dvd _ (show {width} ∣ 2^{word} by decide),
    Nat.mod_mod_of_dvd _ (show {width} ∣ 2^{extended} by decide), upper]
  try rw [BitVec.or_comm (BitVec.setWidth {width} _ <<< _)]
  congr 2
  rename_i b x s
  have hb := s.isLt
  have hy := ((BitVec.setWidth {extended} {amount}) ||| b &&& {high}#{extended}).isLt
  have hu := upper (BitVec.setWidth {extended} {amount}).toNat b.toNat
  simp at hy hu
  omega
"""


def theorem(dag):
    guard = dag["guard"]
    defined = guard != ["true"]
    intro = ""
    choices = {}
    if defined:
        intro = "\n  simp only [rewrite, Guard.holds] at hg"
        for (_, width, i), _ in atoms(guard):
            if i in choices:
                continue
            name = choices[i] = "choice" if guard[0] == "defined" else f"choice{i}"
            intro += f"""
  cases {name} : e.read {width} {i}
  case poison => simp [{name}] at hg"""
    reads = [(i, w) for i, w in enumerate(dag["inputs"]) if i not in choices]
    widths = [w for _, w in reads]
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in reads)
    # Simplification may truncate a literal before the bitwise proof.
    sizes = {w for _, ws, _ in dag["nodes"] for w in ws if w > 1}
    literals = {int(a[2], 16) for _, _, args in dag["nodes"] for a in args if a[0] == "lit"}
    masks = {(w, n % (1 << w)) for w in sizes for n in literals}
    # A split word can be replaced by a literal with no consuming node.
    masks.update((a[1], int(a[2], 16)) for pair in dag["outputs"] for a in pair if a[0] == "lit")
    facts = ", ".join(f"show {n}#{w} = {mask(w, n)} by rfl" for w, n in sorted(masks) if n)
    # For a power-of-two split, expose the bounds on the masked shift and
    # project the source flag checks onto both halves of the wide input.
    bounds = projection = ""
    for op, parts, _ in dag["nodes"]:
        if op != "G_UNMERGE_VALUES" or len(parts) != 2:
            continue
        n = parts[0]
        if parts[1] != n or n & (n - 1) or not {n, n - 1} <= literals:
            continue
        projection = f"flagBits {2*n} {n} i, "
        bounds = f"""
  all_goals try
    rename_i s
    have bound : (s.toNat ||| {n}) &&& {n-1} < {n} := Nat.lt_succ_of_le Nat.and_le_right
    have direct : s.toNat &&& {n-1} = (s.toNat ||| {n}) % {n} := by
      have eq : (s.toNat ||| 2^{n.bit_length()-1}) % 2^{n.bit_length()-1} = s.toNat % 2^{n.bit_length()-1} := by
        rw [Nat.or_mod_two_pow]
        simp
      exact (Nat.and_two_pow_sub_one_eq_mod s.toNat {n.bit_length()-1}).trans eq.symm
    have lower : {n} ≤ s.toNat ||| {n} := Nat.right_le_or
    have mask_eq : (s.toNat ||| {n}) &&& {n-1} = (s.toNat ||| {n}) % {n} :=
      Nat.and_two_pow_sub_one_eq_mod _ {n.bit_length()-1}"""
        break
    # Split on the byte containing the requested bit. The existing ORC.B
    # theorem reduces each case to a test on that byte of the operand.
    byte_cases = ""
    if any(op == "G_ORC_B" for op, _, _ in dag["nodes"]):
        count = widths[0] // 8
        byte_cases = f"""
    simp only [BitVec.getLsbD_and, Transfer.orcBit _ i hi, BitVec.extractLsb'_or, BitVec.extractLsb'_and]
    have pos : {" ∨ ".join(f"i / 8 = {j}" for j in range(count))} := by omega
    rcases pos with {" | ".join(["pos"] * count)}
  all_goals
    simp [pos, BitVec.or_eq_zero_iff]
  all_goals"""
    start = f'''

set_option linter.unusedSimpArgs false in
theorem verified : rewrite.Valid := by
  intro e he hg o h{intro}
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Pieces.eval, Op.eval{"".join(", " + name for name in choices.values())}]
    {cases} <;>
      simp [bitField, rotate, orcVal, extractBits, insertBits, band, bor, bxor, add, sub, strict, resizeVal, choose, shift, compareVal, requireBit, Refines]{bounds}
'''
    # Narrow rotations truncate both sides after masking an extended count.
    if len(widths) == 2 and widths[0] == widths[1] and len(dag["outputs"]) == 1:
        word, extended = widths[0], dag["inputs"][-1]
        nodes = dag["nodes"]
        truncs = [nodes[r[1]][1][0] for r in dag["outputs"][0]
                  if r[0] == "n" and nodes[r[1]][0] == "G_TRUNC"]
        if len(truncs) == 2 and truncs[0] == truncs[1] < word and truncs[0].bit_count() == 1:
            n = truncs[0]
            if defined:
                for op, ws, args in nodes:
                    if op == "G_ZEXT" and ws == [extended] and extended > word:
                        finish = narrow_shift(n, word, extended, args[0][0] == "n")
                        start += "  all_goals try" + finish.replace("\n  ", "\n    ") + "    done\n"
                        break
            elif {n-1, 2**n-1} <= literals:
                start += f"""
  all_goals try
    rename_i x s
    have bound := s.isLt
    have small (v : Nat) : v &&& {n-1} = v % {n} := Nat.and_two_pow_sub_one_eq_mod _ {n.bit_length()-1}
    have wide (v : Nat) : v &&& {2**n-1} = v % {2**n} := Nat.and_two_pow_sub_one_eq_mod _ {n}
    have count (v : Nat) : v % {n} < {word} := by omega
    have shrink (v : Nat) : v % {n} % {2**n} = v % {n} := by omega
    simp only [small, wide, shrink, count, ite_true]
    simp [strict, resizeVal, Refines]
    try rw [BitVec.or_comm (BitVec.setWidth {n} _ <<< _)]
    congr 2 <;> omega
    done
"""
    if "G_ICMP:ne" in {op for op, _, _ in dag["nodes"]}:
        start += '''
  all_goals try
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 := by omega
    subst i
    simp [BitVec.ofBool, BitVec.getLsbD_setWidth]
    rw [testLowBit]
    simp
    done
'''
    ops = {op for op, _, _ in dag["nodes"]}
    if {"G_ASHR", "G_TRUNC"} <= ops:
        start += "  all_goals try simp (disch := decide) only [truncAshr]\n"
    if "G_UBFX" in ops:
        # Compare the extracted fields underneath a common consumer.
        start += '''
  all_goals try
    congr 1
    all_goals apply BitVec.eq_of_getLsbD_eq
    all_goals intro i hi
    all_goals simp [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
    all_goals grind
    done
'''
    # Reduce a masked XOR before splitting on a variable shift's range.
    if {"G_XOR", "G_TRUNC", "G_AND"} <= ops:
        for n in sorted(sizes):
            if n.bit_count() != 1 or n - 1 not in literals:
                continue
            mods = [f"Nat.mod_mod_of_dvd _ (show {n} ∣ {1<<w} by decide)"
                    for w in sorted(sizes) if n <= 1 << w]
            start += f'''
  all_goals try
    have lo (x y : Nat) : (x ^^^ y) &&& {n-1} = (x % {n} ^^^ y % {n}) := by
      rw [show {n-1} = 2^{n.bit_length()-1} - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.xor_mod_two_pow]
    simp only [lo, {", ".join(mods)}]
    try simp
    try exact refinesSelf _
    done
'''
    # Project asserted bit-vector equalities at the bit read by a right shift.
    shift_flags = ""
    if any(op == "require" for op, _, _ in dag["nodes"]):
        for op, ws, args in dag["nodes"]:
            if op == "G_LSHR" and args[1][0] == "lit":
                amount = int(args[1][2], 16)
                shift_flags = f"\n    try simp only [flagBits {ws[0]} {amount} i] at *"
                break
    rotations = ""
    if {"G_ROTL", "G_ROTR"} <= {op for op, _, _ in dag["nodes"]}:
        w = dag["inputs"][-1]
        if w > 1 and w & (w - 1) == 0:
            rotations = f"""
    try
      rename_i s
      have hs : s.toNat < {1<<w} := s.isLt
      have sum : s.toNat + ({1<<w} - s.toNat) = {1<<w} := by omega
      simp only [Nat.mod_mod_of_dvd _ (show {w} ∣ {1<<w} by decide), decide_eq_true hi, Bool.true_and]
      split <;> split <;> congr 1 <;> omega
      done"""
    return start + f'''  all_goals repeat' (splitCond <;> try simp_all [resizeVal, strict, Refines])
  all_goals try simp [Refines]
  all_goals
    try (rename_i hbad; apply hbad; simp [BitVec.ofBool])
    apply BitVec.eq_of_getLsbD_eq
    intro i hi{byte_cases}{shift_flags}
    try simp only [{facts}]{" at *" if shift_flags else ""}
    try simp only [{projection}BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_signExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, BitVec.msb_eq_getLsbD_last] at *{rotations}
    all_goals grind only [rotateHigh, BitVec.getLsbD_of_ge]
'''


BIT_TACTICS = """open Lean Elab Tactic in
elab "splitCond" : tactic => liftMetaTactic fun g => do
  let some (a, b) ← Meta.splitIfTarget? g | failure
  return [a.mvarId, b.mvarId]
set_option maxHeartbeats 1500000
theorem testLowBit (a : BitVec 8) :
    (if a &&& 1#8 = 0#8 then 0#1 else 1#1)[0] = a[0] := by
  revert a
  decide
theorem rotateHigh (a b : Nat) : (a ||| (b &&& 0xffffffff00000000)) % 32 = a % 32 := by
  rw [show 32 = 2^5 by rfl, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  simp
theorem truncAshr {w n : Nat} (x : BitVec w) (s : Nat) (h : s + n ≤ w) :
    BitVec.setWidth n (x.sshiftRight s) = BitVec.setWidth n (x >>> s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_sshiftRight, hi, show s + i < w by omega]
  omega
theorem refinesSelf {w : Nat} (v : Value w) : Refines v v := by
  cases v <;> simp [Refines]
theorem flagBits (w shift : Nat) {a b : BitVec w} (i : Nat) :
    BitVec.ofBool (a == b) = 1#1 ↔
    a.getLsbD i = b.getLsbD i ∧ a.getLsbD (shift + i) = b.getLsbD (shift + i) ∧ a = b := by
  simp [BitVec.ofBool]
  grind
"""
