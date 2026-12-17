"""Generate kernel-checked proofs of per-bit equalities and poison conditions."""
import json
import re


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


def theorem(dag, *, declare=True):
    widths = dag["inputs"][:]
    guard = dag["guard"]
    defined = guard != ["true"]
    intro = ""
    if defined:
        width = widths.pop()
        intro = f"""
  simp only [rewrite, Guard.holds] at hg
  cases choice : e.read {width} {len(widths)}
  case poison => simp [choice] at hg"""
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(widths))
    # Simplification may truncate a literal before the bitwise proof.
    sizes = {w for _, ws, _ in dag["nodes"] for w in ws if w > 1}
    literals = {int(a[2], 16) for _, _, args in dag["nodes"] for a in args if a[0] == "lit"}
    masks = {(w, n % (1 << w)) for w in sizes for n in literals}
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
        projection = f"flagBits {2*n} i, "
        bounds = f"""
  all_goals try
    rename_i s
    have bound : (s.toNat ||| {n}) &&& {n-1} < {n} := Nat.lt_succ_of_le Nat.and_le_right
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
    decl = f'def rewrite : Rule := gmir% r#"{json.dumps(dag)}"#' if declare else ''
    return f'''
{decl}

set_option linter.unusedSimpArgs false in
theorem verified : rewrite.Valid := by
  intro e he hg o h{intro}
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Pieces.eval, Op.eval{", choice" if defined else ""}]
    {cases} <;>
      simp [orcVal, extractBits, band, bor, bxor, add, sub, strict, resizeVal, choose, shift, compareVal, requireBit, Refines]{bounds}
  all_goals repeat' (splitCond <;> try simp_all [resizeVal, strict, Refines])
  all_goals try simp [Refines]
  all_goals
    try (rename_i hbad; apply hbad; simp [BitVec.ofBool])
    apply BitVec.eq_of_getLsbD_eq
    intro i hi{byte_cases}
    try simp only [{facts}]
    try simp only [{projection}BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_signExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, BitVec.msb_eq_getLsbD_last] at *
    grind only [BitVec.getLsbD_of_ge]
'''


BIT_TACTICS = """open Lean Elab Tactic in
elab "splitCond" : tactic => liftMetaTactic fun g => do
  let some (a, b) ← Meta.splitIfTarget? g | failure
  return [a.mvarId, b.mvarId]
set_option maxHeartbeats 1500000
theorem flagBits (w : Nat) {a b : BitVec w} (i : Nat) :
    BitVec.ofBool (a == b) = 1#1 ↔
    a.getLsbD i = b.getLsbD i ∧ a.getLsbD (w / 2 + i) = b.getLsbD (w / 2 + i) ∧ a = b := by
  simp [BitVec.ofBool]
  grind
"""
