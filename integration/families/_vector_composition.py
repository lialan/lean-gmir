"""Joint return proof for straight-line fixed vectors, under the original entry contract."""


def applies(doc):
    return any(s.get("kind") == "jointReturn" for b in doc["blocks"] for s in b["steps"])


def unstable(graphs, revision):
    """A local size limit can prevent statement_failure from seeing a lane instruction."""
    import families
    from worker import HEADER
    if revision != HEADER["llvm"]:
        for graph in graphs.values():
            for ins in graph["instrs"]:
                key = ins["opKey"].partition(" ")[0]
                op, _ = families.split(key)
                if op and not op.stable:
                    return key


def witnesses(old, new):
    """Trace output slots backwards through moves, resizes and both arms of a select.

    Each source site gets just one witness, even if it reaches multiple
    outputs. Otherwise align sites in program order. An unmatched ANYEXT
    can take zero high bits. A dead pick needs no target bits.
    """
    import region_program as rp
    body, term = old
    pending = {}
    for k, key in enumerate(term[2]):
        pending.setdefault(key, k)
    slots = {}
    for i in reversed(range(len(body))):
        inst = body[i]
        slot = pending.pop(rp.target(inst), None)
        if slot is None:
            continue
        if rp.is_site(inst):
            slots[i] = slot
            continue
        expr = inst[2]
        op = rp.opcode(expr)
        if op in ("G_TRUNC", "G_ZEXT", "G_SEXT"):
            args = expr[3]
        elif op == "G_SELECT":
            args = expr[3][1:]
        else:
            args = [expr]
        for arg in args:
            if arg[0] == "in":
                pending.setdefault((arg[2], arg[1]), slot)
    sites = iter((k, x) for k, x in enumerate(new[0]) if rp.is_site(x))
    result = []
    for i, inst in enumerate(body):
        if not rp.is_site(inst):
            continue
        k, other = next(sites, (None, None))
        if i in slots:
            result.append([i, "output", slots[i]])
        elif other and other[0] == inst[0] and rp.target(other)[0] == rp.target(inst)[0]:
            result.append([i, "coin", k])
    return result


def proposal(graphs, contract, real=None):
    import region_partial
    import region_program as rp
    from region_core import schema
    from region_core.canon import digest
    from region_core.contract import REFINES
    if (contract["conclusion"] != REFINES or contract["fragment"]["memory"]
            or any(len(g["blocks"]) != 1 for g in graphs.values())
            or not any(t.startswith("<") for g in graphs.values() for x in g["instrs"] for t in x["origin"]["types"])):
        return None
    if real is None:
        real = rp.programs(graphs)
    if real["old"].FLOATS or region_partial.needs_check(*real.values()):
        return None
    old, new = (real[s].blocks[0] for s in ("old", "new"))
    if any(term[0] != "ret" or any(rp.is_site(i) and i[0] not in ("pick", "freeze", "anyext")
                                   for i in body) for body, term in (old, new)):
        return None
    step = dict(kind="jointReturn", old=len(old[0]), new=len(new[0]), witnesses=witnesses(old, new))
    return schema.stamp("Composition/v1", conclusion=REFINES, graphs={s: digest(g) for s, g in graphs.items()},
                        names=dict(new=real["new"].names), kill=[], gamma=[0], relations=[dict(pairs=[], oldConst=[], newConst=[])],
                        edgeProofs=[[]], blocks=[dict(steps=[step])])


def render(doc, graphs, real, contract):
    """Only graph-derived indices enter the proof. No independent choice per output."""
    import region_program as rp
    from region_core.canon import canonical, require
    expected = proposal(graphs, contract, real) if contract else None
    require(expected is not None and canonical(doc) == canonical(expected), "composition.jointReturn")
    step = expected["blocks"][0]["steps"][0]
    choices = real["old"].CHOICES
    kind = "ChoiceProgram" if choices else "Program"
    out = ["import GMIR", "open GMIR", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
           "set_option linter.unusedSimpArgs false", rp.PLACES, "namespace Composition", *rp.lean_entry(contract)]
    for side, program in real.items():
        if choices:
            code = program.lean()
        else:
            body, term = program.blocks[0]
            code = f"⟨[⟨{rp.lean_list(map(rp.lean_inst, body))}, {rp.lean_term(term)}⟩], by decide +kernel⟩"
        out.append(f"def {side} : {kind} := {code}")
    out.append("theorem restricted : old.RefinesOn new (EntryContract.Holds inputs) := by")
    if not choices:
        out.append("  apply Program.withChoices_refinesOn.mp")
    out.extend(["  apply ChoiceProgram.refinesOn_of_jointReturn", "  intro z hz ns"])
    facts = []
    for i, (w, loc) in enumerate(rp.admissible(contract)):
        out.append(f"  obtain ⟨x{i}, h{i}⟩ := hz {w} {loc} (by decide +kernel)")
        facts.append(f", h{i}")
    coins = []
    for index, source, k in step["witnesses"]:
        coins.extend(["0"] * (index - len(coins)))
        coins.append(f"returnBits {k} (new.next ns (Program.init z))" if source == "output"
                     else "ns" + ".tail" * k + ".headD 0")
    out.append(f"  refine ⟨{rp.lean_list(coins)}, ?_⟩")
    out.append(PROOF.replace("FACTS", "".join(facts)))
    statement = f"{kind}.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)"
    out.append("end Composition")
    out.append(rp.TRAILER.replace("_root_.GMIR.Program.Refines Composition.old Composition.new := Composition.top",
                                  f"_root_.GMIR.{statement.replace('(GMIR.', '(_root_.GMIR.')} := Composition.restricted"))
    return "\n".join(out) + "\n", real, "GMIR." + statement


PROOF = """  simp (config := { maxSteps := 1000000 }) (disch := decide) only [old, new, Program.withChoices, Block.withChoices,
    ChoiceProgram.next, Program.init, List.getElem?_cons_zero, List.getElem?_cons_succ, Jump.after,
    Jump.exec, ↓runWith_det, runWith, ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env,
    Regs.set_same, Regs.set_other,
    Nat.reduceEqDiff, Nat.reduceBEq, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.headD, List.tail,
    List.map_cons, List.map_nil, Pieces.eval_more, Pieces.eval_last, mergeStep, resizeVal, Op.eval,
    freeze, anyext.eq_1, anyext.eq_2, laneBits.eq_1, laneBits.eq_2,
    band, bor, bxor, add, sub, strict, extractBits, shift, compareVal, choose, rotate,
    returnBits, BitVec.ofNat_toNat, jointReturn, ObsRefines, SeenAllFACTS]
  repeat' first | exact True.intro | apply seenLane | apply And.intro
  -- Keep conditional operands intact until the shared output witness matches.
  all_goals try
    with_reducible apply forwardAnyextLane (narrow := by decide)
    split <;> simp [Refines, resizeVal, BitVec.setWidth_setWidth_of_le]
    done
  all_goals simp -failIfUnchanged only [anyext, laneBits, BitVec.ofNat_toNat]
  all_goals simp +ground -failIfUnchanged (disch := decide) only [Refines, ↓reduceIte, ite_self,
    BitVec.ofNat_toNat, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor, BitVec.ushiftRight_zero,
    packedLow, packedDrop, packedRotate, maskedLaneShift, BitVec.setWidth_eq, BitVec.setWidth_add,
    resizeVal, mergeStep, shift, strict, bor, bxor, Bool.false_eq_true,
    BitVec.zero_and, BitVec.or_zero, Overflow.eval, uaddo, maskedLaneNoCarry, compareVal, requireBit, choose]
  all_goals try rfl
  all_goals try exact Refines.refl _
  all_goals try exact dropLaneFlag _ _
  all_goals simp +ground -failIfUnchanged [Refines]
  all_goals apply BitVec.eq_of_getLsbD_eq
  all_goals intro i hi
  all_goals simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]
  all_goals grind only [BitVec.getLsbD_of_ge]"""
