"""The loads family's vector-to-word rule. Only def-use and theorem premises guide discovery.

The MemoryProgram reader has already expanded each vector into its lanes and range check.
Lean checks both complete instruction lists, including the exact expansion, against Packing.refines.
"""
import json


def operands(body):
    """Record each SSA definition after resolving preceding copies."""
    defs = {}
    for inst in body:
        if type(inst[0]) is int:
            value = inst[2]
            if value[0] == "in":
                value = defs.get(value[1], value)
            elif value[0] == "op":
                value = (*value[:3], [defs.get(x[1], x) if x[0] == "in" else x for x in value[3]], *value[4:])
            defs[inst[1]] = value
    return defs


def lane_proofs(prefix, reg, lanes, required):
    """Read the left-associated strict pack from its result back to its masked inputs."""
    count = len(lanes)
    width = 8 * count
    values = operands(prefix)
    definitions = {}

    def resolve(r):
        return definitions.get(r, ("in", r))

    for k, inst in enumerate(prefix):
        if inst[0] == "pick":
            # Unread, but still consumes a slot before any later freeze.
            continue
        if inst[0] == "freeze":
            definitions[inst[2]] = ("freeze", k, inst[3])
        elif type(inst[0]) is int:
            value = inst[2]
            definitions[inst[1]] = resolve(value[1]) if value[0] == "in" else value
        else:
            return None

    def binary(node, op):
        if node[:3] != ("op", op, width) or any(x[0] != "in" for x in node[3]):
            return None
        return tuple(resolve(x[1]) for x in node[3])

    def literal(node, n):
        return node[:2] == ("lit", width) and int(node[2], 16) == n

    proofs, order, rest = [], [], resolve(reg)
    for i in reversed(range(count)):
        flip = False
        if i:
            parts = binary(rest, "G_OR")
            if not parts:
                return None
            rest, part = parts
            if not binary(part, "G_SHL"):
                rest, part = part, rest
                flip = True
            shift = binary(part, "G_SHL")
            if not shift or not literal(shift[1], 8 * i):
                return None
            masked = shift[0]
        else:
            masked = rest
        args = binary(masked, "G_AND")
        if not args:
            return None
        reverse = literal(args[0], 255)
        if not literal(args[not reverse], 255):
            return None
        x = args[reverse]
        order.append((str(reverse).lower(), str(flip).lower()))
        lane = lanes[i]
        bits = values.get(x[2], ("in", x[2], width)) if x[0] == "freeze" else ("in", x[1], width)
        if lane != ("op", "G_TRUNC", 8, [bits]):
            return None
        if x[0] == "in" and (width, x[1]) in required:
            proofs.append(f"(Packing.live h {width} {x[1]} (by decide +kernel))")
        elif x[0] == "freeze":
            # runWith consumes one number per instruction, including deterministic ones.
            proofs.append(f"(Packing.frozen (t {width} {x[2]}) (ns{'.tail' * x[1]}.headD 0))")
        else:
            return None
    proofs.reverse()
    # Use the direct four-word lemma when its arity matches. Otherwise extend
    # a masked prefix one byte at a time, proving that the shift fits.
    order.reverse()
    if count == 4 and all(x == ("false", "false") for x in order):
        return "Packing.packed " + " ".join(proofs)
    prefix = f"(Packing.startByte {order[0][0]} {proofs[0]} (by decide +kernel))"
    for i, proof in enumerate(proofs[1:], 1):
        room = f"(show {8 * (i + 1)} ≤ {width} from by decide +kernel)"
        prefix = f"(Packing.nextByte {order[i][0]} {order[i][1]} {prefix} {proof} {room})"
    return f"Packing.Prefix.bytes {prefix}"


def plan(sides, request):
    """A single return, with one space store on each side and no other observations."""
    from region_program import admissible
    from region_unread import unread

    old, new = sides["old"], sides["new"]
    if old.big or old.FLOATS or any(len(p.blocks) != 1 or len(p.found) != 1 for p in (old, new)):
        return None
    left, term = old.blocks[0]
    right, end = new.blocks[0]
    if term != end or term[0] != "ret" or term[2] or not right:
        return None
    name, source = next(iter(old.found.items()))
    last = [max((k for k, i in enumerate(body) if i[0] == "access"), default=-1)
            for body in (left, right)]
    stop, pos = last
    if min(last) < 0:
        return None
    for program, body, end in ((old, left, stop), (new, right, pos)):
        idle = set(unread(program.blocks))
        if any(i[0] == "pick" and i[2] not in idle for i in body):
            return None
        if any(type(i[0]) is not int and i[0] != "pick" for i in body[end + 1:]):
            return None
    target = right[pos][1]
    count = len(source.get("lanes", ()))
    if (not count or source["kind"] != target["kind"] or source["kind"] != "store"
            or source["place"] != target["place"] or source["place"][0] != "space"
            or source["size"] != count or target["size"] != count or target["w"] != 8 * count
            or source["align"] != target["align"]):
        return None
    addr, lanes = old.lanes(name)
    if len(lanes) != count + 1 or lanes[-1][1] is not None:
        return None
    cut = stop - 2 * count
    if cut < 0 or any(type(i[0]) is str and i[0] != "pick" for i in left[:cut]):
        return None
    defs = operands(left[:cut])
    proof = lane_proofs(right[:pos], target["reg"], [defs.get(e["reg"]) for e, _ in lanes[:-1]],
                        admissible(request))
    if proof:
        return addr, lanes, cut, stop, pos, proof


def document(graphs, sides, request):
    import region_edges
    from region_core.canon import digest
    from region_core.schema import stamp

    step = dict(rule="packBytes", old=len(sides["old"].blocks[0][0]), new=len(sides["new"].blocks[0][0]),
                to=0, memory=0)
    empty = dict(aparts=[], bits=[], conds=[], defs=[], dirty=[], done=[], facts=[], held=[], lost=[], parts=[])
    return stamp("MemoryComposition/v1", conclusion=request["conclusion"], model=digest(request["memory"]),
                 graphs={s: digest(graphs[s]) for s in ("old", "new")}, relations=[[]], constants=[[]],
                 edgeProofs=region_edges.obligations(sides["old"], sides["new"]),
                 memories=[empty], gamma=[0], entry=[0], blocks=[dict(steps=[step])])


def pure(side, body, start, end):
    from region_program import lean_list
    return lean_list((".det " if type(body[k][0]) is int else "") + f"{side}_0_{k}" for k in range(start, end))


def vector_parts(side, body, lanes, cut, stop):
    from region_program import lean_list
    pairs = lean_list(f"({e['addr']}, {e['reg']})" for e, _ in lanes[:-1])
    stores = lean_list(f".access {side}_0_{k}" if body[k][0] == "access" else f".pure (.det {side}_0_{k})"
                       for k in range(cut, stop + 1))
    return pairs, stores, pure(side, body, 0, cut), pure(side, body, stop + 1, len(body))


def render(doc, graphs, sides, request):
    """Rebuild the rule and its operands at replay. The document supplies no Lean terms."""
    from region_core.canon import canonical, require

    proposal = plan(sides, request)
    require(proposal and canonical({k: v for k, v in doc.items() if k != "summary"}) ==
            canonical(document(graphs, sides, request)),
            "packed store composition")
    addr, lanes, cut, stop, pos, proof = proposal
    left, term = sides["old"].blocks[0]
    right = sides["new"].blocks[0][0]
    target = right[pos][1]
    pairs, stores, op, ot = vector_parts("o", left, lanes, cut, stop)
    check = lanes[-1][0]
    np, nt = pure("n", right, 0, pos), pure("n", right, pos + 1, len(right))
    # Reduce register lookups before comparing flagged expressions under freeze.
    names = ", ".join(f"{side}_0_{k}" for side, end in (("o", cut), ("n", pos)) for k in range(end))
    return [
        f"def sourcePrefix : List ChoiceInst := {op}",
        f"def targetPrefix : List ChoiceInst := {np}",
        "theorem restricted : old.RefinesOn contract new (EntryContract.Holds inputs) := by",
        f"  refine Packing.refines sourcePrefix targetPrefix {ot} {nt} {json.dumps(term[1])} {target['place'][1]} {target['aw']} {addr} {target['addr']} "
        f"{target['reg']} {target['align']} {check['origin']} {target['origin']} "
        f"{pairs} (some {check['reg']}) {stores} rfl rfl rfl ?_ ?_ ?_",
        "  · intro z; exact ⟨_, rfl⟩",
        "  · intro z ns; exact ⟨_, rfl⟩",
        "  intro z h ns",
        "  let s := (runWith sourcePrefix [] z).getD z",
        "  let t := (runWith targetPrefix ns z).getD z",
        f"  have packed := {proof}",
        "  refine ⟨s, t, rfl, rfl, rfl, ?_⟩",
        f"  simp only [s, t, sourcePrefix, targetPrefix, {names}, runWith, ChoiceInst.run, Inst.exec, "
        "Expr.traps, Bool.false_eq_true, Option.getD, List.map_cons, List.map_nil, List.length_cons, "
        "List.length_nil, Expr.eval, Regs.env, Regs.set, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte, "
        "Nat.reduceAdd, Nat.reduceMul] at packed ⊢",
        "  exact packed",
    ]


def reverse_plan(sides, request):
    """Look for a scalar pack with freezes opposite the original vector store."""
    if any(i[0] == "freeze" for body, _ in sides["old"].blocks for i in body):
        return plan(dict(old=sides["new"], new=sides["old"]), request)


def refutation(sides, proposal):
    """Check the actual expansion and every source choice at the submitted entry."""
    from region_float_memory import FPMemoryProgram

    addr, lanes, cut, stop, _, _ = proposal
    body, term = sides["new"].blocks[0]
    pairs, stores, pre, post = vector_parts("n", body, lanes, cut, stop)
    check = lanes[-1][0]
    count = len(lanes) - 1
    effect = (f"{{ Packing.global {check['place'][1]} {check['aw']} {addr} {check['reg']} "
              f"{check['align']} {check['origin']} {count} with lanes := {count} }}")
    return [
        f"def src : FPMemoryProgram := {FPMemoryProgram.lean(sides['old'])}",
        f"def pre : List ChoiceInst := {pre}",
        "theorem top : ¬ old.RefinesOn contract new (EntryContract.Holds inputs) := by",
        "  let ns := witness.coins.headD []",
        "  let s := (runWith pre ns (entryRegs witness.regs)).getD (entryRegs witness.regs)",
        f"  refine Packing.not_refines src witness pre {post} {json.dumps(term[1])} {effect} "
        f"{pairs} (some {check['reg']}) {stores} ns s legal rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_",
        "  · intro z; exact ⟨_, rfl⟩",
        "  · decide +kernel",
    ]
