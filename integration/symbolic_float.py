"""SAT encoding of FPProgram.refutes. Only the original kernel check gives a verdict."""
import region_program as rp
import region_float
import region_partial
import symbolic
from region_unread import reads, unread
from region_core import contract as rules
from symbolic_bits import Circuit, Limit, Unsupported, bits, resize, value
from symbolic_float_sites import alternatives, free, Pattern
from symbolic_ops import Value, decided, traps
from symbolic_program import expression, missing, order, registers


def abstract(x):
    return x is None or isinstance(x, Pattern)


def pattern_op(c, key, w, args):
    """symBits. Unsupported literal combinations are SVal.unknown."""
    x = args[0].word
    if any(a.word is None for a in args):
        return None
    if key in ("G_TRUNC", "G_ZEXT"):
        return Pattern(resize(x, w))
    if key in ("G_SHL", "G_LSHR"):
        amount = args[1].word
        if any(b not in (1, -1) for b in amount):
            raise Unsupported("variable shift of a literal pattern")
        n = value({1}, amount)
        if n < w:
            return Pattern(resize(x[n:], w) if key == "G_LSHR" else (bits(n, 0) + x)[:w])
        return None
    if key not in ("G_AND", "G_OR", "G_XOR"):
        return None
    result = []
    for a, b in zip(x, args[1].word, strict=True):
        if isinstance(b, tuple):
            a, b = b, a
        if not isinstance(a, tuple):
            result.append({"G_AND": c.both, "G_OR": c.either, "G_XOR": c.xor}[key](a, b))
        elif a == b:
            result.append(-1 if key == "G_XOR" else a)
        elif isinstance(b, tuple):
            if a[0] is b[0]:
                raise Unsupported("symbolic polarity on repeated pattern")
            return None
        elif key == "G_XOR":
            result.append((a[0], c.xor(a[1], b)))
        elif b in (1, -1):
            result.append(a if (key == "G_AND") == (b == 1) else b)
        else:
            raise Unsupported("variable mask on a literal pattern")
    return Pattern(result)


def atom(regs, arg):
    if arg[0] == "lit":
        return Value(bits(arg[1], int(arg[2], 16)))
    return regs.get((arg[2], arg[1]), missing(arg[2]))


def deterministic(c, regs, inst):
    w, _, expr = inst
    if expr[0] != "op":
        yield 1, atom(regs, expr)
        return
    _, key, _, args = expr
    items = [atom(regs, a) for a in args]
    x, px = items[0]
    if any(abstract(a.word) for a in items):
        if key == "G_SELECT" and not abstract(x) and all(a[0] == "in" for a in args):
            yield px, Value(None)
            yield c.both(-px, x[0]), items[1]
            yield c.both(-px, -x[0]), items[2]
            return
        if rp.can_trap(inst):
            raise Unsupported("trap on an unknown value")
        poison = c.any(a.poison for a in items)
        yield poison, Value(None)
        yield -poison, Value(pattern_op(c, key, w, items))
        return
    trap = traps(c, key.partition("+")[0], items)
    yield trap, None
    if trap != 1:
        yield -trap, expression(c, regs, rp.tree_of(key, w, args))


def choices(c, regs, inst, coin):
    """choiceAlts. An arbitrary word is bound once, even when read twice."""
    tag = inst[0]
    w, _ = rp.target(inst)
    if tag == "pick":
        enabled = 1
    elif tag in ("freeze", "use", "anyext"):
        _, fields = rp.site_fields(inst)
        v = fields.v if tag == "anyext" else w
        src = regs.get((v, fields.src), missing(v))
        if tag == "anyext":
            high = free(w-v) if coin is None else coin[v:]
            yield src.poison, missing(w)
            yield -src.poison, Value(None if src.word is None else Pattern(src.word + high))
            return
        if tag == "freeze":
            enabled = src.poison
            yield -enabled, Value(free(w)) if src.word is None else src
        else:
            flag, bad = regs.get((1, fields.flag), missing(1))
            if abstract(flag):
                yield 1, Value(None)
                return
            yield bad, Value(None)
            enabled = c.both(-bad, flag[0])
            yield c.both(-bad, -flag[0]), src
    else:
        raise Unsupported("choice " + tag)
    if coin is not None:
        yield enabled, Value(coin)
    elif w == 1:
        yield enabled, Value((-1,))
        yield enabled, Value((1,))
    else:
        yield enabled, Value(free(w))


def transfer(c, regs, inst, coin):
    if not rp.is_site(inst):
        yield from deterministic(c, regs, inst)
    elif not region_float.is_fp(inst):
        yield from choices(c, regs, inst, coin)
    elif inst[0] == "rewrite":
        # FPInst.alts returns .unknown even when the ordinary value is poison.
        # symArm can still select an independent, modeled alternative.
        yield 1, Value(None)
    else:
        operands = [regs.get(key, missing(key[0])) for key in reads(inst)]
        poison = c.any(a.poison for a in operands)
        yield poison, missing(rp.target(inst)[0])
        if poison != 1:
            for guard, word in alternatives(c, inst, [a.word for a in operands], coin):
                yield c.both(-poison, guard), Value(word)


def target_results(c, alternatives):
    """A fixed target coin determines one result. Merge disjoint word arms
    with a multiplexer, keeping unknowns and free patterns as separate paths.
    """
    guard, result = -1, None
    for path, item in alternatives:
        if path == -1:
            continue
        if item is None or abstract(item.word):
            yield path, item
        else:
            result = item if result is None else Value(c.select(path, item.word, result.word),
                                                      c.mux(path, item.poison, result.poison))
            guard = c.either(guard, path)
    if result is not None:
        yield guard, result


def factored(body):
    """Only operations whose arms are disjoint for a fixed target coin.
    Mode unions and BF16 FMA can have several simultaneous results.
    """
    for inst in body:
        if rp.is_site(inst):
            if inst[0] not in ("arith", "hole", "rewrite", "pick", "flip") and inst[:3] != ("wide", "fma", "f32"):
                return False
        elif rp.can_trap(inst) or region_partial.limited(inst[2]):
            return False
    return True


def target_block(c, body, term, entry, row, idle):
    """Factor a return block by def-use. Each register has a disjoint
    guarded partition over the same symbolic entry and coin variables.
    Only join the partitions read by the current instruction.
    """
    regs = {key: {v: 1} for key, v in entry.items()}
    steps = 0

    def join(keys):
        nonlocal steps
        states = [(1, {})]
        for key in dict.fromkeys(keys):
            if key not in regs:
                continue
            steps += len(states) * len(regs[key])
            if steps > 16000:
                raise Limit("floating-point path limit")
            states = [(g, {**state, key: v}) for guard, state in states for v, h in regs[key].items()
                      if (g := c.both(guard, h)) != -1]
        return states

    for inst in body:
        if inst[0] == "pick" and inst[2] in idle:
            row.append(())
            continue
        key = rp.target(inst)
        coin = None
        if rp.is_site(inst):
            coin = c.word(region_float.formats(inst)[-1].coins + 2 if region_float.is_fp(inst) else key[0])
        row.append(coin or ())
        arms = ((c.both(g, h), v) for g, state in join(() if inst[0] == "rewrite" else reads(inst))
                for h, v in transfer(c, state, inst, coin))
        parts = {}
        # Arithmetic creates fresh independent bits for quiet/free results.
        # Disjoint paths of this site can share those identities. A SELECT
        # or a copy, in contrast, must preserve the identities it reads.
        fresh = free(key[0]) if inst[0] == "arith" or inst[:2] == ("wide", "fma") else None
        for guard, item in target_results(c, arms):
            if fresh and isinstance(item.word, Pattern):
                item = Value(Pattern(f if isinstance(b, tuple) else b for f, b in zip(fresh, item.word, strict=True)))
            parts[item] = c.either(parts.get(item, -1), guard)
        regs[key] = parts
    for guard, state in join(term[2]):
        yield guard, (term[1], [(w, max(r, rp.LOCATIONS-1), state.get((w, r), missing(w))) for w, r in term[2]])


def execute(c, program, entry, selectors=None, memory=None):
    """Guarded CFG paths. Index target choices by dynamic row and instruction."""
    order(program.blocks)
    idle = set(unread(program.blocks))
    if memory is None and selectors is not None and len(program.blocks) == 1:
        body, term = program.blocks[0]
        if term[0] == "ret" and factored(body):
            selectors.append([])
            yield from target_block(c, body, term, entry, selectors[0], idle)
            return
    todo = [(1, 0, 0, entry)]
    steps = 0
    while todo:
        guard, depth, b, regs = todo.pop()
        body, term = program.blocks[b]
        if selectors is not None:
            if depth == len(selectors):
                selectors.append([])
            row = selectors[depth]
            row.extend([()] * (len(body)-len(row)))
        # At a return, paths that agree on every remaining read have the
        # same continuation. Keep the union of their guards, including
        # every source choice. Other blocks retain the entire PHI state.
        remaining = {}
        if memory is None and term[0] == "ret":
            needed = set(term[2])
            for k in reversed(range(len(body))):
                remaining[k] = sorted(needed)
                needed.discard(rp.target(body[k]))
                needed.update(reads(body[k]))
        states = {tuple(regs.items()): guard}
        for k, inst in enumerate(body):
            # The row already reserves this position, possibly shared by another path.
            if inst[0] == "pick" and inst[2] in idle:
                continue
            key = None if inst[0] == "access" else rp.target(inst)
            coin = None
            if key is not None and selectors is not None and rp.is_site(inst):
                width = region_float.formats(inst)[-1].coins + 2 if region_float.is_fp(inst) else key[0]
                if len(row[k]) < width:
                    row[k] += c.word(width-len(row[k]))
                coin = row[k][:width]
            following = {}
            steps += len(states)
            if steps > 16000:
                raise Limit("floating-point path limit")
            for state, guard in states.items():
                regs = dict(state)
                if key is None:
                    ok = memory.access_path(regs, inst[1], guard)
                    yield c.both(guard, -ok), None
                    path = c.both(guard, ok)
                    if path != -1:
                        after = tuple(regs.items())
                        following[after] = c.either(following.get(after, -1), path)
                    continue
                # Every reached reading must satisfy the function range.
                # A failing reading cannot simply be removed from the union.
                if not rp.is_site(inst) and region_partial.limited(inst[2]):
                    _, op, _, args = inst[2]
                    operands = [atom(regs, a) for a in args]
                    if any(abstract(v.word) for v in operands):
                        raise Unsupported("range on a literal pattern")
                    c.clauses.append((-guard, decided(c, op, operands)))
                for condition, item in transfer(c, regs, inst, coin):
                    path = c.both(guard, condition)
                    if path == -1:
                        continue
                    if item is None:
                        yield path, None
                        continue
                    after = {**regs, key: item}
                    next_state = tuple((r, after[r]) for r in remaining.get(k, after) if r in after)
                    following[next_state] = c.either(following.get(next_state, -1), path)
            states = following
        steps += len(states)
        if steps > 16000:
            raise Limit("floating-point path limit")
        for state, guard in states.items():
            regs = dict(state)
            if term[0] == "ret":
                result = term[1], [(w, max(r, rp.LOCATIONS-1), regs.get((w, r), missing(w))) for w, r in term[2]]
                yield guard, result if memory is None else (*result, regs.get("writes", ()))
                continue
            if term[0] == "br":
                edges = [(guard, *term[1:])]
            else:
                cond, bad = regs.get((1, term[1]), missing(1))
                if abstract(cond):
                    raise Unsupported("branch on a literal pattern")
                yield c.both(guard, bad), None
                live = c.both(guard, -bad)
                edges = [(c.both(live, cond[0]), *term[2:4]), (c.both(live, -cond[0]), *term[4:6])]
            for path, dest, phis in edges:
                if path != -1:
                    updates = {(w, r): atom(regs, expr) for w, r, expr in phis}
                    todo.append((path, depth+1, dest, {**regs, **updates}))


def clash(c, old, new):
    """SEnd.clash. Eliminate a free literal by collecting its required polarities."""
    if old is None:
        return -1
    if new is None or old[0] != new[0] or len(old[1]) != len(new[1]):
        return 1
    needs, bad = {}, -1
    for (w, r, (x, px)), (v, s, (y, py)) in zip(old[1], new[1]):
        if (w, r) != (v, s):
            return 1
        if x is None:
            continue
        bad = c.either(bad, c.both(-px, py))
        if y is None:
            continue
        active = c.both(-px, -py)
        for a, b in zip(x, y, strict=True):
            if isinstance(b, tuple):
                a, b = b, a
            if isinstance(b, tuple):
                continue
            if not isinstance(a, tuple):
                bad = c.either(bad, c.both(active, c.xor(a, b)))
                continue
            key, phase = a
            bit = c.xor(phase, b)
            zero, one = needs.get(key, (-1, -1))
            zero = c.either(zero, c.both(active, -bit))
            one = c.either(one, c.both(active, bit))
            needs[key] = zero, one
            bad = c.either(bad, c.both(zero, one))
    return bad


def modeled_arms(target, selectors):
    """Prefer explicit fast-math alternatives over the opaque rewrite arm.

    A pick driving SELECT is an existential target choice. The preference
    only splits the SAT obligation. No entry bit is fixed, and Circuit.solve
    retains the unrestricted obligation on a miss or conflict limit.
    """
    if len(target.blocks) != 1 or not selectors:
        return []
    picks, opaque, preferred = {}, set(), []
    for inst, coin in zip(target.blocks[0][0], selectors[0], strict=True):
        if not rp.is_site(inst) and inst[2][:2] == ("op", "G_SELECT") and len(reads(inst)) == 3:
            cond, yes, _ = reads(inst)
            if cond in picks:
                preferred.append(-picks[cond] if yes in opaque else picks[cond])
        key = rp.target(inst)
        opaque.discard(key)
        picks.pop(key, None)
        if inst[0] == "rewrite":
            opaque.add(key)
        elif inst[:2] == ("pick", 1) and coin:
            picks[key] = coin[0]
    return preferred


def projected(c, paths, k):
    """Existentially merge guards with identical observations of register k."""
    guards = {}
    for g, x in paths:
        if g != -1:
            key = None if x is None else (x[0], (x[1][k],))
            guards[key] = c.either(guards.get(key, -1), g)
    return [(g, x) for x, g in guards.items()]


def separation(c, left, right):
    """One target outcome must differ from every compatible source outcome."""
    if len(left)*len(right) > 20000:
        # A single distinguishing register suffices. Keep all paths, including
        # UB, and require the original joint Lean check on the resulting model.
        sizes = {len(x[1]) for paths in (left, right) for _, x in paths if x is not None}
        if len(sizes) != 1 or min(sizes) < 2:
            raise Limit("floating-point observation pairs")
        goals = [separation(c, projected(c, left, k), projected(c, right, k)) for k in range(min(sizes))]
        return c.any(g for g, _ in goals), goals[0][1]
    clash_all = c.all(c.either(-c.both(g, h), clash(c, x, y))
                      for g, x in left for h, y in right if g != -1 and h != -1)
    returns = c.any(g for g, x in right if x is not None)
    undefined = c.any(g for g, x in right if x is None)
    goal = c.all((c.any(g for g, _ in left), clash_all, c.xor(returns, undefined)))
    return goal, returns


def overflow_cancellation(c, program, other, entry):
    """Prefer an overflowing product that a fused addition brings back into range.

    Use a power of two for one factor. In units of 2^emax, the product
    magnitude lies in [2, 3) and the opposite addend in [3/2, 2).
    The separate multiply overflows but the exact sum is below 3/2 in magnitude.
    """
    if not any(inst[:2] == ("arith", "mul") for inst in other.blocks[0][0]):
        return []
    regs = dict(entry)
    for inst in program.blocks[0][0]:
        operands = reads(inst)
        if inst[:2] == ("wide", "fma") and all(key in regs for key in operands):
            f = region_float.formats(inst)[-1]
            x, y, z = (regs[key].word for key in operands)
            a, b, d = (word[f.frac:-1] for word in (x, y, z))
            total, carry = c.add(a, b)
            return [-c.all(a), -c.all(b), c.equal(total + (carry,), bits(len(a)+1, f.top + f.bias)),
                    c.equal(d, bits(len(d), f.top-1)), c.xor(c.xor(x[-1], y[-1]), z[-1]),
                    -c.any(x[:f.frac]), -y[f.frac-1], z[f.frac-1]]
        if (not rp.is_site(inst) and len(operands) == 1 and operands[0] in regs
                and (inst[2][0] == "in" or inst[2][:2] == ("op", "G_TRUNC"))):
            # COPY keeps the word. G_TRUNC keeps its low bits and the same poison flag.
            src = regs[operands[0]]
            regs[rp.target(inst)] = Value(src.word[:inst[0]], src.poison)
        else:
            regs.pop(rp.target(inst), None)
    return []


def solve(source, target, inputs, budget, required=()):
    if rp.shared_storage(name for name, _ in inputs):
        raise Unsupported("overlapping entry registers")
    c, selectors = Circuit(), []
    entry = {name: ((w, rp.location(name)), Value(c.word(w), -1 if (w, rp.location(name)) in required else c.fresh()))
             for name, w in inputs}
    regs = dict(entry.values())
    left = list(execute(c, source, regs))
    right = list(execute(c, target, regs, selectors))
    goal, returns = separation(c, left, right)
    if goal == -1:
        return None
    prefer = (modeled_arms(target, selectors) or overflow_cancellation(c, source, target, regs)
              or overflow_cancellation(c, target, source, regs))
    model = c.solve(goal, budget, prefer=prefer)
    if model is None:
        return None
    coins = [[value(model, word) for word in row] for row in selectors]
    kind = "returns" if returns in model else "undefined"
    ends = dict(old=dict(kind="returns", fuel=len(source.blocks), every=True), new=dict(kind=kind, coins=coins))
    return registers(entry, model), ends


def propose(sides, contract, budget, *, use_bound=True):
    if (contract["direction"] != rules.DIRECTION or rules.target_gaps(contract)
            or contract["conclusion"] != rules.REFINES
            or contract["events"] or contract.get("placement")
            or contract.get("memory", {}).get("accesses", "none") != "none"):
        raise Unsupported("non-scalar or restricted contract")
    inputs = [(x["location"], rp.width(x["type"])) for x in contract["entry"]["inputs"]]
    if use_bound and not inputs and region_float.square_bound(sides["old"], sides["new"]):
        # The target literal needs no choices. The kernel quantifies over every source choice.
        ends = dict(old=dict(kind="returns", fuel=1, every=True), new=dict(kind="returns", coins=[[]]))
        return dict(status="candidate", inputs={}, ends=ends, facts={}, square=True)
    found = solve(sides["old"], sides["new"], inputs, budget, rp.admissible(contract))
    if found is None:
        return dict(status="none", reason="incomplete symbolic abstraction found no separating observation")
    given, ends = found
    if not sides["old"].CHOICES:
        ends = {s: dict(kind=end["kind"], fuel=len(sides[s].blocks)) for s, end in ends.items()}
    return dict(status="candidate", inputs=given, ends=ends, facts={})


def query(graphs, contract, budget):
    from symbolic_program import query as program_query
    return program_query(graphs, contract, budget)


def refute(graphs, contract, *, budget):
    return symbolic.attempt(query, graphs, contract, budget)
