"""Bounded symbolic execution of the two programs used by check_refutation."""
from graphlib import CycleError, TopologicalSorter

import region_program as rp
import region_pointer
from worker import evaluate_for
import region_partial
from families.fields import packed_result
from region_core import contract as rules
from symbolic_bits import Circuit, Limit, Unsupported, bits, value
from symbolic_ops import Value, choose, decided, mismatch, operation, site, traps


def missing(w):
    return Value(bits(w, 0), 1)


def expression(c, regs, tree):
    if tree[0] == "in":
        _, r, w = tree
        return regs.get((w, r), missing(w))
    if tree[0] == "lit":
        return Value(bits(tree[1], int(tree[2], 16)))
    _, op, widths, slot, args = tree
    return operation(c, op, widths, [expression(c, regs, a) for a in args])[slot]


def order(blocks):
    sort = TopologicalSorter()
    for b, (_, term) in enumerate(blocks):
        sort.add(b)
        if term[0] == "br":
            sort.add(term[1], b)
        if term[0] == "brcond":
            sort.add(term[2], b)
            sort.add(term[4], b)
    try:
        return list(sort.static_order())
    except CycleError as exc:
        raise Unsupported("cyclic control flow") from exc


def merge(c, incoming):
    """Parallel edge transfers have already read the predecessor state."""
    reach, first = incoming[0]
    regs = first.copy()
    for edge, state in incoming[1:]:
        for key in sorted(regs.keys() | state.keys()):
            blank = missing(key[0])
            regs[key] = choose(c, edge, state.get(key, blank), regs.get(key, blank))
        reach = c.either(reach, edge)
    return reach, regs


class Execution:
    def schedule(self, blocks, entry, unroll):
        """Each edge transfers to the next depth in a cyclic graph."""
        pending = {0: [(1, dict(entry.values()))]}
        self.bounded = False
        try:
            ordered = order(blocks)
        except Unsupported:
            if not unroll:
                raise
            self.bounded = True
        else:
            for b in ordered:
                yield b, pending.get(b, []), pending
            return
        self.fuel = 64
        for _ in range(self.fuel):
            following = {}
            for b, incoming in pending.items():
                yield b, incoming, following
            pending = following
            if not pending:
                break

    def __init__(self, c, program, graph, entry, memory=None, *, whole_function=False, whole=(), unread=()):
        self.coins, self.variables, self.exits, self.values = [], [], [], {}
        self.valid, self.ub = 1, -1
        self.fuel = len(program.blocks)
        if self.fuel > rp.FUEL:
            raise Limit("ending fuel")
        for name, place in entry.items():
            self.values["entry/" + name] = (1, place[1])
        names = {r: name for name, r in program.names.items()}
        locations = {rp.location(name): name for name in entry}
        for ins in graph["instrs"]:
            for write in ins["writes"]:
                loc = write["location"]
                locations[rp.location(loc)] = loc
        for b, incoming, following in self.schedule(program.blocks, entry, whole_function):
            reach, regs = merge(c, incoming) if incoming else (-1, {})
            if len(incoming) > 1 and not self.bounded:
                block = graph["blocks"][b]["id"]
                for (_, reg), item in regs.items():
                    if reg in locations:
                        self.values[f"merge/{block}/{locations[reg]}"] = (reach, item)
            insts, term = program.blocks[b]
            row = []
            self.coins.append((reach, row))
            for k, inst in enumerate(insts):
                if inst[0] == "access":
                    if memory is None:
                        raise Unsupported("memory access")
                    allowed = memory.access(regs, inst[1], reach)
                    self.ub = c.either(self.ub, c.both(reach, -allowed))
                    reach = c.both(reach, allowed)
                    row.append(())
                    continue
                w, r = rp.target(inst)
                if whole_function and inst[0] == "pick" and r in unread:
                    # No path binding needs this word. Keep its target coin slot.
                    row.append(())
                    continue
                if not 1 <= w <= 128 and (rp.is_site(inst) or not packed_result(rp.opcode(inst[2]), w)):
                    raise Unsupported(f"width {w}")
                coin = ()
                if rp.is_site(inst):
                    def read(width, reg):
                        return regs.get((width, reg), missing(width))

                    tag, fields = inst[0], rp.site_fields(inst)[1]
                    if tag not in ("pick", "freeze", "anyext", "use"):
                        raise Unsupported("choice " + tag)
                    low = fields.v if tag == "anyext" else 0
                    if reach == -1 or (tag == "freeze" and read(w, fields.src).poison == -1):
                        coin = bits(w, 0)
                    else:
                        fresh = c.word(w - low)
                        # Keep local path bindings even for sites absent from the
                        # function observation. Lean checks their independence.
                        if r not in unread:
                            self.variables.extend(fresh)
                        coin = bits(low, 0) + fresh
                    result = site(c, tag, fields, read, coin)
                else:
                    tree = inst[2]
                    if tree[0] == "op":
                        _, key, _, args = tree
                        operands = [expression(c, regs, a) for a in args]
                        # RefutedInRange requires decided operands even on the
                        # trapping instruction. Unreached blocks owe no range.
                        if region_partial.limited(tree):
                            ok = decided(c, key, operands)
                            self.valid = c.both(self.valid, c.either(-reach, ok))
                        if (b, k) in whole:
                            uniform = c.all(-c.xor(a.poison, operands[0].poison) for a in operands[1:])
                            self.valid = c.both(self.valid, c.either(-reach, uniform))
                        trap = traps(c, key.partition("+")[0], operands)
                        self.ub = c.either(self.ub, c.both(reach, trap))
                        reach = c.both(reach, -trap)
                        tree = rp.tree_of(key, w, args)
                    result = expression(c, regs, tree)
                row.append(coin)
                regs[w, r] = result
                # RegionCore resolves whole writes directly to the written value.
                # Partial and guarded writes have no Program instruction.
                name = names.get(r)
                if name is not None:
                    self.values[name] = (reach, result)

            def send(path, dst, transfers):
                after = regs.copy()
                for width, reg, expr in transfers:
                    v = expression(c, regs, expr)
                    after[width, reg] = v
                    name = names[reg]
                    prior, prev = self.values.get(name, (-1, missing(width)))
                    self.values[name] = (c.either(path, prior), choose(c, path, v, prev))
                if path != -1:
                    following.setdefault(dst, []).append((path, after))

            if term[0] == "ret":
                seen = [(w, r if r >= rp.LOCATIONS else None, regs.get((w, r), missing(w)))
                        for w, r in term[2]]
                self.exits.append((reach, term[1], seen))
            elif term[0] == "br":
                send(reach, *term[1:])
            else:
                (cond,), poison = regs.get((1, term[1]), missing(1))
                self.ub = c.either(self.ub, c.both(reach, poison))
                reach = c.both(reach, -poison)
                send(c.both(reach, cond), *term[2:4])
                send(c.both(reach, -cond), *term[4:6])

    def target_coins(self, model):
        return [[value(model, word) for word in row] for guard, row in self.coins if guard in model]


def difference(c, old, new, memory_diff=-1, *, above=False):
    """Fate.clash for terminating programs, including a possible UB end."""
    bad = memory_diff if above else c.either(new.ub, memory_diff)
    for left, tag, before in old.exits:
        for right, other, after in new.exits:
            if tag != other or len(before) != len(after):
                differs = 1
            else:
                # refutesAbove needs a defined difference for every aperture.
                differs = c.any(1 if a[:2] != b[:2] else
                                c.both(-b[2].poison if above else 1, mismatch(c, a[2], b[2]))
                                for a, b in zip(before, after))
            bad = c.either(bad, c.all((left, right, differs)))
    # In particular a target trap cannot separate an unfinished source.
    return c.all((old.valid, new.valid, -old.ub, c.any(g for g, _, _ in old.exits), bad))


def path_condition(c, old, new, region, local):
    """Bind RegionPair slots to reached definitions, including edge PHIs."""
    views = local.get("views", {})
    local = local.get("counterexample", local)
    bindings = local.get("witness", local.get("inputs", {}))
    if not isinstance(bindings, dict):
        raise Unsupported("local witness without scalar bindings")
    checks = []
    for item in region["entry"]["inputs"]:
        slot = f"%x{item['slot']}"
        paired = []
        for side, run in (("old", old), ("new", new)):
            if item[side] is None:
                continue
            reachable, (word, poison) = run.values[item[side]]
            checks.append(reachable)
            paired.append(Value(word, poison))
            if bindings:
                row = bindings[slot]
                val = row[0] if isinstance(row, list) else row
                if val == "poison":
                    checks.append(poison)
                else:
                    n = int(val, 16) if isinstance(val, str) else val
                    if type(n) is not int or not 0 <= n < 1 << len(word):
                        raise Unsupported("local witness width")
                    checks.append(c.both(-poison, c.equal(word, bits(len(word), n))))
        if not bindings and len(paired) == 2:
            checks.append(-mismatch(c, *paired))
            checks.append(-mismatch(c, *reversed(paired)))
    differences = []
    for exit_ in region["exits"]:
        for out in exit_["outputs"]:
            if "output" in local and out["slot"] != local["output"]:
                continue
            left, x = old.values[out["old"]]
            right, y = new.values[out["new"]]
            if views.get(out.get("id")) == "not":
                (bit,) = x.word
                x = Value((-bit,), x.poison)
            differences.append(c.all((left, right, mismatch(c, x, y))))
    if not differences:
        raise Unsupported("missing local output binding")
    return c.both(c.all(checks), c.any(differences))


def universal(c, goal, variables):
    """Eliminate each source choice bit by conjoining both cofactors."""
    if len(variables) > rp.SOURCE_BITS:
        raise Unsupported("more than eight source choice bits")
    for var in variables:
        lo, hi = {var: -1}, {var: 1}

        def sub(table, lit):
            return table.get(lit, lit) if lit > 0 else -table.get(-lit, -lit)

        # Gate insertion order is topological. Only dependent nodes change.
        for (a, b), z in list(c.gates.items()):
            if abs(a) in lo or abs(b) in lo:
                for table in (lo, hi):
                    table[z] = c.both(sub(table, a), sub(table, b))
        goal = c.both(sub(lo, goal), sub(hi, goal))
    return goal


def initial(c, contract):
    required = set(rp.admissible(contract))
    entry = {}
    for item in contract["entry"]["inputs"]:
        name, w = item["location"], rp.width(item["type"])
        key = w, rp.location(name)
        entry[name] = key, Value(c.word(w), -1 if key in required else c.fresh())
    if rp.shared_storage([n for n in entry if not region_pointer.described(n)]):
        raise Unsupported("overlapping register views")
    return entry


def registers(entry, model):
    return {name: value(model, x) for name, (_, (x, poison)) in entry.items() if poison not in model}


def query(graphs, contract, budget, path=None, check=True, use_bound=True):
    result = propose(graphs, contract, budget, path, use_bound)
    if result["status"] == "candidate" and check:
        inputs, ends = result["inputs"], result["ends"]
        try:
            result["facts"] = evaluate_for("check-model", inputs, lambda: rp.check_refutation(graphs, inputs, ends, contract))
        except rp.Rejected:
            if not result.get("square"):
                raise
            return query(graphs, contract, budget, path, use_bound=False)
    return result


def propose(graphs, contract, budget, path, use_bound=True):
    if contract["direction"] != rules.DIRECTION or rules.target_gaps(contract):
        raise Unsupported("direction or target mismatch")
    if contract["events"]:
        raise Unsupported("events")
    if contract.get("memory", {}).get("accesses", "none") != "none":
        raise Unsupported("memory effects require a MemoryProgram witness")
    sides = rp.programs(graphs)
    choices = sides["old"].CHOICES
    if sides["old"].FLOATS or (path is None and rp.wide_anyext(sides["old"])
                               and not region_partial.needs_check(*sides.values())):
        if path is not None:
            raise Unsupported("floating-point path binding")
        from symbolic_float import propose as float_proposal
        return float_proposal(sides, contract, budget, use_bound=use_bound)
    if contract["conclusion"] not in (rules.REFINES, rules.TOTAL):
        raise Unsupported("admissibility or choice conclusion")
    if choices and contract["conclusion"] == rules.TOTAL:
        from region_unread import only_unread_picks
        if not only_unread_picks(sides):
            raise Unsupported("admissibility or choice conclusion")
    c = Circuit()
    entry = initial(c, contract)
    # Compute the lower bound used by refutesAbove, separately from the
    # admissible entry. A separation must survive every aperture completion.
    fixed = region_pointer.fixed(graphs)
    for name in fixed & entry.keys():
        key, _ = entry[name]
        entry[name] = key, missing(key[0])
    whole = region_partial.joined_lanes(sides["new"], graphs["new"])
    old_idle, new_idle = (), ()
    if choices:
        from region_unread import unread
        old_idle, new_idle = (set(unread(sides[s].blocks)) for s in ("old", "new"))
    old = Execution(c, sides["old"], graphs["old"], entry, whole_function=path is None, unread=old_idle)
    new = Execution(c, sides["new"], graphs["new"], entry, whole_function=path is None, whole=whole, unread=new_idle)
    above = bool(fixed)
    goal = universal(c, difference(c, old, new, above=above), old.variables)
    goal = c.both(goal, region_pointer.layout_constraints(c, entry, graphs))
    # A particular source path can realize the local witness. All source
    # executions must still fail to match the same target observation.
    if path is not None:
        goal = c.both(goal, path_condition(c, old, new, *path))
    # Try a target trap before comparing quotients. Keep the defined-input preference on a miss.
    defined = [-x.poison for _, x in entry.values() if x.poison != -1]
    prefer = ()
    if path is None and not above and new.ub != -1 and new.ub != old.ub:
        prefer = [*defined, new.ub]
    model = c.solve(goal, budget, prefer=prefer, fallback=defined)
    if model is None:
        if old.bounded or new.bounded:
            raise Limit("no separation within symbolic block bound")
        if above:
            raise Unsupported("a refutation cannot select an aperture")
        if region_partial.needs_check(*sides.values()):
            return dict(status="none", reason=region_partial.REASON + "solver found no model under the operand range constraints")
        return dict(status="none", reason="unsatisfiable separation constraint")
    inputs = registers({k: v for k, v in entry.items() if k not in fixed}, model)
    kind = "undefined" if new.ub in model else "returns"
    ends = dict(old=dict(kind="returns", fuel=old.fuel), new=dict(kind=kind, fuel=new.fuel))
    if choices:
        ends["old"]["every"] = True
        # The all-aperture certificate needs deterministic returns on both sides.
        if not above:
            ends["new"] = dict(kind=kind, coins=new.target_coins(model))
    return dict(status="candidate", inputs=inputs, ends=ends, facts={})
