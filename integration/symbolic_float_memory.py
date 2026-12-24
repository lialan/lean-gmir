"""Static loops and whole-range copies in the MemoryWitness solver."""
from types import SimpleNamespace

import region_memory
import region_partial
import symbolic
import symbolic_memory as memory
from region_core import contract as rules
from symbolic_bits import Circuit, Limit, Unsupported, bits
from symbolic_ops import Value, mismatch
from symbolic_program import Execution, difference, initial, missing, registers
from symbolic_float import atom, deterministic


def linear(c, program, entry):
    """Follow only branches reduced to constants, with arbitrary load results.
    Execution below checks all accesses, data dependencies and permissions.
    """
    blocks, pc = [], 0
    regs = dict(entry.values())
    while len(blocks) < 128:
        body, term = program.blocks[pc]
        for inst in body:
            if inst[0] == "access":
                e = inst[1]
                if e["kind"] == "load":
                    regs[e["w"], e["reg"]] = Value(c.word(e["w"]), c.fresh())
                continue
            options = [v for g, v in deterministic(c, regs, inst) if g != -1]
            if len(options) != 1 or options[0] is None or inst[2][:2] == ("op", "TRUTH"):
                raise Unsupported("loop with partial operation")
            regs[inst[:2]] = options[0]
        if term[0] == "ret":
            blocks.append((body, term))
            return SimpleNamespace(blocks=blocks, names=program.names, where={})
        if term[0] == "br":
            pc, phis = term[1:]
        else:
            (cond,), poison = regs[1, term[1]]
            if poison != -1 or abs(cond) != 1:
                raise Unsupported("data-dependent loop control")
            pc, phis = term[2:4] if cond == 1 else term[4:6]
        regs.update({(w, r): atom(regs, expr) for w, r, expr in phis})
        blocks.append((body, ("br", len(blocks)+1, phis)))
    raise Limit("static loop expansion")


class WholeMemory(memory.Memory):
    def access(self, regs, effect, reach):
        """MemoryEffect.run checks one range. A poison byte poisons the whole load."""
        size, w, aw = effect["size"], effect["w"], effect["aw"]
        if size <= 16:
            return super().access(regs, effect, reach)
        if w != 8 * size:
            raise Unsupported("non-whole bulk access")
        c = self.entry.c
        load = effect["kind"] == "load"
        base, poison = regs.get((aw, effect["addr"]), missing(aw))
        key = w, effect["reg"]
        data = regs.get(key, missing(w))
        # Stage stores until every byte has permission. Load all bytes from
        # the same preceding writes, even when the destination overlaps.
        staged = memory.Memory(self.entry, False)
        if load:
            staged.writes = self.writes
        allowed, loaded = [], []
        for i in range(size):
            addr, wrap = c.add(base, bits(aw, i))
            byte = dict(effect, size=1, w=8, addr=0, reg=1, align=effect["align"] if not i else 1)
            local = {(aw, 0): Value(addr, c.either(poison, wrap))}
            if not load:
                local[8, 1] = Value(data.word[8*i:8*i+8], data.poison)
            allowed.append(staged.access(local, byte, 1))
            if load:
                loaded.append(local[8, 1])
        ok = c.all(allowed)
        enabled = c.both(reach, ok)
        if load:
            bad = c.any(v.poison for v in loaded)
            regs[key] = Value(tuple(bit for v in loaded for bit in v.word), bad)
            if self.target:
                self.defined = c.both(self.defined, -c.both(enabled, bad))
        else:
            self.writes.extend((st, addr, enabled, v) for st, addr, _, v in staged.writes)
        return ok


def query(graphs, contract, budget):
    part = contract.get("memory", {})
    copied = part.get("copied")
    if not copied:
        try:
            return memory.query(graphs, contract, budget)
        except Unsupported as exc:
            if str(exc) != "cyclic control flow":
                raise
    elif (contract["direction"] != rules.DIRECTION or rules.target_gaps(contract) or contract["events"]
          or contract["admissible"] != {"and": []} or contract.get("placement")
          or part.get("accesses") != "modeled" or part["premises"] or part["frames"]):
        raise Unsupported("memory contract, premises or placement")
    sides, _ = region_memory.programs(graphs, contract, refute=True)
    for s, p in sides.items():
        if (any(i[0] != "access" and type(i[0]) is str for body, _ in p.blocks for i in body)
                or any("lanes" in e for e in p.found.values()) or region_partial.joined_lanes(p, graphs[s])):
            raise Unsupported("memory choices or vector accesses")
    c = Circuit()
    entry, ram = initial(c, contract, []), memory.Entry(c)
    left, right = WholeMemory(ram, False), WholeMemory(ram, True)
    old, new = [Execution(c, sides[s] if copied else linear(c, sides[s], entry), graphs[s], entry, state)
                for s, state in (("old", left), ("new", right))]
    changed = c.any(mismatch(c, left.read(st, a), right.read(st, a)) for st, a in ram.cells)
    goal = c.all((ram.valid, right.defined, difference(c, old, new, changed)))
    model = c.solve(goal, budget)
    if model is None:
        return dict(status="none", reason="unsatisfiable memory witness constraint")
    given, witness = registers(entry, model), ram.witness(model, old, new)
    ends = dict(old=dict(kind="returns"), new=dict(kind="undefined" if new.ub in model else "returns"))
    facts = region_memory.check_refutation(graphs, given, ends, witness, contract)
    return dict(status="candidate", inputs=given, ends=ends, memory=witness, facts=facts)


def refute(graphs, contract, *, budget):
    return symbolic.attempt(query, graphs, contract, budget)
