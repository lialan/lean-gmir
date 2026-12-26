"""Static loops and whole-range copies in the MemoryWitness solver."""
from types import SimpleNamespace

import symbolic_memory as memory
from symbolic_bits import Limit, Unsupported, bits
from symbolic_ops import Value
from symbolic_program import missing
from symbolic_float import atom, deterministic


def linear(c, program, entry, unread):
    """Follow only branches reduced to constants, with arbitrary load results.
    Execution below checks all accesses, data dependencies and permissions.
    """
    blocks, pc = [], 0
    regs = dict(entry.values())
    while len(blocks) < 128:
        body, term = program.blocks[pc]
        for inst in body:
            if inst[0] == "pick" and inst[2] in unread:
                continue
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
        for i in (reversed(range(size)) if effect["big"] else range(size)):
            addr, wrap = c.add(base, bits(aw, i))
            byte = dict(effect, size=1, w=8, addr=0, reg=1, align=effect["align"] if not i else 1)
            local = {(aw, 0): Value(addr, c.either(poison, wrap))}
            if not load:
                j = size - 1 - i if effect["big"] else i
                local[8, 1] = Value(data.word[8*j:8*j+8], data.poison)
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


class SiteMemory(memory.Memory):
    """Carry the writes of each successful FP path with that path's registers."""

    def access_path(self, regs, effect, guard):
        from symbolic_float import abstract, free, Pattern

        aw, w = effect["aw"], effect["w"]
        key = w, effect["reg"]
        if abstract(regs.get((aw, effect["addr"]), missing(aw)).word):
            raise Unsupported("symbolic pattern as address")
        self.writes = list(regs.get("writes", ()))
        start = len(self.writes)
        store = effect["kind"] == "store"
        if store and regs.get(key, missing(w)).word is None:
            data = {**regs, key: Value(free(w), regs[key].poison)}
        else:
            data = regs
        ok = self.access(data, effect, guard)
        if store:
            # A path continuing past the store implies its guard and ok.
            # The distinct byte offsets of this one store cannot alias.
            offsets = tuple(a for _, a, _, _ in self.writes[start:])
            self.writes[start:] = [(s, a, offsets, b) for s, a, _, b in self.writes[start:]]
            regs["writes"] = tuple(self.writes)
        else:
            word, bad = regs[key]
            if any(isinstance(b, tuple) for b in word):
                regs[key] = Value(Pattern(word), bad)
        return ok

    def read(self, store, addr):
        from symbolic_ops import choose

        c = self.entry.c
        # Frame stores are separate and initially poison (entryMemory).
        result = missing(8) if store >= 16 else Value(self.entry.cell(store, addr)[0])
        for st, at, offsets, byte in self.writes:
            if store != st:
                continue
            if addr == at:
                result = byte
            elif addr not in offsets:
                if any(isinstance(b, tuple) for b in byte.word + result.word):
                    # A mux cannot represent a conditional free literal. Keep the
                    # earlier pattern only on models where this write misses it.
                    self.entry.valid = c.both(self.entry.valid, -c.equal(addr, at))
                else:
                    result = choose(c, c.equal(addr, at), byte, result)
        return result

    def observe(self, ends):
        for guard, end in ends:
            if end is None:
                yield guard, None
                continue
            label, seen, self.writes = end
            probes = [(8, i, self.read(st, a)) for i, (st, a) in enumerate(self.entry.cells)]
            yield guard, (label, seen + probes)


def joint(sides, contract, budget, graphs=None):
    """Apply SEnd.clash once to the return and all observed memory bytes."""
    from symbolic_bits import Circuit, value
    from symbolic_float import execute, separation
    from symbolic_program import initial, registers

    c, selectors = Circuit(), []
    entry, ram = initial(c, contract), memory.Entry(c, memory.region_memory.read_blocks(sides["old"]))
    frames = contract["memory"]["frames"]
    restricted = memory.region_memory.frame_extents(sides["old"], frames)
    if frames:
        import region_pointer
        if (graphs is None or contract["direction"] != memory.rules.DIRECTION or memory.rules.target_gaps(contract)
                or any(f["observed"] for f in frames)):
            raise Unsupported("unmodeled frame placement or observation")
        ram.valid = region_pointer.layout_constraints(c, entry, graphs)
    shared = frames != restricted and memory.region_memory.shared_frame_padding(sides, frames)
    old, new = SiteMemory(ram, False, frames if shared else restricted), SiteMemory(ram, True, frames)
    regs = dict(entry.values())
    left = list(execute(c, sides["old"], regs, memory=old))
    right = list(execute(c, sides["new"], regs, selectors, new))
    goal, returns = separation(c, list(old.observe(left)), list(new.observe(right)))
    model = c.solve(c.all((ram.valid, new.defined, goal, returns if shared else 1)), budget,
                    prefer=[returns, c.all(-v.poison for v in regs.values())])
    if model is None:
        return dict(status="none", reason="no joint memory witness")
    coins = [[value(model, word) for word in row] for row in selectors]
    witness = ram.witness(model, len(sides["old"].blocks), coins)
    ends = dict(old=dict(kind="returns"), new=dict(kind="returns" if returns in model else "undefined"))
    return dict(status="candidate", inputs=registers(entry, model), ends=ends, memory=witness, facts={})
