"""Finite array reads for the scalar, deterministic MemoryWitness fragment."""
import region_memory
import region_bulk
import region_partial
import region_unread
import symbolic
from worker import evaluate_for
from region_core import contract as rules
from symbolic_bits import Circuit, Limit, Unsupported, bits, value
from symbolic_ops import Value, choose, mismatch
from symbolic_program import Execution, difference, initial, missing, order, registers


class Entry:
    """One symbolic byte and permission for each distinct address, shared by both sides."""

    def __init__(self, c, blocks=None):
        self.blocks = blocks or {}
        self.c, self.cells, self.valid = c, {}, 1

    def cell(self, store, address):
        cell = self.byte(store, address)
        size = self.blocks.get(store, 1)
        if size > 1:
            high = address[size.bit_length()-1:]
            for i in range(size):
                sibling = self.byte(store, bits(size.bit_length()-1, i) + high)
                self.valid = self.c.both(self.valid, self.c.equal(cell[1:], sibling[1:]))
        return cell

    def byte(self, store, address):
        key = store, address
        if key in self.cells:
            return self.cells[key]
        if len(self.cells) >= 128:
            raise Limit("memory footprint")
        c = self.c
        byte, read, write = c.word(8), c.fresh(), c.fresh()
        # The two permission bits mean level >= 1 and level >= 2.
        # No permission on the final byte. The one-past address must fit.
        constraints = [c.either(-write, read), c.either(-read, -c.all(address))]
        if store == 0:
            constraints.append(c.either(-read, c.any(address)))
        for (other, addr), (b, r, w) in self.cells.items():
            if store != other:
                continue
            same = c.equal(address, addr)
            agree = c.equal(byte + (read, write), b + (r, w))
            constraints.append(c.either(-same, agree))
        self.valid = c.both(self.valid, c.all(constraints))
        self.cells[key] = byte, read, write
        return self.cells[key]

    def witness(self, model, fuel, coins):
        cells, rows = {}, {}
        for (store, addr), (byte, read, write) in self.cells.items():
            key = store, value(model, addr)
            cells[key] = value(model, byte)
            if read in model:
                rows[key] = 2 if write in model else 1
        return dict(rows=[[*k, 1, v] for k, v in rows.items()], cells=[[*k, v] for k, v in cells.items()],
                    probes=[list(k) for k in cells], fuel=fuel, coins=coins)


class Memory:
    def __init__(self, entry, target, frames=()):
        self.entry, self.target, self.writes = entry, target, []
        self.frames = frames
        self.defined = 1

    def read(self, store, addr):
        c = self.entry.c
        result = Value(self.entry.cell(store, addr)[0])
        for st, at, enabled, byte in self.writes:
            if store == st:
                result = choose(c, c.both(enabled, c.equal(addr, at)), byte, result)
        return result

    def access(self, regs, effect, reach):
        c = self.entry.c
        aw, size, align = (effect[k] for k in ("aw", "size", "align"))
        kind, index, *origin = effect["place"]
        frame = kind == "frame"
        space = 5 if frame else index
        if (kind not in ("space", "frame") or space not in region_memory.SPACES or
                aw != region_memory.SPACES[space][0] or not 0 < size <= 16 or
                effect["w"] != 8 * size or align <= 0 or align & (align - 1) or
                effect.get("extend", "none") != "none" or effect["kind"] not in ("load", "store") or
                space == 4 and effect["kind"] == "store"):
            raise Unsupported("memory effect shape")
        store = 16 + index if frame else region_bulk.store_of(space)
        base, poison = regs.get((aw, effect["addr"]), missing(aw))
        allowed = [-poison, -c.any(base[:align.bit_length()-1])]
        if frame:
            start, bad = regs.get((aw, origin[0]), missing(aw))
            limit = self.frames[index]["size"] - size + 1
            allowed.extend((-bad, -c.add(base, bits(aw, size - 1))[1]))
            base = c.add(base, start, sub=True)[0]
            allowed.append(c.less(base, bits(aw, limit)) if limit > 0 else -1)
        load = effect["kind"] == "load"
        addresses = []
        for i in range(size):
            addr, wrap = c.add(base, bits(aw, i))
            addresses.append(addr)
            if frame:
                continue
            _, read, write = self.entry.cell(store, addr)
            permission = c.both(read, -write) if space == 4 else read if load else write
            allowed.extend((-wrap, permission))
        if effect["big"]:
            addresses.reverse()  # enumerate bytes in register significance order
        ok = c.all(allowed)
        key = effect["w"], effect["reg"]
        if load:
            data = [self.read(store, a) for a in addresses]
            bad = c.any(b.poison for b in data)
            regs[key] = Value(tuple(x for b in data for x in b.word), bad)
            if self.target:
                self.defined = c.both(self.defined, -c.all((reach, ok, bad)))
        else:
            word, poison = regs.get(key, missing(key[0]))
            for i, addr in enumerate(addresses):
                self.writes.append((store, addr, c.both(reach, ok), Value(word[i*8:i*8+8], poison)))
        return ok


def query(graphs, contract, budget, check=True):
    from symbolic_float_memory import WholeMemory, linear, joint

    part = contract.get("memory", {})
    if (contract["direction"] != rules.DIRECTION or rules.target_gaps(contract) or contract["events"]
            or contract["conclusion"] != rules.REFINES or contract.get("placement")
            or part.get("accesses") != "modeled" or part["premises"] or part["frames"]):
        raise Unsupported("memory contract, premises or placement")
    sides, _ = region_memory.programs(graphs, contract, refute=True)
    if sides["old"].FLOATS:
        result = joint(sides, contract, budget)
        if check and result["status"] == "candidate":
            inputs = result["inputs"]
            result["facts"] = evaluate_for("check-model", inputs, lambda: region_memory.check_refutation(
                graphs, inputs, result["ends"], result["memory"], contract))
        return result
    idle = {s: set(region_unread.unread(p.blocks)) for s, p in sides.items()}
    for s, p in sides.items():
        if (any(type(i[0]) is str and i[0] != "access" and not (i[0] == "pick" and i[2] in idle[s])
                for insts, _ in p.blocks for i in insts)
                or any("lanes" in e for e in p.found.values()) or region_partial.joined_lanes(p, graphs[s])):
            raise Unsupported("memory choices or vector accesses")
    c = Circuit()
    entry, ram = initial(c, contract), Entry(c, region_memory.read_blocks(sides["old"]))
    for s, program in sides.items():
        try:
            order(program.blocks)
        except Unsupported as exc:
            if str(exc) != "cyclic control flow":
                raise
            sides[s] = linear(c, program, entry, idle[s])
    left, right = WholeMemory(ram, False), WholeMemory(ram, True)
    old = Execution(c, sides["old"], graphs["old"], entry, left, whole_function=True, unread=idle["old"])
    new = Execution(c, sides["new"], graphs["new"], entry, right, whole_function=True, unread=idle["new"])
    # Everywhere else both final arrays equal the shared entry array.
    changed = c.any(mismatch(c, left.read(st, a), right.read(st, a)) for st, a in ram.cells)
    goal = c.all((ram.valid, right.defined, difference(c, old, new, changed)))
    # Expose changed bytes for stores and unsafe accesses for loads.
    # Keep the unrestricted obligation if the preferred difference is impossible.
    prefer = [-new.ub, changed] if left.writes or right.writes else [new.ub] if len(sides["new"].blocks) > 1 else []
    model = c.solve(goal, budget, prefer=prefer)
    if model is None:
        return dict(status="none", reason="unsatisfiable memory witness constraint")
    inputs, witness = registers(entry, model), ram.witness(model, old.fuel, new.target_coins(model))
    ends = dict(old=dict(kind="returns"), new=dict(kind="undefined" if new.ub in model else "returns"))
    facts = {}
    if check:
        facts = evaluate_for("check-model", inputs, lambda: region_memory.check_refutation(
            graphs, inputs, ends, witness, contract))
    return dict(status="candidate", inputs=inputs, ends=ends, memory=witness, facts=facts)


def refute(graphs, contract, *, budget, check=True):
    return symbolic.attempt(query, graphs, contract, budget, check)
