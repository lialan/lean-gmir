"""Structural keys and change location.

Equal keys are candidates only. A key holds the operation, types, flags,
result slot and ordered operand identities. Commuted operands differ.
"""
from ..canon import canonical, intervals
from .. import schema
from ..graph.relate import inert


class Interner:
    """Assign short ids to full keys. A hash hit compares the complete key."""

    def __init__(self, short=hash):
        self.short, self.buckets, self.count = short, {}, 0

    def get(self, key, create=True):
        bucket = self.buckets.setdefault(self.short(key), [])
        for full, ident in bucket:
            if full == key:
                return ident
        if not create:
            return None
        bucket.append((key, self.count))
        self.count += 1
        return self.count - 1


def operation(graph, i):
    ins = graph.instrs[i]
    key = ins["opKey"], tuple(ins["flags"]), tuple(ins["defs"]), tuple(r["type"] for r in ins["reads"])
    return (*key, canonical(ins["semanticOrigin"]["model"])) if "semanticOrigin" in ins else key


class Classes:
    """Value classes of one side under a shared table.

    Merge and phi results are opaque ports. Nothing sees through them.
    """

    def __init__(self, graph, table):
        self.graph, self.table = graph, table
        self.of = [None] * len(graph.value)

    def leaf(self, v):
        g = self.graph
        if v in g.const:
            ty, bits = g.const[v]
            # A derived literal still needs the same model on both sides of a context pair.
            kind, i, _ = g.value[v]
            if kind == "instr" and "semanticOrigin" in g.instrs[i]:
                return self.table.get(("const", ty, bits, operation(g, i)))
            return self.table.get(("const", ty, bits))
        kind, a, b = g.value[v]
        if kind == "entry":
            return self.table.get(("entry", a, g.types[v]))
        return None

    def opaque(self, v):
        return self.table.get(("value", self.graph.side, v))

    def operand(self, v):
        c = self.of[v]
        if c is None:
            c = self.leaf(v)
            if c is None:
                c = self.opaque(v)
            self.of[v] = c
        return c

    def key(self, i):
        row = self.graph.operands[i]
        return ("op", operation(self.graph, i), tuple([self.operand(v) for v in row]))

    def write_key(self, v):
        _, i, k = self.graph.value[v]
        w = self.graph.instrs[i]["writes"][k]
        return ("write", w["location"], tuple(w["bitRange"] or ()), w["laneSet"], w["otherwise"],
                tuple(None if x is None else self.operand(x) for x in self.graph.write_info[v]))

    def structural(self, i):
        return self.graph.instrs[i]["valueIdentity"] == "structural"


def visit(graph):
    """Reachable instructions in an order where definitions precede uses."""
    for b in graph.order:
        yield from range(*graph.ranges[b])


def runs(pairs):
    """Compress (old, new) instruction pairs to [old, new, length] runs."""
    result = []
    for o, n in pairs:
        if result and result[-1][0] + result[-1][2] == o and result[-1][1] + result[-1][2] == n:
            result[-1][2] += 1
        else:
            result.append([o, n, 1])
    return result


def number(side):
    """Give every structural result of one side its class."""
    for i in visit(side.graph):
        if side.graph.is_phi[i]:
            continue
        if side.structural(i) and not side.graph.instrs[i]["opKey"] == "const":
            key = side.key(i)
            for k, v in enumerate(side.graph.results[i]):
                side.of[v] = side.table.get((key, k))
        for k in range(len(side.graph.instrs[i]["writes"])):
            v = side.graph.lookup.get(f"{side.graph.instrs[i]['id']}!{k}")
            if v is not None and v in side.graph.write_info:
                side.of[v] = side.table.get(side.write_key(v))


def locate_changes(old, new, contract_hash, line_seeds=None, *, short=hash):
    """Task 1.8. Find matched and unmatched definitions before alignment."""
    table = Interner(short)
    sides = [Classes(g, table) for g in (old, new)]
    for side in sides:
        number(side)
    first = {}
    for i in visit(old):
        for v in old.results[i]:
            first.setdefault(sides[0].operand(v), i)
    pairs, lone = [], []
    hit = set()
    for i in visit(new):
        match = None
        for v in new.results[i]:
            match = first.get(sides[1].operand(v))
        if match is not None:
            pairs.append((match, i))
            hit.add(match)
        elif new.results[i]:
            lone.append(i)
    left = [i for i in visit(old) if old.results[i] and i not in hit]

    def consumers(graph, changed):
        return sorted({u for i in changed for v in graph.results[i] for u, _ in graph.uses[v]} - set(changed))
    return schema.stamp(
        "Seeds/v1", contractHash=contract_hash, graphs=dict(old=old.digest, new=new.digest),
        matched=runs(sorted(pairs, key=lambda p: p[1])),
        unmatched=dict(old=intervals(left), new=intervals(lone)),
        consumers=dict(old=intervals(consumers(old, left)), new=intervals(consumers(new, lone))),
        lines=line_seeds or dict(status="absent", old=0, new=0),
        fallback="whole-function-unknown")



__all__ = ["Classes", "Interner", "inert", "locate_changes", "number", "operation", "runs", "visit"]
