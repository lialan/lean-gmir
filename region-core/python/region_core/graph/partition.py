"""Group unmatched definitions into regions. This is the only grouping rule.

Two unmatched definitions are adjacent when one uses the other, or when they
form an output port pair. A literal never joins two regions. Inside a region
there is no cut, except at the values that the plan names in a port for another
region (`joints`).
"""


class Groups:
    def __init__(self):
        self.parent = {}

    def find(self, x):
        self.parent.setdefault(x, x)
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.parent[max(a, b)] = min(a, b)


def unmatched(graph, paired):
    """Reachable value definitions outside the context, without literals."""
    return {i for i in graph.reach_instr if i not in paired and graph.results[i]
            and not graph.is_phi[i] and graph.instrs[i]["opKey"] != "const"}


def partition(old, new, pairs, ports, joints=()):
    """Return regions and the dead definitions of both sides.

    `ports` lists (old value, new value). A port pair between two context
    values still forms a region with no operation. `joints` lists the ports
    whose readers are regions: a reader takes such a value as an input.
    """
    graphs = old, new
    ends = {o for o, _ in joints}, {n for _, n in joints}
    lone = (unmatched(old, {a for a, _ in pairs}), unmatched(new, {b for _, b in pairs}))
    live = (set(), set())
    for p in ports:
        for s, g in enumerate(graphs):
            todo = [g.producer(p[s])]
            while todo:
                i = todo.pop()
                if i in lone[s] and i not in live[s]:
                    live[s].add(i)
                    todo.extend(g.producer(v) for v in g.operands[i] if v not in ends[s])
    groups = Groups()
    for s, g in enumerate(graphs):
        for i in live[s]:
            groups.find((s, i))
            for v in g.operands[i]:
                if v not in ends[s] and (j := g.producer(v)) in live[s]:
                    groups.join((s, i), (s, j))
    for k, p in enumerate(ports):
        for s, g in enumerate(graphs):
            if (i := g.producer(p[s])) in live[s]:
                groups.join((2, k), (s, i))
        groups.find((2, k))
    table = {}
    for x in sorted(groups.parent):
        table.setdefault(groups.find(x), ([], [], []))[x[0]].append(x[1])
    regions = [dict(old=o, new=n, ports=p) for o, n, p in table.values()]
    regions.sort(key=lambda r: (r["ports"], r["old"], r["new"]))
    return regions, tuple(sorted(lone[s] - live[s]) for s in (0, 1))
