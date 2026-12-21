"""Pair control positions of two graphs without equating their block lists.

Straight chains count as one block and empty jump blocks count as part of an
edge. The result is a proposal. Guards stay as open obligations.
"""
from collections import Counter

from ..keys import inert


class Shape:
    """One side with chains merged and empty blocks folded into paths."""

    def __init__(self, graph):
        self.graph = graph
        self.chain, self.out = {}, {}
        self.loop_heads = {x["header"] for x in graph.loops}
        self.depth = Counter(b for x in graph.loops for b in x["blocks"])
        todo = [graph.entry]
        while todo:
            head = todo.pop()
            if head in self.chain:
                continue
            self.chain[head] = blocks = [head]
            while (nxt := self.follow(blocks[-1])) is not None and nxt not in blocks:
                blocks.append(nxt)
            self.out[head] = [self.path(e) for e in graph.out[blocks[-1]]]
            todo.extend(t for _, t in self.out[head] if t is not None)

    def into(self, b):
        return [e for e in self.graph.into[b] if self.graph.source(e) in self.graph.reachable]

    def follow(self, b):
        g = self.graph
        if len(g.out[b]) != 1 or g.conditions[g.out[b][0]] or (t := g.target(g.out[b][0])) is None:
            return None
        return t if t != g.entry and len(self.into(t)) == 1 and not g.phis[t] and not self.trivial(t) else None

    def trivial(self, b):
        g = self.graph
        return (b != g.entry and len(g.out[b]) == 1 and not g.conditions[g.out[b][0]] and g.target(g.out[b][0]) not in (None, b)
                and not g.phis[b] and not any(g.value[v][:2] == ("merge", b) for v in g.merges[b].values())
                and all(inert(g.instrs[i]) for i in range(*g.ranges[b])))

    def path(self, e):
        path, t, seen = [e], self.graph.target(e), set()
        while t is not None and self.trivial(t) and t not in seen:
            seen.add(t)
            path.append(self.graph.out[t][0])
            t = self.graph.target(path[-1])
        return path, t

    def signature(self, b):
        g = self.graph
        ops = Counter(g.instrs[i]["opKey"] for x in self.chain[b] for i in range(*g.ranges[x])
                      if not inert(g.instrs[i]))
        return dict(exits=sum(g.block_index[x["block"]] in self.chain[b] for x in g.exits),
                    header=b in self.loop_heads, depth=self.depth[b], phis=len(g.phis[b]),
                    ways=len(self.out[b])), ops


def similarity(a, b):
    (p, x), (q, y) = a, b
    return 4 * sum(p[k] == q[k] for k in p) + sum((x & y).values()) - sum(((x - y) + (y - x)).values())


def branch(shape, head):
    """Two-way branch as (condition, {taken: path}), or None."""
    out = shape.out[head]
    conds = [shape.graph.conditions[p[0]] for p, _ in out]
    if len(out) != 2 or None in conds or conds[0][0] != conds[1][0] or conds[0][1] == conds[1][1]:
        return None
    return conds[0][0], {c[1]: row for c, row in zip(conds, out, strict=True)}


def exchanged(x, y):
    """The positions say that the two branches have the same two targets in the opposite order.

    A pass that inverts a condition keeps the block list, so this is a good guess and not more.
    """
    old, new = ([row[w][1] for w in (True, False)] for row in (x, y))
    return old[0] != old[1] and old == new[::-1]


def lockstep(old, new, flips, layout=False):
    """Walk both shapes from entry. Report conflicts instead of guessing.

    `flips` are branches whose first guess is reversed. `layout` lets the positions of the blocks decide
    where the contents of the successors do not. The result has all reversed branches in `flips`.
    """
    flips = set(flips)
    pairs, routes, gaps, open_choices = {}, [], [], []
    back = {}
    todo = [(old.graph.entry, new.graph.entry)]
    while todo:
        a, b = todo.pop(0)
        if a in pairs or b in back:
            if pairs.get(a) != b:
                gaps.append(("route-mismatch", a, b))
            continue
        pairs[a], back[b] = b, a
        rows = []
        x, y = branch(old, a), branch(new, b)
        if x and y:
            scores = []
            for flip in (False, True):
                scores.append(sum(similarity(old.signature(x[1][w][1]), new.signature(y[1][w ^ flip][1]))
                                  for w in (True, False)
                                  if x[1][w][1] is not None and y[1][w ^ flip][1] is not None))
            flip = scores[1] > scores[0]
            if scores[0] == scores[1]:
                open_choices.append(a)
                if layout and exchanged(x[1], y[1]):
                    flips.add(a)
            if a in flips:
                flip = not flip
            for w in (True, False):
                rows.append((x[1][w], y[1][w ^ flip], dict(old=x[0], new=y[0], view="not" if flip else "same",
                                                         when=w)))
        elif len(old.out[a]) == len(new.out[b]):
            plain = all(old.graph.conditions[p[0]] is None for p, _ in old.out[a]) and all(
                new.graph.conditions[p[0]] is None for p, _ in new.out[b])
            if not plain or len(old.out[a]) > 1:
                gaps.append(("unresolved-guard", a, b))
            rows = [(p, q, None) for p, q in zip(old.out[a], new.out[b], strict=True)]
        else:
            gaps.append(("route-mismatch", a, b))
        for (p, s), (q, t), guard in rows:
            routes.append(dict(start=(a, b), old=p, new=q, end=(s, t), guard=guard))
            if s is None or t is None:
                gaps.append(("unknown-target", a, b))
            else:
                todo.append((s, t))
    for side, seen, name in ((old, pairs, "old"), (new, back, "new")):
        for b in side.chain:
            if b not in seen:
                gaps.append(("unpaired-block", b if name == "old" else None, b if name == "new" else None))
    return dict(pairs=pairs, routes=routes, gaps=gaps, choices=open_choices, flips=sorted(flips))


def candidates(old, new, limit):
    """Yield control proposals, best first, and whether the list was cut."""
    shapes = Shape(old), Shape(new)
    base = lockstep(*shapes, frozenset())
    found = [base]
    todo = [frozenset([b]) for b in base["choices"]]
    if len(todo) > 1:
        # Several branches can change together. One reversed branch at a time does not find that.
        together = frozenset(lockstep(*shapes, frozenset(), layout=True)["flips"])
        if len(together) > 1:
            todo.insert(0, together)
    if base["gaps"]:
        todo += [frozenset([a]) for a in base["pairs"] if branch(shapes[0], a) and a not in base["choices"]]
    truncated = False
    for flips in todo:
        if len(found) >= limit:
            truncated = True
            break
        found.append(lockstep(*shapes, flips))
    found.sort(key=lambda m: len(m["gaps"]))
    return shapes, found, truncated
