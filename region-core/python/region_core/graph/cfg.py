"""Control-flow analysis over integer nodes.

Every traversal uses an explicit worklist. Parallel edges may occur in the
successor lists and do not affect these results.
"""


def postorder(entry, succ):
    seen, order = {entry}, []
    stack = [(entry, iter(succ[entry]))]
    while stack:
        node, targets = stack[-1]
        for t in targets:
            if t not in seen:
                seen.add(t)
                stack.append((t, iter(succ[t])))
                break
        else:
            order.append(node)
            stack.pop()
    return order


def rpo(entry, succ):
    return postorder(entry, succ)[::-1]


def predecessors(succ):
    pred = [[] for _ in succ]
    for u, targets in enumerate(succ):
        for v in targets:
            if u not in pred[v]:
                pred[v].append(u)
    return pred


def dominators(entry, succ):
    """Immediate dominators of nodes reachable from entry (Cooper et al.)."""
    order = rpo(entry, succ)
    number = {b: i for i, b in enumerate(order)}
    pred = predecessors(succ)
    idom = {entry: entry}
    changed = True
    while changed:
        changed = False
        for b in order[1:]:
            new = None
            for p in pred[b]:
                if p not in idom:
                    continue
                if new is None:
                    new = p
                    continue
                a, c = p, new
                while a != c:
                    while number[a] > number[c]:
                        a = idom[a]
                    while number[c] > number[a]:
                        c = idom[c]
                new = a
            if idom.get(b) != new:
                idom[b] = new
                changed = True
    return idom


def dominates(idom, a, b):
    while b != a and idom[b] != b:
        b = idom[b]
    return a == b


def frontiers(entry, succ, idom):
    result = {b: set() for b in idom}
    for b, preds in enumerate(predecessors(succ)):
        preds = [p for p in preds if p in idom]
        if b not in idom or len(preds) < 2:
            continue
        for p in preds:
            while p != idom[b]:
                result[p].add(b)
                if p == idom[p]:
                    break
                p = idom[p]
    return result


def components(entry, succ):
    """Strongly connected components reachable from entry (iterative Tarjan)."""
    index, low, onstack, stack, result = {}, {}, set(), [], []
    work = [(entry, iter(succ[entry]))]
    index[entry] = low[entry] = 0
    stack.append(entry)
    onstack.add(entry)
    while work:
        node, targets = work[-1]
        for t in targets:
            if t not in index:
                index[t] = low[t] = len(index)
                stack.append(t)
                onstack.add(t)
                work.append((t, iter(succ[t])))
                break
            if t in onstack:
                low[node] = min(low[node], index[t])
        else:
            work.pop()
            if work:
                parent = work[-1][0]
                low[parent] = min(low[parent], low[node])
            if low[node] == index[node]:
                part = []
                while True:
                    x = stack.pop()
                    onstack.discard(x)
                    part.append(x)
                    if x == node:
                        break
                result.append(sorted(part))
    return result


def loops(entry, succ, idom=None):
    """Natural loops merged by header, plus the cyclic parts that have none.

    Return (loops, irreducible). A retreating edge whose target does not
    dominate its source makes its component irreducible. Such a component is
    never reported as a natural loop of that target.
    """
    idom = idom or dominators(entry, succ)
    order = {b: i for i, b in enumerate(rpo(entry, succ))}
    pred = predecessors(succ)
    latches, bad = {}, set()
    for u in order:
        for v in dict.fromkeys(succ[u]):
            if dominates(idom, v, u):
                latches.setdefault(v, []).append(u)
            elif order[v] <= order[u]:
                bad.add((u, v))
    found = []
    for header in sorted(latches, key=order.get):
        body, todo = {header}, list(latches[header])
        while todo:
            b = todo.pop()
            if b not in body:
                body.add(b)
                todo.extend(p for p in pred[b] if p in idom)
        found.append(dict(header=header, latches=sorted(latches[header]), blocks=sorted(body),
                          entries=sorted(p for p in pred[header] if p not in body and p in idom),
                          exits=sorted({(u, v) for u in body for v in succ[u] if v not in body})))
    where = {b: i for i, part in enumerate(components(entry, succ)) for b in part}
    parts = components(entry, succ)
    irreducible = [parts[i] for i in sorted({where[u] for u, v in bad if where[u] == where[v]})]
    return found, irreducible
