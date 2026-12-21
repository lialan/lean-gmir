"""Match values forward and synchronize after a change.

A port pair found here is an assumption. Samples may rank or veto a pair.
They never accept one.
"""
from collections import Counter
import heapq

from ..exec import common
from ..graph.model import write_form
from ..keys import Classes, Interner, inert, number, operation, visit


class Samples:
    """Optional data provider: values at fixed inputs, by DefId."""

    def __init__(self, providers):
        self.banks = [p for p in providers or ()]
        self.vetoes = []

    def agree(self, old, o, new, n):
        """Return True, False or None when no bank covers the pair."""
        answer = None
        for bank in self.banks:
            a, b = bank["old"].get(old.name(o)), bank["new"].get(new.name(n))
            if a is None or b is None or not (rows := common(a, b)):
                continue
            for k, x, y in rows:
                if x != "poison" and x != y:
                    self.vetoes.append(dict(old=old.name(o), new=new.name(n), source=bank["source"],
                                            sample=k, oldValue=str(x), newValue=str(y)))
                    return False
            answer = True
        return answer


def pair_phis(old, new, left, right, control, alternative):
    """Pair phis of matched blocks by type, then by known incoming classes."""
    ambiguous = []
    heads = []
    position = {b: k for k, b in enumerate(new.order)}
    for a, b in sorted(control["pairs"].items(), key=lambda p: position[p[1]]):
        rows = [r for r in control["routes"] if r["end"] == (a, b)]
        heads.append((b, a, rows))
    pairs = {}
    for b, a, rows in heads:
        mine = [v for v in old.phis[a]] + sorted(v for v in old.merges[a].values() if old.value[v][:2] == ("merge", a))
        theirs = [v for v in new.phis[b]] + sorted(v for v in new.merges[b].values() if new.value[v][:2] == ("merge", b))
        yield b, (mine, theirs, rows, pairs, ambiguous, alternative)


def choose_phis(old, new, left, right, work):
    mine, theirs, rows, pairs, ambiguous, alternative = work
    free = list(mine)
    for n in theirs:
        scored = []
        for rank, o in enumerate(free):
            if old.types[o] != new.types[n] or old.value[o][0] != new.value[n][0]:
                continue
            good = bad = 0
            for r in rows:
                x, y = old.incoming[o].get(r["old"][-1]), new.incoming[n].get(r["new"][-1])
                if x is None or y is None or left.of[x] is None or right.of[y] is None:
                    # An undefined class means a value after this block.
                    continue
                if left.operand(x) == right.operand(y):
                    good += 1
                else:
                    bad += 1
            scored.append((bad - good, rank, o))
        if not scored:
            continue
        scored.sort()
        tied = [s for s in scored if s[0] == scored[0][0]]
        pick = 0
        if len(tied) > 1:
            ambiguous.append(("phi", n, [s[2] for s in tied]))
            if alternative == len(ambiguous):
                pick = 1
        o = scored[pick][2]
        free.remove(o)
        pairs[n] = o
        right.of[n] = left.operand(o)


def match(old, new, control, *, providers=None, alternative=0, short=hash, strict=False):
    """Return instruction pairs, phi pairs, synchronized ports and statistics.

    `strict` drops each pair that a sample vetoes. Otherwise such a pair only
    ranks last, because a later consumer can hide the difference.
    """
    table = Interner(short)
    left, right = Classes(old, table), Classes(new, table)
    samples = Samples(providers)
    stats = dict(visitedNodes=0, visitedEdges=0, candidateExpansions=0)
    # Phi ports and entry values get a class before ordinary definitions.
    for v in range(len(old.value)):
        c = left.leaf(v)
        if c is not None:
            left.of[v] = c
    for v in range(len(new.value)):
        c = right.leaf(v)
        if c is not None:
            right.of[v] = c
    number(left)
    by_class = {}
    for i in visit(old):
        stats["visitedNodes"] += 1
        stats["visitedEdges"] += len(old.operands[i])
        if old.instrs[i]["opKey"] == "const":
            left.operand(old.results[i][0])
        for v in old.results[i]:
            by_class.setdefault(left.operand(v), []).append(v)
    owned = {left.of[v] for v in range(len(old.value)) if old.value[v][0] == "entry"}
    matched, taken = {}, {}
    uniques = {}
    for i in visit(old):
        if old.instrs[i]["valueIdentity"] == "unique" and not old.is_phi[i] and not inert(old.instrs[i]):
            uniques.setdefault(old.home[i], {}).setdefault(operation(old, i), []).append(i)
    block_of = {}
    for a, b in control["pairs"].items():
        for block in control["newChain"][b]:
            block_of[block] = control["oldChain"][a]
    place = {i: k for k, i in enumerate(visit(new))}
    phi_work = dict(pair_phis(old, new, left, right, control, alternative))
    phi_pairs, ambiguous = {}, []

    def claim(i, o):
        matched[i] = o
        taken.setdefault(o, i)
        for v, w in zip(new.results[i], old.results[o], strict=True):
            right.of[v] = left.operand(w)
            owned.add(right.of[v])

    def settle(i):
        """Recompute one new instruction. Return True on a fresh match."""
        stats["visitedNodes"] += 1
        if right.structural(i):
            if not new.results[i]:
                return False
            if new.instrs[i]["opKey"] == "const":
                c = right.operand(new.results[i][0])
            else:
                c = table.get((right.key(i), 0), create=False)
            rows = by_class.get(c)
            if not rows:
                return False
            target = next((old.value[v][1] for v in rows if old.value[v][1] not in taken), old.value[rows[0]][1])
            claim(i, target)
            return True
        # Unique definitions pair one to one by position, never by content.
        blocks = block_of.get(new.home[i], ())
        key = [right.operand(v) for v in new.operands[i]]
        for b in blocks:
            for o in uniques.get(b, {}).get(operation(new, i), ()):
                if o in taken or old.instrs[o]["effects"] != new.instrs[i]["effects"]:
                    continue
                if [left.operand(v) for v in old.operands[o]] == key and [
                        write_form(w) for w in old.instrs[o]["writes"]] == [
                        write_form(w) for w in new.instrs[i]["writes"]]:
                    claim(i, o)
                    return True
                return False
        return False

    pending, forced = [], False
    for b in new.order:
        if b in phi_work:
            choose_phis(old, new, left, right, phi_work[b])
            phi_pairs, ambiguous = phi_work[b][3], phi_work[b][4]
        for i in range(*new.ranges[b]):
            if new.is_phi[i] or inert(new.instrs[i]):
                continue
            stats["visitedEdges"] += len(new.operands[i])
            if not settle(i) and new.operands[i]:
                pending.append((place[i], i))
    for v in range(len(new.value)):
        if new.value[v][0] == "write" and right.of[v] is None:
            right.of[v] = table.get(right.write_key(v))

    # Synchronize: assume a pair, then keep matching consumers forward.
    buckets, indexes = {}, {}
    for i in visit(old):
        if old.operands[i] and left.structural(i):
            buckets.setdefault(operation(old, i), []).append(i)
    totals = Counter(operation(new, i) for i in visit(new) if new.operands[i])
    old_classes = {c for c in left.of if c is not None}
    ports, queued = {}, {i for _, i in pending}
    heapq.heapify(pending)
    while pending:
        _, i = heapq.heappop(pending)
        queued.discard(i)
        if i in matched:
            continue
        if settle(i):
            hit = True
        else:
            hit = False
            key = [right.operand(v) for v in new.operands[i]]
            mask = tuple(k for k, c in enumerate(key) if c not in owned and c not in old_classes)
            if mask and right.structural(i):
                op = operation(new, i)
                if (op, mask) not in indexes:
                    table_for = indexes[op, mask] = {}
                    for o in buckets.get(op, ()):
                        rest = tuple(left.operand(v) for k, v in enumerate(old.operands[o]) if k not in mask)
                        table_for.setdefault(rest, []).append(o)
                rows = indexes[op, mask].get(tuple(c for k, c in enumerate(key) if k not in mask), [])
                while rows and rows[0] in taken:
                    rows.pop(0)
                options = []
                # With no settled operand, only a unique consumer or matching
                # samples give evidence for a pair.
                bare = len(mask) == len(key) > 1
                alone = len(buckets.get(op, ())) == 1 == totals[op]
                for o in rows[:8]:
                    stats["candidateExpansions"] += 1
                    if o in taken:
                        continue
                    both = [(old.operands[o][k], new.operands[i][k]) for k in mask]
                    forward = dict((n, x) for x, n in both)
                    if any(left.operand(x) in owned or old.types[x] != new.types[n] or forward[n] != x
                           for x, n in both):
                        continue
                    seen = [samples.agree(old, x, new, n) for x, n in both]
                    if bare and not alone and not all(seen):
                        continue
                    if any(x in old.const and n in new.const or x in old.const and old.value[x][0] != "instr"
                           or n in new.const and new.value[n][0] != "instr" for x, n in both):
                        # Two different literals are never one value. An
                        # immediate is part of its operation, not a port.
                        continue
                    if strict and False in seen:
                        continue
                    options.append((seen.count(False), len(options), both))
                    if False not in seen:
                        break
                if options:
                    options.sort(key=lambda x: x[:2])
                    if len(options) > 1 and not samples.banks:
                        ambiguous.append(("port", i, len(options)))
                    forced = forced or options[0][0] > 0
                    for x, n in options[0][2]:
                        ports[n] = x
                        right.of[n] = left.operand(x)
                        owned.add(right.of[n])
                        for u, _ in new.uses[n]:
                            if u not in queued and u not in matched and not new.is_phi[u] and new.operands[u]:
                                heapq.heappush(pending, (place[u], u))
                                queued.add(u)
                    hit = settle(i)
        if hit:
            for v in new.results[i]:
                for u, _ in new.uses[v]:
                    if u not in queued and u not in matched and not new.is_phi[u] and new.operands[u]:
                        heapq.heappush(pending, (place[u], u))
                        queued.add(u)
    # Several equal old definitions may map to one new definition.
    holder = {}
    for i, o in matched.items():
        if new.results[i]:
            holder.setdefault(left.of[old.results[o][0]], i)
    extra = [(i, holder[left.of[old.results[i][0]]]) for i in visit(old)
             if i not in taken and old.results[i] and left.structural(i) and not old.is_phi[i]
             and left.of[old.results[i][0]] in holder]
    return dict(instructions=matched, extra=extra, phis=phi_pairs, ports=ports, ambiguous=ambiguous,
                vetoes=samples.vetoes, stats=stats, forced=forced)
