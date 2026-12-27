"""Build AlignmentPlan/v1 and the context node map from a proposal."""
from collections import deque
from dataclasses import dataclass, field

from .. import schema
from ..canon import canonical, distinct, intervals, local_id, require
from ..graph.gate import inspect_plan, uncovered
from ..graph.model import write_form
from ..graph.partition import Groups, partition
from ..graph.relate import Correspondence, Steps, inert
from ..keys import runs


@dataclass
class Plan:
    """The document, the context node map and search statistics."""
    doc: dict
    context: list
    stats: dict = field(default_factory=dict)


def positional(old, new, control, pairs):
    """Pair terminators and writes to fixed locations by order in a block."""
    used_old, used_new = {a for a, _ in pairs}, {b for _, b in pairs}
    result = []
    for a, b in control["pairs"].items():
        rows = []
        for g, blocks, used in ((old, control["oldChain"][a], used_old), (new, control["newChain"][b], used_new)):
            table = {}
            for x in blocks:
                for i in range(*g.ranges[x]):
                    ins = g.instrs[i]
                    if i not in used and not ins["defs"] and ins["valueIdentity"] == "structural":
                        key = (ins["opKey"], tuple(ins["flags"]), canonical([write_form(w) for w in ins["writes"]]),
                               tuple(r["type"] for r in ins["reads"]))
                        table.setdefault(key, []).append(i)
            rows.append(table)
        for key, left in rows[0].items():
            result.extend(zip(left, rows[1].get(key, ())))
    return result


def control_cuts(old, new, shapes, control):
    """Cuts at entry, joins, loop headers and exits. Trees between them are arcs."""
    incoming = {}
    for r in control["routes"]:
        if None not in r["end"]:
            incoming[r["end"]] = incoming.get(r["end"], 0) + 1
    exits = [{g.block_index[x["block"]] for x in g.exits} for g in (old, new)]
    entry = (old.entry, new.entry)
    cuts, table = [], {}
    for a, b in control["pairs"].items():
        role = ("entry" if (a, b) == entry else "header" if a in shapes[0].loop_heads else
                "join" if incoming.get((a, b), 0) > 1 else
                "exit" if exits[0] & set(control["oldChain"][a]) else None)
        if role is None:
            continue
        cut = dict(kind="control", oldPoint=old.point(a, old.head(a)), newPoint=new.point(b, new.head(b)),
                   phase="sync", role=role, ports=[])
        cut["id"] = local_id(cut)
        table[a, b] = cut["id"]
        cuts.append(cut)
    return cuts, table


def arcs_of(old, new, control, table):
    leaving = {}
    for r in control["routes"]:
        leaving.setdefault(r["start"], []).append(r)

    def inner(g, chain):
        return [g.out[b][0] for b in chain[:-1]]
    arcs = []
    for start, name in table.items():
        todo = [(start, [], [], [], [], [])]
        while todo:
            here, left, right, p, q, guards = todo.pop()
            for r in leaving.get(here, []):
                if None in r["end"] or control["pairs"].get(r["end"][0]) != r["end"][1]:
                    continue
                x = inner(old, control["oldChain"][here[0]]) + r["old"]
                y = inner(new, control["newChain"][here[1]]) + r["new"]
                guard = []
                conds = [[g.edges[e] for e in path if g.edges[e]["condition"]] for g, path in ((old, x), (new, y))]
                if len(conds[0]) == len(conds[1]) == 1:
                    (e,), (f,) = conds
                    guard = [dict(old=e["id"], new=f["id"],
                                  view="same" if e["condition"]["when"] == f["condition"]["when"] else "not")]
                state = (r["end"], left + x, right + y, p + [len(x)], q + [len(y)], guards + guard)
                if r["end"] not in table:
                    todo.append(state)
                    continue
                route = [dict(edges=[g.edges[e]["id"] for e in edges], steps=steps) for g, edges, steps in
                         ((old, state[1], state[3]), (new, state[2], state[4]))]
                events = [[g.instrs[i]["id"] for b in dict.fromkeys(
                    [here_b, *(g.source(e) for e in edges)]) for i in range(*g.ranges[b])
                    if g.instrs[i]["effects"] and g.instrs[i]["effects"]["events"]]
                    for g, here_b, edges in ((old, start[0], state[1]), (new, start[1], state[2]))]
                arc = {"from": name, "to": table[r["end"]], "oldRoute": route[0], "newRoute": route[1],
                       "guardRefs": state[5], "eventRefs": dict(old=events[0], new=events[1])}
                arc["id"] = local_id(arc)
                arcs.append(arc)
    return arcs


def context_blocks(old, new, pairs, ports):
    """Compress paired nodes. Each node belongs to exactly one block."""
    groups = Groups()
    for a, b in pairs:
        groups.join((0, a), (1, b))
    parts = {}
    for p in pairs:
        parts.setdefault(groups.find((0, p[0])), []).append(p)
    single = sorted((rows[0] for rows in parts.values() if len(rows) == 1), key=lambda p: (p[1], p[0]))
    blocks = [dict(oldNodes=[[o, o + size]], newNodes=[[n, n + size]], map="parallel") for o, n, size in runs(single)]
    for rows in sorted(sorted(r) for r in parts.values() if len(r) > 1):
        # Equal definitions of one side share their partners.
        blocks.append(dict(oldNodes=intervals({a for a, _ in rows}), newNodes=intervals({b for _, b in rows}),
                           map=[list(p) for p in rows]))
    for block in blocks:
        block["id"] = local_id(dict(block, side="context"))
        block["inPorts"], block["outPorts"] = [], []
    where = {}
    for k, block in enumerate(blocks):
        for s, key in enumerate(("oldNodes", "newNodes")):
            for lo, hi in block[key]:
                where.update(((s, i), k) for i in range(lo, hi))
    for port in ports:
        for x in port["evidence"]:
            if x["kind"] == "operand":
                blocks[where[0, old.index[x["old"]]]]["inPorts"].append(port["id"])
        for s, (g, key) in enumerate(((old, "oldRead"), (new, "newRead"))):
            i = g.producer(g.lookup[port[key]["def"]])
            if (s, i) in where:
                blocks[where[s, i]]["outPorts"].append(port["id"])
    for block in blocks:
        block["inPorts"], block["outPorts"] = (list(dict.fromkeys(block[k])) for k in ("inPorts", "outPorts"))
    return blocks


def list_ports(old, new, pairs, steps, joints):
    """Each demand that the node map does not settle becomes a port. So does each joint of two regions."""
    relation = Correspondence(old, new, pairs)
    merges = relation.merges(steps)
    table = {}
    for o, n, evidence, view in relation.demands(steps):
        if view == "same" and relation.same(o, n, merges):
            continue
        table.setdefault((o, n, view), []).append(evidence)
    for a, b in sorted(joints):
        table.setdefault((old.lookup[a], new.lookup[b], "same"), []).append(dict(kind="region", old=a, new=b))
    ports = []
    for (o, n, view), evidence in table.items():
        ty = old.types[o]
        require(ty == new.types[n], "port types differ")
        port = dict(type=ty, oldRead=dict({"def": old.name(o)}), newRead=dict({"def": new.name(n)}), view=view)
        port["id"] = local_id(port)
        port["evidence"] = evidence
        ports.append((o, n, port))
    return ports


def dataflow_cuts(old, new, pairs, ports, joints):
    regions, _ = partition(old, new, pairs, [(o, n) for o, n, _ in ports],
                           [(old.lookup[a], new.lookup[b]) for a, b in joints])
    cuts = []

    def anchor(g, values):
        """First point that every listed definition dominates, if one exists."""
        best = (g.entry, g.head(g.entry))
        for v in values:
            kind, a, _ = g.value[v]
            if kind not in ("instr", "write", "merge"):
                continue
            b = g.home_of(v)
            k = g.head(b) if kind == "merge" or g.is_phi[a] else a - g.ranges[b][0] + 1
            if b == best[0]:
                best = (b, max(k, best[1]))
            elif _dominates(g, best[0], b):
                best = (b, k)
            elif not _dominates(g, b, best[0]):
                return None
        return g.point(*best)
    for r in regions:
        rows = [ports[k] for k in r["ports"]]
        groups = [rows]
        if None in (anchor(old, [x[0] for x in rows]), anchor(new, [x[1] for x in rows])):
            groups = [[x] for x in rows]
        for group in groups:
            cut = dict(kind="dataflow", anchorOld=anchor(old, [x[0] for x in group]),
                       anchorNew=anchor(new, [x[1] for x in group]), ports=[x[2] for x in group])
            cut["id"] = local_id(dict(cut, ports=[x[2]["id"] for x in group]))
            cuts.append(cut)
    return cuts


def _dominates(g, a, b):
    from ..graph.cfg import dominates
    return dominates(g.idom, a, b)


def finish(old, new, contract_hash, pairs, cuts, arcs, gaps, extra, joints=()):
    """Assemble the document from a node map and aligned control steps.

    `joints` names the value pairs at which a changed region ends and another one starts.
    """
    steps = Steps(dict(cuts=cuts, arcs=arcs), old, new)
    entry = next((c for c in cuts if c["role"] == "entry"), None)
    if entry:
        steps.pair(old.entry, new.entry)

    ports = list_ports(old, new, pairs, steps, joints)
    docs = [p for _, _, p in ports]
    gaps = list(gaps) + steps.gaps
    for side, block in steps.complete():
        gaps.append(dict(name="uncovered-route", old=block if side == "old" else None,
                         new=block if side == "new" else None, blocks="coverage"))
    gaps = distinct(gaps)
    cuts = [c for c in cuts if c["kind"] == "control"] + dataflow_cuts(old, new, pairs, ports, joints)
    leaving = {}
    for a in arcs:
        leaving.setdefault(a["from"], []).append(a)
    doc = schema.stamp(
        "AlignmentPlan/v1", graphs=dict(old=old.digest, new=new.digest), contractHash=contract_hash,
        cuts=cuts, arcs=arcs,
        pairCoverage=[dict(cut=c["id"], arcRefs=[a["id"] for a in leaving.get(c["id"], ())],
                           excludedPairs=excluded_pairs(old, new, leaving.get(c["id"], ())))
                      for c in cuts if c["kind"] == "control"],
        coverage="partial" if gaps else "complete", gaps=gaps, **extra)
    # The gate has its own view of coverage. Name every block it finds open.
    for side, blocks in zip(("old", "new"), uncovered(dict(doc, id=""), old, new)):
        doc["gaps"] += [dict(name="uncovered-route", old=b if side == "old" else None, new=b if side == "new" else None,
                             blocks="coverage") for b in blocks]
    doc["gaps"] = distinct(doc["gaps"])
    doc["coverage"] = "partial" if doc["gaps"] else "complete"
    doc["id"] = local_id(doc)
    return doc, context_blocks(old, new, pairs, docs)


def build(old, new, contract_hash, shapes, control, found, *, alternatives, truncated):
    pairs = list(dict.fromkeys([*((o, i) for i, o in found["instructions"].items()), *found["extra"],
                                *((old.value[o][1], new.value[n][1]) for n, o in found["phis"].items()
                                  if old.value[o][0] == "instr")]))
    pairs += positional(old, new, control, pairs)
    cuts, table = control_cuts(old, new, shapes, control)
    arcs = arcs_of(old, new, control, table)
    gaps = [dict(name=name, old=None if a is None else old.blocks[a], new=None if b is None else new.blocks[b],
                 blocks="coverage") for name, a, b in control["gaps"]]
    pairs.sort(key=lambda p: (p[1], p[0]))
    paired = {a for a, _ in pairs}, {b for _, b in pairs}
    for s, g in enumerate((old, new)):
        for i in sorted(g.reach_instr):
            ins = g.instrs[i]
            if i in paired[s] or inert(ins):
                continue
            name = "unpaired-phi" if g.is_phi[i] else None if ins["defs"] else (
                "unpaired-event" if ins["effects"] else "unpaired-write")
            if name:
                gaps.append(dict(name=name, old=None if s else ins["id"], new=ins["id"] if s else None,
                                 blocks="coverage"))
    doc, context = finish(old, new, contract_hash, pairs, cuts, arcs, gaps,
                          dict(alternatives=alternatives, truncated=truncated, parent=None, expansions=[]))
    return Plan(doc, context, found["stats"])


def excluded_pairs(old, new, arcs):
    """Outcome pairs that no arc takes, each with the guard that forbids it."""
    def condition(g, x):
        return g.edges[g.edge_index[x]]["condition"]

    def guard(g, part):
        return next((x for x in part if condition(g, x)), None)

    def steps(arc):
        parts = []
        for name in ("oldRoute", "newRoute"):
            edges, at = arc[name]["edges"], 0
            parts.append([])
            for n in arc[name]["steps"]:
                parts[-1].append(tuple(edges[at:at + n]))
                at += n
        return list(zip(*parts))
    rows, todo = [], deque([([], [steps(a) for a in arcs])])
    if any(() in pair for route in todo[0][1] for pair in route):
        return rows
    while todo:
        done, routes = todo.popleft()
        table = {}
        for r in routes:
            if len(r) > len(done):
                table.setdefault(r[len(done)], []).append(r)
        todo.extend((done + [pair], rest) for pair, rest in table.items())
        mates, targets = {}, {}
        for p, q in table:
            mates.setdefault(p, q)
            targets[q] = guard(new, q)
        for p, first in mates.items():
            a, mate = guard(old, p), targets[first]
            if not (a and mate):
                continue
            view = "same" if condition(old, a)["when"] == condition(new, mate)["when"] else "not"
            for q, b in targets.items():
                if (p, q) in table or not b:
                    continue
                rows.append(dict(oldPrefix=[e for x, _ in done for e in x] + list(p),
                                 newPrefix=[e for _, y in done for e in y] + list(q),
                                 obligationId=local_id(dict(old=a, new=mate, view=view))))
    return rows


def validate(doc, old, new):
    """Pass the gate that the checker also uses, and return the stalled sides.

    Accept plans written by hand, including one-sided steps and `stopHit`.
    Closure and the checker also reject the open blocks of a stalled side.
    """
    return inspect_plan(doc, old, new).stalls
