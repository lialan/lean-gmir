"""Close regions at the cuts of one plan.

Closure computes inputs, outputs and frame. It never moves a cut. When a
region cannot close it reports a gap and the planner decides what to do.
"""
from collections import deque
from dataclasses import dataclass, field

from .. import profiles, schema, statement
from ..canon import digest, distinct, intervals, local_id
from ..contract import target_gaps
from ..effects import function_gaps, region_effects
from ..graph.ports import check_order, interfaces, joints_of
from ..graph.gate import check_plan
from ..graph.loopdoc import Membership, loop_records, unaligned_loops
from ..graph.partition import partition
from ..graph.relate import Steps, inert, only_traps, pairs_of, removable, trap_gaps, trap_nodes
from ..relations import frame_of

@dataclass
class Closed:
    regions: list = field(default_factory=list)
    statements: dict = field(default_factory=dict)
    failures: dict = field(default_factory=dict)
    gaps: list = field(default_factory=list)
    loops: list = field(default_factory=list)
    coverage: dict = None


class Names:
    """Shared input identity for context values of both sides."""

    def __init__(self, old, new, pairs, merges, joints):
        self.graphs = old, new
        self.rep = {}
        self.partner = ({}, {})
        for a, b in pairs:
            for v, w in zip(old.results[a], new.results[b]):
                r = self.rep.get((0, v)) or self.rep.get((1, w)) or ("value", v)
                self.rep[0, v] = self.rep[1, w] = r
                self.partner[0].setdefault(r, v)
                self.partner[1].setdefault(r, w)
        self.joints = {("value", v) for v, _ in joints}
        for v, w in [*merges.items(), *joints]:
            self.rep[0, v] = self.rep[1, w] = ("value", v)
            self.partner[0]["value", v], self.partner[1]["value", v] = v, w

    def key(self, s, v):
        g = self.graphs[s]
        if v in g.const:
            return ("lit", *g.const[v])
        kind, a, _ = g.value[v]
        if kind == "entry":
            r = ("entry", a)
            for t, h in enumerate(self.graphs):
                if "entry/" + a in h.lookup:
                    self.partner[t].setdefault(r, h.lookup["entry/" + a])
            return r
        r = self.rep.get((s, v))
        if r is None:
            r = ("alone", s, v)
            self.partner[s][r] = v
        return r


def project(graphs, names, covered, outputs, flipped):
    """Expand outputs through covered nodes and stop at shared inputs.

    `flipped` marks the outputs whose new value must refine the complement of the old one.
    """
    tables = ({}, {})
    types, roots = {}, []

    def ref(s, v):
        g = graphs[s]
        if v in g.const:
            return ("lit", *g.const[v])
        kind, i, k = g.value[v]
        if kind == "instr" and i in covered[s]:
            todo.append((s, i))
            return ("n", i, k)
        r = names.key(s, v)
        w = names.partner[s].get(r)
        if w is not None and w != v and g.producer(w) in covered[s]:
            # An equal context value has a copy here, so use that copy.
            todo.append((s, g.producer(w)))
            return ("n", *g.value[w][1:])
        types[r] = g.types[v]
        return ("in", r)
    todo = []
    for (o, n), flip in zip(outputs, flipped, strict=True):
        a = ref(0, o)
        roots.append((statement.complement(tables[0], a) if flip else a, ref(1, n)))
    while todo:
        s, i = todo.pop()
        if i in tables[s]:
            continue
        tables[s][i] = ()
        ins = graphs[s].instrs[i]
        tables[s][i] = (ins["opKey"], ins["flags"], ins["defs"], [ref(s, v) for v in graphs[s].operands[i]])
    return tables, roots, types


def read_only(graphs, names, covered, outputs, flipped, limit):
    """Add matched pure definitions when one side reads past the other.

    If the sides use different inputs and one input computes from another,
    the definition joins the statement as a copy. Its owner stays the context.
    """
    copies = (set(), set())
    while True:
        tables, roots, types = project(graphs, names, [covered[s] | copies[s] for s in (0, 1)], outputs, flipped)
        used = [{x[1] for row in tables[s].values() for x in row[3] if x[0] == "in"}
                | {r[s][1] for r in roots if r[s][0] == "in"} for s in (0, 1)]
        everything = used[0] | used[1]
        added = False
        for r in sorted(used[0] ^ used[1], key=str):
            path = definition_path(graphs, names, r, everything - {r})
            fresh = path and any(i not in copies[s] for s, i in path)
            if fresh and len(copies[0] | {i for s, i in path if s == 0}) <= limit:
                for s, i in path:
                    copies[s].add(i)
                added = True
                break
        if not added:
            return copies, tables, roots, types


def definition_path(graphs, names, r, others, budget=16):
    """Pure context nodes between input r and another input of the region."""
    start = names.partner[0].get(r)
    if start is None or r[0] != "value" or r in names.joints:
        return None  # Changed code computes a joint, so the context has no copy of it.
    g = graphs[0]
    i = g.producer(start)
    if i is None or g.is_phi[i]:
        return None
    parent, queue = {i: None}, deque([i])
    while queue and len(parent) <= budget:
        i = queue.popleft()
        if g.instrs[i]["valueIdentity"] != "structural" or not only_traps(g.instrs[i]) or g.is_phi[i]:
            continue
        for v in g.operands[i]:
            if v in g.const:
                continue
            if names.key(0, v) in others:
                path = []
                while i is not None:
                    w = names.partner[1].get(names.key(0, g.results[i][0]))
                    if w is None or (j := graphs[1].producer(w)) is None:
                        return None
                    path += [(0, i), (1, j)]
                    i = parent[i]
                return path
            j = g.producer(v)
            if j is not None and j not in parent:
                parent[j] = i
                queue.append(j)
    return None


def side_record(g, profile_digest, covered, copies):
    return dict(graph=g.digest, profile=profile_digest, raw=g.doc["rawDigest"],
                semanticExtensions=profiles.dependencies(g.instrs[i] for i in covered | copies),
                coveredIds=intervals(covered), readOnlyIds=intervals(copies))


def close(plan, old, new, contract, limits):
    """Return regions, their statements and the ownership table."""
    graphs = old, new
    check_plan(plan.doc, old, new)
    result = Closed()
    pairs = pairs_of(plan.context, old, new)
    ports, cut_of = [], {}
    for cut in plan.doc["cuts"]:
        for p in cut["ports"]:
            if cut["kind"] == "dataflow":
                cut_of[p["id"]] = cut["id"]
                ports.append(p)
    order = {}
    for k, p in enumerate(ports):
        # Keep the order in which consumers read the outputs.
        x = p["evidence"][0]
        order[p["id"]] = ((0, old.index[x["old"]], x["index"]) if x["kind"] in ("operand", "write") else
                          (1, 0, k) if x["kind"] in ("edge", "guard", "region") else (2, 0, x["slot"]))
    ports.sort(key=lambda p: order[p["id"]])
    values = [(old.lookup[p["oldRead"]["def"]], new.lookup[p["newRead"]["def"]]) for p in ports]
    joints = [(old.lookup[a], new.lookup[b]) for a, b in sorted(joints_of(plan.doc))]
    parts, dead = partition(old, new, pairs, values, joints)
    merges = {}
    for c in plan.doc["cuts"]:
        if c["kind"] == "control":
            a, b = (g.block_index[c[k][1]] for g, k in ((old, "oldPoint"), (new, "newPoint")))
            for loc, v in old.merges[a].items():
                w = new.merges[b].get(loc)
                if w is not None and old.value[v][:2] == ("merge", a) and new.value[w][:2] == ("merge", b):
                    merges[v] = w
    names = Names(old, new, pairs, merges, joints)
    contract_hash, plan_hash = plan.doc["contractHash"], digest(plan.doc)
    loops = loop_records(old, new, plan.doc, pairs)
    member = Membership(graphs, loops)
    owned = [[None] * len(g.instrs) for g in graphs]
    for part in parts:
        covered = set(part["old"]), set(part["new"])
        rows = [ports[k] for k in part["ports"]]
        outputs = [values[k] for k in part["ports"]]
        copies, tables, roots, types = read_only(graphs, names, covered, outputs, [p["view"] == "not" for p in rows],
                                                  limits["nodes"])
        gaps, constraints = region_effects(graphs, [covered[k] | copies[k] for k in (0, 1)], outputs)
        built = statement.build(tables[0], tables[1], roots, types)
        over = statement.limit_gap(limits, built["dag"])
        inputs = []
        for k, key in enumerate(built["inputs"]):
            bound = [names.partner[s].get(key) for s in (0, 1)]
            inputs.append(dict(slot=k, type=types[key], old=None if bound[0] is None else old.name(bound[0]),
                               new=None if bound[1] is None else new.name(bound[1]),
                               origin="entry" if key[0] == "entry" else "one-sided" if key[0] == "alone" else "context"))
            inputs[-1]["id"] = local_id(inputs[-1])
        outs = [dict(id=p["id"], type=p["type"], old=p["oldRead"]["def"], new=p["newRead"]["def"],
                     slot=built["outputs"][k], uses=p["evidence"]) for k, p in enumerate(rows)]
        frame = frame_of(graphs, [p["evidence"] for p in rows], covered)
        region = schema.stamp(
            "RegionPair/v2", profile=contract["semanticProfile"], direction=contract["direction"],
            contractHash=contract_hash, alignmentHash=plan_hash,
            boundaryIds=list(dict.fromkeys(cut_of[p["id"]] for p in rows)),
            source=side_record(old, contract["profiles"]["old"], covered[0], copies[0]),
            target=side_record(new, contract["profiles"]["new"], covered[1], copies[1]),
            entry=dict(inputs=inputs), exits=[dict(label="fallthrough", condition=None, gaps=[], outputs=outs)],
            frame=frame, effects=dict(mayRead=[], mayWrite=[], mustWrite=[], guardedWrites=[], events=[],
                                      unknowns=[g["name"] for g in gaps]),
            constraints=constraints, control=dict(graphs=dict(old=old.digest, new=new.digest), loops=[]),
            gaps=gaps + ([dict(over, old=None, new=None, blocks="statement")] if over else []))
        region["control"]["loops"] = [loops[k] for k in sorted(member.of(region))]
        region["id"] = local_id(region)
        region.update(coverageRef=None, obligationIds=[])
        result.regions.append(region)
        result.statements[region["id"]] = built
        if over:
            result.failures[region["id"]] = ("UNKNOWN", "verifier-limit", over["limit"])
        elif gaps:
            result.failures[region["id"]] = ("UNSUPPORTED", gaps[0]["name"], None)
        for s in (0, 1):
            for i in covered[s]:
                owned[s][i] = region["id"]
    check_order(joints_of(plan.doc), result.regions)
    result.loops = loops
    own_nodes(result, plan, contract, graphs, pairs, owned, dead)
    return result


def live_roots(g):
    """Values that an edge, a guard or a return reads without an instruction."""
    return ({v for table in g.incoming.values() for v in table.values()} | {c[0] for c in g.conditions if c}
            | {v for rows in g.observed for _, v in rows or ()})


def own_nodes(result, plan, contract, graphs, pairs, owned, dead):
    """Give every node and edge one owner: context, region, deletion or gap."""
    old, new = graphs
    paired = {a for a, _ in pairs}, {b for _, b in pairs}
    deletions, gaps = {}, [dict(g) for g in plan.doc["gaps"]]
    for s, g in enumerate(graphs):
        # Ports are not the only live roots. A value can also be used by
        # an unpaired guard, an edge transfer or an observation.
        discard = {i for i in dead[s] if removable(g.instrs[i], s)}
        roots = live_roots(g) if dead[s] else ()
        pending = [i for i in discard if any(v in roots or any(u not in discard for u, _ in g.uses[v])
                                             for v in g.results[i])]
        while pending:
            i = pending.pop()
            if i in discard:
                discard.remove(i)
                pending.extend(g.producer(v) for v in g.operands[i])
        # A unique choice still needs a simulation step, even with no readers.
        # Keep its gap and node identity for the function composer.
        choices = set()
        for i in dead[s]:
            ins = g.instrs[i]
            effects = ins["effects"] or {}
            if (effects.get("unknowns") == ["nondeterministic-value"] and not ins["writes"]
                    and not any(v for k, v in effects.items() if k != "unknowns")
                    and all(v not in roots and not g.uses[v] for v in g.results[i])):
                choices.add(i)
        for i, ins in enumerate(g.instrs):
            if i in paired[s] or owned[s][i]:
                continue
            if i not in g.reach_instr:
                kind = "unreachable"
            elif ins["opKey"] == "const":
                kind = "constant"
            elif inert(ins):
                kind = "control"
            elif i in discard:
                kind = "dead"
            else:
                name = "may-trap" if (ins["effects"] or {}).get("mayTrap") else "unowned-node"
                if i in choices:
                    name = "nondeterministic-value"
                gaps.append(dict(name=name, old=None if s else ins["id"], new=ins["id"] if s else None,
                                 blocks="coverage", nodes=[s, i]))
                continue
            deletions.setdefault((kind, s), []).append(i)
    steps = Steps(plan.doc, old, new)
    for c in plan.doc["cuts"]:
        if c["kind"] == "control" and c.get("phase", "sync") == "sync":
            steps.pair(steps.block(c, "old"), steps.block(c, "new"))
    gaps += function_gaps(graphs) + trap_gaps(graphs, pairs, steps, trap_nodes(graphs, result.regions))
    gaps += unaligned_loops(old, new, steps) + target_gaps(contract)
    result.gaps = distinct(gaps)
    edges = {}
    for s, (g, name) in enumerate(((old, "oldRoute"), (new, "newRoute"))):
        used = {e for a in plan.doc["arcs"] for e in a[name]["edges"]} | {g.edges[e]["id"] for e in steps.tails(s)}
        edges["old" if s == 0 else "new"] = dict(
            context=sorted(e["id"] for e in g.edges if e["id"] in used),
            gap=sorted(e["id"] for e in g.edges if e["id"] not in used and g.block_index[e["from"]] in g.reachable))
    context, sources = interfaces(graphs, plan.context, result.regions, steps)
    result.coverage = schema.stamp(
        "Coverage/v1", graphs=dict(old=old.digest, new=new.digest), contextBlocks=context, sources=sources,
        phaseSteps=steps.phase_steps,
        regions=[dict(id=r["id"], old=r["source"]["coveredIds"], new=r["target"]["coveredIds"])
                 for r in result.regions],
        deletions=[dict(kind=k, side="new" if s else "old", nodes=intervals(v))
                   for (k, s), v in sorted(deletions.items())],
        edges=edges, gaps=result.gaps,
        status="partial" if result.gaps or any(r["gaps"] for r in result.regions) else "complete")
