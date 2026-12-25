"""Check that each certificate talks about the code it is attached to.

This module performs no search. It imports no aligner, discovery, planner,
closure or extraction code. Every failure names the field it rejects.
"""
from .. import profiles, statement
from ..canon import RegionError, canonical, expand
from ..contract import target_gaps
from ..effects import function_gaps, region_effects
from ..graph.ports import check_order, interfaces, joints_of
from ..graph.gate import check_plan
from ..graph.loopdoc import Membership, loop_records, unaligned_loops
from ..graph.partition import Groups
from ..graph.relate import Correspondence, Steps, inert, pairs_of, removable, trap_gaps, trap_nodes
from ..relations import frame_of
from .audit import Audit


class BindingError(RegionError):
    pass


def demand(ok, name, detail=""):
    if not ok:
        raise BindingError(name + (": " + detail if detail else ""))


def guarded(f):
    """Report malformed evidence as a rejected field, never as a crash."""
    def run(*args, **kwargs):
        try:
            return f(*args, **kwargs)
        except BindingError:
            raise
        except RegionError as exc:
            raise BindingError(str(exc)) from exc
        except (KeyError, IndexError, TypeError, AttributeError, ValueError, RecursionError) as exc:
            raise BindingError(f"malformed evidence: {exc!r}") from exc
    return run


@guarded
def check_function(old, new, contract, plan, coverage, regions):
    """Check the node map, the port list and the ownership of every node.

    After this check, each value that unchanged code reads is either equal
    by construction or an output of some region. Return the open gaps.
    """
    graphs = old, new
    for g, side in zip(graphs, ("old", "new")):
        demand(contract["graphs"][side] == g.digest, "contract.graphs." + side)
        demand(plan["graphs"][side] == g.digest, "alignment.graphs." + side)
        demand(coverage["graphs"][side] == g.digest, "coverage.graphs." + side)
    product = check_plan(plan, old, new)
    context = pairs_of(coverage["contextBlocks"], old, new)
    relation = Correspondence(old, new, context)
    relation.check_nodes()
    steps = Steps(plan, old, new)
    for c in plan["cuts"]:
        if c["kind"] == "control" and c.get("phase", "sync") == "sync":
            steps.pair(steps.block(c, "old"), steps.block(c, "new"))
    demand(steps.blocks == product.forward, "cuts[] and arcs[] pairs")
    demand(coverage["phaseSteps"] == steps.phase_steps, "coverage.phaseSteps")
    demand(all(g in plan["gaps"] for g in steps.gaps), "phase relation gap")
    missing = {(side, block) for side, block in steps.complete()}
    named = {("old", g["old"]) for g in plan["gaps"]} | {("new", g["new"]) for g in plan["gaps"]}
    demand(missing <= named, "arcs[] coverage", str(sorted(missing - named)))
    demand((plan["coverage"] == "complete") == (not plan["gaps"]), "alignment.coverage")
    merges = relation.merges(steps)
    # A mated phi is a context node. Unmated ones must stay gaps.
    expected = {}
    for o, n, evidence, view in relation.demands(steps):
        if view == "same" and relation.same(o, n, merges):
            continue
        expected.setdefault((old.name(o), new.name(n), view), []).append(canonical(evidence))
    # A port for another region is a choice of the plan. The audit demands a region that reads it, and
    # the outputs below demand one region that proves it.
    joints = joints_of(plan)
    for a, b in joints:
        o, n = old.lookup[a], new.lookup[b]
        demand(old.producer(o) is not None and new.producer(n) is not None
               and steps.blocks.get(old.home_of(o)) == new.home_of(n), "cuts[].ports[] between two regions", f"{a} {b}")
        expected.setdefault((a, b, "same"), []).append(canonical(dict(kind="region", old=a, new=b)))
    listed, found = {}, {}
    for cut in plan["cuts"]:
        for p in cut["ports"]:
            demand(p["id"] not in listed, "cuts[].ports[].id")
            listed[p["id"]] = (p["oldRead"]["def"], p["newRead"]["def"], p["view"])
            found[listed[p["id"]]] = [canonical(x) for x in p["evidence"]]
    demand({k: sorted(v) for k, v in expected.items()} == {k: sorted(v) for k, v in found.items()},
           "cuts[].ports")
    outputs = {}
    for r in regions:
        demand(len(r["exits"]) == 1, "exits[]")
        for o in r["exits"][0]["outputs"]:
            demand(o["id"] in listed and o["id"] not in outputs, "exits[].outputs[].id")
            outputs[o["id"]] = o
            demand((o["old"], o["new"]) == listed[o["id"]][:2], "exits[].outputs[] binding")
            demand(sorted(map(canonical, o["uses"])) == sorted(found[listed[o["id"]]]), "exits[].outputs[].uses")
    demand(set(outputs) == set(listed), "exits[].outputs coverage")
    check_order(joints, regions)
    for r in regions:
        own = r["exits"][0]["outputs"]
        nodes = [set(expand(r[k]["coveredIds"], len(g.instrs))) | set(expand(r[k]["readOnlyIds"], len(g.instrs)))
                 for g, k in zip(graphs, ("source", "target"))]
        for side, g, ids in zip(("source", "target"), graphs, nodes):
            demand(r[side]["semanticExtensions"] == profiles.dependencies(g.instrs[i] for i in ids),
                   "regions[]." + side + ".semanticExtensions")
        gaps, constraints = region_effects(graphs, nodes, [(old.lookup[o["old"]], new.lookup[o["new"]]) for o in own])
        demand(r["constraints"] == constraints, "regions[].constraints")
        demand([g for g in r["gaps"] if g["name"] != "verifier-limit"] == gaps, "regions[].gaps")
    ownership(graphs, context, coverage, regions)
    blocks, sources = interfaces(graphs, coverage["contextBlocks"], regions, steps)
    demand(blocks == coverage["contextBlocks"] and sources == coverage["sources"], "contextBlocks[] interfaces")
    records = loop_records(old, new, plan, context)
    member = Membership(graphs, records)
    for r in regions:
        touched = r["control"]["loops"]
        wanted = [records[k] for k in sorted(member.of(r))]
        demand(len(touched) == len(wanted), "control.loops")
        for k, (a, b) in enumerate(zip(touched, wanted)):
            for key in b:
                if key not in ("invariantCandidate", "rankCandidate"):
                    demand(a.get(key) == b[key], f"control.loops[{k}].{key}")
    known = {canonical({k: v for k, v in g.items() if k != "nodes"}) for g in coverage["gaps"]}
    for g in [*plan["gaps"], *function_gaps(graphs), *trap_gaps(graphs, context, steps, trap_nodes(graphs, regions)),
              *unaligned_loops(old, new, steps), *target_gaps(contract)]:
        demand(canonical(g) in known, "coverage.gaps", g["name"])
    Audit(old, new, product, plan, coverage, regions).run(contract)
    partial = bool(coverage["gaps"]) or any(r["gaps"] for r in regions)
    demand(coverage["status"] == ("partial" if partial else "complete"), "coverage.status")
    gaps = [g["name"] for g in coverage["gaps"]] + [g["name"] for r in regions for g in r["gaps"]]
    return sorted(set(gaps))


def ownership(graphs, context, coverage, regions):
    by_id = {r["id"]: r for r in regions}
    demand(len(by_id) == len(regions) and [x["id"] for x in coverage["regions"]] == [r["id"] for r in regions],
           "coverage.regions")
    for s, (g, side, name) in enumerate(((graphs[0], "source", "old"), (graphs[1], "target", "new"))):
        owner = [0] * len(g.instrs)
        for i in {p[s] for p in context}:
            owner[i] += 1
        total = sum(hi - lo for b in coverage["contextBlocks"] for lo, hi in b[name + "Nodes"])
        demand(total == len({p[s] for p in context}), "contextBlocks[] overlap")
        for row in coverage["regions"]:
            demand(row[name] == by_id[row["id"]][side]["coveredIds"], "coverage.regions[]." + name)
            for i in expand(row[name], len(owner)):
                owner[i] += 1
        dead = set()
        for row in coverage["deletions"]:
            if row["side"] != name:
                continue
            for i in expand(row["nodes"], len(owner)):
                owner[i] += 1
                ins = g.instrs[i]
                ok = {"unreachable": i not in g.reach_instr, "constant": ins["opKey"] == "const",
                      "control": inert(ins), "dead": removable(ins, s)}.get(row["kind"], False)
                demand(ok, "coverage.deletions[]." + row["kind"], ins["id"])
                if row["kind"] == "dead":
                    dead.add(i)
        for i in dead:
            for v in g.results[i]:
                demand(all(u in dead for u, _ in g.uses[v]), "coverage.deletions[].dead", g.instrs[i]["id"])
        for gap in coverage["gaps"]:
            if "nodes" in gap and gap["nodes"][0] == s:
                owner[gap["nodes"][1]] += 1
        bad = next((i for i, n in enumerate(owner) if n != 1), None)
        demand(bad is None, "coveredIds ownership", "" if bad is None else g.instrs[bad]["id"])
        used = set(coverage["edges"][name]["context"]) | set(coverage["edges"][name]["gap"])
        want = {e["id"] for e in g.edges if g.block_index[e["from"]] in g.reachable}
        demand(used == want, "coverage.edges." + name)


def same_input(relation, old, new, o, n):
    if o is None or n is None:
        # The statement quantifies over a value that only one side reads.
        return True
    o, n = old.lookup[o], new.lookup[n]
    return relation.same(o, n, relation.mates) or (o, n) in relation.joints


@guarded
def check_binding(old, new, contract, relation, region, instance, syntax, *, limits=None):
    """Project the region again and compare it with the recorded statement."""
    graphs = old, new
    demand(region["direction"] == contract["direction"] == "new_refines_old", "direction")
    records = region["source"], region["target"]
    ports = region["entry"]["inputs"]
    for key, want in (("inputs", ports), ("outputs", region["exits"][0]["outputs"]), ("frame", region["frame"])):
        if instance is not None:
            demand(instance[key] == want, "instances[]." + key)
    keys = ({}, {})
    types = {}
    for k, p in enumerate(ports):
        demand(p["slot"] == k and (p["old"] or p["new"]), "entry.inputs[].slot")
        demand(same_input(relation, old, new, p["old"], p["new"]), "entry.inputs[] source", f"{p['old']} {p['new']}")
        types[k] = p["type"]
        for s, name in enumerate(("old", "new")):
            if p[name] is not None:
                v = graphs[s].lookup[p[name]]
                demand(graphs[s].types[v] == p["type"], "entry.inputs[].type")
                keys[s][v] = k
    tables, roots, reached = ({}, {}), [], (set(), set())
    covered = [set(expand(r["coveredIds"], len(g.instrs))) for r, g in zip(records, graphs)]
    copies = [set(expand(r["readOnlyIds"], len(g.instrs))) for r, g in zip(records, graphs)]
    for s in (0, 1):
        demand(not covered[s] & copies[s], "readOnlyIds")
        demand(covered[s] | copies[s] <= graphs[s].reach_instr, "coveredIds reachability")
        demand(records[s]["semanticExtensions"] == profiles.dependencies(
            graphs[s].instrs[i] for i in covered[s] | copies[s]), "regions[].semanticExtensions")
    if instance is not None:
        demand(instance["semanticExtensions"] == profiles.local_extensions(region), "instances[].semanticExtensions")
    for i in copies[0]:
        demand(any(a == i and b in copies[1] for a, b in relation.pairs_at(i)), "readOnlyIds", old.instrs[i]["id"])
    for j in copies[1]:
        demand(any(a in copies[0] for a, _ in relation.pairs_to(j)), "readOnlyIds", new.instrs[j]["id"])
    todo = []
    bound = [(set(), set()) for _ in ports]

    def use(s, v, k):
        bound[k][s].add(v)
        return ("in", k)

    def ref(s, v):
        g = graphs[s]
        if v in g.const:
            return ("lit", *g.const[v])
        if v in keys[s]:
            return use(s, v, keys[s][v])
        kind, i, k = g.value[v]
        if kind == "instr" and i not in covered[s] and i not in copies[s]:
            # Context pairs can give one value several equal definitions.
            for t, j in relation.equal((s, i)):
                if j in copies[s] and t == s and relation.congruent(s, v, graphs[s].results[j][k]):
                    todo.append((s, j))
                    return ("n", j, k)
                if (w := graphs[t].results[j][k]) in keys[t]:
                    return use(s, v, keys[t][w])
        demand(kind == "instr" and i in covered[s] | copies[s], "entry.inputs[] missing", g.name(v))
        todo.append((s, i))
        return ("n", i, k)
    outs = region["exits"][0]["outputs"]
    demand(outs, "exits[].outputs")
    for o in outs:
        v, w = old.lookup[o["old"]], new.lookup[o["new"]]
        demand(old.types[v] == new.types[w] == o["type"], "exits[].outputs[].type")
        a = ref(0, v)
        # The plan says that this branch exchanges its successors. The old side is then the complement.
        roots.append((statement.complement(tables[0], a) if relation.views[o["id"]] == "not" else a, ref(1, w)))
    while todo:
        s, i = todo.pop()
        if i in reached[s]:
            continue
        reached[s].add(i)
        ins = graphs[s].instrs[i]
        effects = ins["effects"]
        demand(ins["valueIdentity"] == "structural" and not ins["writes"]
               and (effects is None or not effects["events"] and not effects["unknowns"]), "coveredIds effect", ins["id"])
        tables[s][i] = (ins["opKey"], ins["flags"], ins["defs"], [ref(s, v) for v in graphs[s].operands[i]])
    for s, name in ((0, "source"), (1, "target")):
        demand(covered[s] <= reached[s], name + ".coveredIds", "an operation does not reach an output")
    for k, sides in enumerate(bound):
        # One variable stands for all of these values, so each old value must
        # have each new value as a refinement.
        if all(sides):
            demand(all(relation.linked(o, n) for o in sides[0] for n in sides[1]), "entry.inputs[] source", str(k))
        else:
            for s, values in enumerate(sides):
                first = min(values, default=None)
                demand(all(relation.congruent(s, first, v) for v in values), "entry.inputs[] source", str(k))
    built = statement.build(tables[0], tables[1], roots, types)
    if instance is not None:
        demand(canonical(built["dag"]) == canonical(instance["dag"]), "instances[].dag")
    if limits is not None:
        over = statement.limit_gap(limits, built["dag"])
        expected = [dict(over, old=None, new=None, blocks="statement")] if over else []
        demand([g for g in region["gaps"] if g["name"] == "verifier-limit"] == expected, "regions[].limits")
        demand(bool(over) == (instance is None), "instances[] coverage")
    demand(built["inputs"] == list(range(len(ports))), "entry.inputs[] order")
    demand(built["outputs"] == [o["slot"] for o in outs], "exits[].outputs[].slot")
    text = statement.render(built["dag"], syntax) if instance is not None else None
    demand(region["frame"] == frame_of(graphs, [o["uses"] for o in outs], covered), "frame")
    for p in region["frame"]:
        for s, name in ((0, "old"), (1, "new")):
            i = graphs[s].producer(graphs[s].lookup[p[name]])
            demand(i not in covered[s], "frame[]", p[name])
    return text


def congruent(g, v, w):
    """Two values of one graph come from the same pure computation."""
    todo, seen = [(v, w)], set()
    while todo:
        v, w = todo.pop()
        if v == w or (v, w) in seen:
            continue
        seen.add((v, w))
        if v in g.const or w in g.const:
            if g.const.get(v) != g.const.get(w):
                return False
            continue
        (kind, i, k), (other, j, m) = g.value[v], g.value[w]
        if kind != "instr" or other != "instr" or k != m or g.is_phi[i] or g.is_phi[j]:
            return False
        x, y = g.instrs[i], g.instrs[j]
        if x.get("semanticOrigin", {}).get("model") != y.get("semanticOrigin", {}).get("model"):
            return False
        if any(a["valueIdentity"] != "structural" or a["effects"] and (a["effects"]["events"] or a["effects"]["unknowns"])
               for a in (x, y)) or any(x[f] != y[f] for f in ("opKey", "flags", "defs")):
            return False
        if len(g.operands[i]) != len(g.operands[j]):
            return False
        todo += zip(g.operands[i], g.operands[j])
    return True


def relate(old, new, plan, coverage):
    """Build the node relation once for all instances of a function."""
    relation = Correspondence(old, new, pairs_of(coverage["contextBlocks"], old, new))
    steps = Steps(plan, old, new)
    for c in plan["cuts"]:
        if c["kind"] == "control" and c.get("phase", "sync") == "sync":
            steps.pair(steps.block(c, "old"), steps.block(c, "new"))
    relation.mates = relation.merges(steps)
    relation.views = {p["id"]: p["view"] for c in plan["cuts"] for p in c["ports"]}
    # Another region proves these pairs. `check_function` demands it.
    relation.joints = {(old.lookup[a], new.lookup[b]) for a, b in joints_of(plan)}
    left, right = {}, {}
    for p in relation.pairs:
        left.setdefault(p[0], []).append(p)
        right.setdefault(p[1], []).append(p)
    groups = Groups()
    for a, b in relation.pairs:
        groups.join((0, a), (1, b))
    members = {}
    for x in sorted(groups.parent):
        members.setdefault(groups.find(x), []).append(x)
    relation.equal = lambda x: members[groups.find(x)] if x in groups.parent else ()
    relation.congruent = lambda s, v, w: congruent((old, new)[s], v, w)

    def linked(o, n):
        """Direct evidence that n refines o. Pairs do not chain."""
        if relation.same(o, n, relation.mates) or (o, n) in relation.joints:
            return True
        a, b = old.producer(o), new.producer(n)
        return any(relation.same(o, w, relation.mates) and congruent(new, w, n)
                   for _, j in left.get(a, ()) for w in new.results[j]) or any(
            relation.same(v, n, relation.mates) and congruent(old, v, o)
            for i, _ in right.get(b, ()) for v in old.results[i])
    relation.linked = linked
    relation.pairs_at = lambda i: left.get(i, ())
    relation.pairs_to = lambda j: right.get(j, ())
    return relation


__all__ = ["BindingError", "check_binding", "check_function", "demand", "relate"]
