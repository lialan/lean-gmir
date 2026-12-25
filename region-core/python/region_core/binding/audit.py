"""Account for every semantic dependency of both programs.

The binding check recovers the open ports from the node map, with the same
code as the search. An omission there can hide in both. This module starts
from the other end. It lists each place in the two documents where a value,
an edge or an effect matters, and it demands one explanation for each place:

* unchanged context, checked field by field with every reference erased,
* a port that cites this place and that some region must prove,
* a deletion that the graph justifies, or
* a named gap.

It imports neither the port recovery nor the search.
"""
from ..canon import expand, require
from ..effects import observed_entries


def erased(x, literals):
    """An instruction without its name and its references.

    Without `literals` an immediate operand is a reference too, and the audit
    compares its value. The value of a write is always one. A partial write
    lists it as a dependency, and each reader of a full write resolves to it.
    Any field that this function does not know stays in the result, so a new
    field makes two instructions differ until someone decides otherwise.
    """
    def read(r, names=("def", "loc", "imm")):
        return None if r is None else {k: v for k, v in r.items() if k not in names}
    body = {k: v for k, v in x.items() if k not in ("id", "origin")}
    if "semanticOrigin" in body:
        body["semanticOrigin"] = {k: v for k, v in body["semanticOrigin"].items() if k != "instruction"}
    reads = [read(r, ("def", "loc") if literals else ("def", "loc", "imm")) for r in x["reads"]]
    return dict(body, reads=reads, writes=[dict(w, value=read(w["value"]), guard=read(w["guard"])) for w in x["writes"]])


class Audit:
    def __init__(self, old, new, product, plan, coverage, regions):
        self.graphs, self.product = (old, new), product
        self.coverage, self.regions = coverage, regions
        self.gaps = [g for g in coverage["gaps"]] + [g for r in regions for g in r["gaps"]]
        self.named = [{g[s] for g in self.gaps if g[s]} for s in ("old", "new")]
        self.pairs = [tuple(p) for b in coverage["contextBlocks"] for p in self.members(b)]
        self.paired = set(self.pairs)
        self.ports = {}
        views = {p["id"]: p["view"] for c in plan["cuts"] for p in c["ports"]}
        for r in regions:
            for x in r["exits"]:
                for o in x["outputs"]:
                    for u in o["uses"]:
                        key = (u["kind"], u.get("exit") or (u["old"], u["new"]),
                               next((u[k] for k in ("index", "port", "slot") if k in u), views[o["id"]]))
                        if u["kind"] == "guard":
                            key = "guard", o["old"], o["new"], views[o["id"]]
                        else:
                            require(key not in self.ports, "exits[].outputs[].uses cite one place twice")
                        self.ports[key] = o["old"], o["new"], views[o["id"]]
        self.used = set()
        self.mates = {}
        for a, b in product.forward.items():
            for loc, v in old.merges[a].items():
                w = new.merges[b].get(loc)
                if w is not None and old.value[v][:2] == ("merge", a) and new.value[w][:2] == ("merge", b):
                    self.mates[v] = w

    @staticmethod
    def members(block):
        left, right = (expand(block[k]) for k in ("oldNodes", "newNodes"))
        return zip(left, right, strict=True) if block["map"] == "parallel" else block["map"]

    def equal(self, v, w):
        """Both values come from one literal, one entry place or one pair."""
        old, new = self.graphs
        if v in old.const or w in new.const:
            return old.const.get(v) == new.const.get(w)
        (kind, i, k), (other, j, m) = old.value[v], new.value[w]
        if kind != other or old.types[v] != new.types[w]:
            return False
        if kind == "merge":
            return self.mates.get(v) == w
        return i == j if kind == "entry" else k == m and (i, j) in self.paired

    def settle(self, v, w, key, view="same"):
        """One place reads v in the old program and w in the new one."""
        old, new = self.graphs
        if view == "same" and self.equal(v, w):
            return
        names = old.name(v), new.name(w), view
        if key[0] == "guard":
            key = "guard", *names
        require(self.ports.get(key) == names, f"coverage has no explanation for {key} reading {names[0]} and {names[1]}")
        self.used.add(key)

    def instructions(self):
        """Operands, guards, written values and old destinations."""
        old, new = self.graphs
        for a, b in self.pairs:
            x, y = old.instrs[a], new.instrs[b]
            # Only an operation whose operands are compared below drops them.
            live = a in old.reach_instr and b in new.reach_instr and (x["defs"] or x["writes"] or x["effects"])
            literals = x["opKey"] in ("const", "phi") or not live
            require(erased(x, literals) == erased(y, literals), f"contextBlocks[] {x['id']} and {y['id']} differ")
            if x["opKey"] == "phi" or a not in old.reach_instr or b not in new.reach_instr:
                require((a in old.reach_instr) == (b in new.reach_instr), "contextBlocks[] reachability")
                continue
            if not x["defs"] and not x["writes"] and x["effects"] is None:
                # The edges and the exits carry what a terminator reads.
                continue
            left, right = old.depends(a), new.depends(b)

            def place(g, role):
                # A role of a partial write becomes its index in the instruction.
                return role if type(role) is int else (g.value[role[1]][2], role[2])
            rows = [[(place(g, r), v) for r, v in side] for g, side in ((old, left), (new, right))]
            require([r for r, _ in rows[0]] == [r for r, _ in rows[1]], f"contextBlocks[] dependencies of {x['id']}")
            for (role, v), (_, w) in zip(*rows):
                kind, index = ("operand", role) if type(role) is int else ("write", 3 * role[0] + role[1])
                self.settle(v, w, (kind, (x["id"], y["id"]), index))

    def transfers(self):
        """Every way into a block assigns every phi and every live merge."""
        old, new = self.graphs
        joins = dict(self.mates)
        for a, b in self.pairs:
            if old.is_phi[a] and a in old.reach_instr:
                joins[old.results[a][0]] = new.results[b][0]
                require(self.product.forward.get(old.home[a]) == new.home[b], "contextBlocks[] phi block")
        arrivals = {}
        for r in self.product.rows:
            arrivals.setdefault(r.end, []).append(r)
        for v, w in joins.items():
            rows = arrivals.get((old.home_of(v), new.home_of(w)), [])
            for s, (g, x) in enumerate(((old, v), (new, w))):
                ways = {e for e in g.into[g.home_of(x)] if g.source(e) in g.reachable}
                last = {(r.right if s else r.left)[-1] for r in rows if (r.right if s else r.left)}
                require(ways <= last, f"coverage misses an edge into {g.name(x)}")
            for r in rows:
                if not r.phased:
                    e, f = r.left[-1], r.right[-1]
                    self.settle(old.incoming[v][e], new.incoming[w][f],
                                ("edge", (old.edges[e]["id"], new.edges[f]["id"]), old.name(v)))
        for s, g in enumerate(self.graphs):
            known = {p[s] for p in self.pairs}
            for b in g.order:
                for v in g.phis[b]:
                    i = g.producer(v)
                    require(i in known or g.instrs[i]["id"] in self.named[s], "coverage misses phi " + g.name(v))

    def outcomes(self):
        """Every outcome of every reachable block goes somewhere known."""
        taken = [set(), set()]
        for r in self.product.rows:
            taken[0].update(r.left)
            taken[1].update(r.right)
            if r.guard:
                e, f, view = r.guard
                self.settle(self.graphs[0].conditions[e][0], self.graphs[1].conditions[f][0], ("guard",), view)
        for s, (g, name) in enumerate(zip(self.graphs, ("old", "new"))):
            ends = {b for sides in self.product.tails.values() for b in sides[s] or ()}
            record = self.coverage["edges"][name]
            for b in g.order:
                for e in g.out[b]:
                    x = g.edges[e]["id"]
                    known = e in taken[s] or b in ends
                    require(known or x in record["gap"], "coverage.edges." + name + " " + x)
                    require(known or x not in record["context"], "coverage.edges." + name + ".context " + x)
            require(not record["gap"] or self.coverage["gaps"], "coverage.gaps of open edges")
            require(all(g.blocks[b] in self.named[s] for b in g.ambiguous), "coverage.gaps of ambiguous control")

    def observations(self):
        """Every reachable return shows every slot."""
        old, new = self.graphs
        seen = set(), set()
        for left, right in self.product.tails.values():
            rows = [[k for k, x in enumerate(g.exits) if g.block_index[x["block"]] in (side or ())]
                    for g, side in ((old, left), (new, right))]
            if None in (left, right):
                continue
            require(len(rows[0]) == len(rows[1]), "coverage of exits")
            for x, y in zip(*rows):
                seen[0].add(x)
                seen[1].add(y)
                p, q = old.exits[x], new.exits[y]
                require(p["kind"] == q["kind"] and len(p["observes"]) == len(q["observes"]), "coverage of exits")
                for (slot, v), (other, w), m, n in zip(old.observed[x], new.observed[y], p["observes"], q["observes"]):
                    require(slot == other and m["type"] == n["type"], "coverage of observation slots")
                    self.settle(v, w, ("observation", p["id"], slot))
        for s, g in enumerate(self.graphs):
            for k, x in enumerate(g.exits):
                require(k in seen[s] or g.block_index[x["block"]] not in g.reachable or x["block"] in self.product.named[s],
                        "coverage misses exit " + x["id"])

    def inputs(self):
        """A region reads equal values, or an output that another region proves."""
        old, new = self.graphs
        for r in self.regions:
            for p in r["entry"]["inputs"]:
                if p["old"] is not None and p["new"] is not None:
                    self.settle(old.lookup[p["old"]], new.lookup[p["new"]], ("region", (p["old"], p["new"]), "same"))

    def effects(self):
        """An effect outside the pure model always leaves its name behind."""
        for s, g in enumerate(self.graphs):
            for i, x in enumerate(g.instrs):
                effects = x["effects"]
                if effects and any(v for k, v in effects.items() if k != "mayTrap") or any(
                        w["guard"] and w["otherwise"] == "unknown" for w in x["writes"]):
                    require(x["id"] in self.named[s], "coverage.gaps miss the effect of " + x["id"])
            for u in g.doc["unknowns"]:
                require(any(y["name"] == u["kind"] and y[("old", "new")[s]] == u["at"] for y in self.gaps),
                        "coverage.gaps miss " + u["kind"])

    def deletions(self):
        """A dead value reaches no return, no edge and no living operation."""
        for s, (g, name) in enumerate(zip(self.graphs, ("old", "new"))):
            dead = {i for x in self.coverage["deletions"] if x["side"] == name and x["kind"] == "dead"
                    for i in expand(x["nodes"], len(g.instrs))}
            if not dead:
                continue
            # A block of the gap list can still read the value.
            roots = {v for table in g.incoming.values() for v in table.values()} | {
                c[0] for c in g.conditions if c} | {v for rows in g.observed for _, v in rows or ()}
            for i in dead:
                require(g.instrs[i]["opKey"] != "phi" and not roots & set(g.results[i]),
                        "coverage.deletions[].dead " + g.instrs[i]["id"])

    def entries(self, contract):
        """The contract names every entry place that an observation needs."""
        for g, side in zip(self.graphs, ("old", "new")):
            known = {x["location"] for x in contract["entry"]["inputs"] if x[side] is not None}
            require(observed_entries(g) <= known, "contract.entry.inputs")

    def run(self, contract):
        self.instructions()
        self.transfers()
        self.outcomes()
        self.observations()
        self.inputs()
        self.effects()
        self.deletions()
        self.entries(contract)
        # A place that nothing reads would be a claim about other code.
        require(self.used == set(self.ports), "exits[].outputs[].uses cite an unknown place")


def check_loops(graphs, regions, obligations):
    """Each region that touches a loop appears in the duties of that loop."""
    where = {}
    for x in obligations:
        where.setdefault(x["loop"], (x["at"], set()))[1].update(x["regions"])
    homes = {}, {}
    for s, g in enumerate(graphs):
        bodies = {g.blocks[z["header"]]: z["blocks"] for z in g.loops}
        for k, (at, _) in where.items():
            for b in bodies.get(at[("old", "new")[s]], ()):
                homes[s].setdefault(b, set()).add(k)
    edges = [{e["id"]: {g.block_index[b] for b in (e["from"], e["to"]) if b is not None} for e in g.edges} for g in graphs]
    for r in regions:
        places = set(), set()
        for s, (g, side, name) in enumerate(zip(graphs, ("source", "target"), ("old", "new"))):
            places[s].update(g.home[i] for i in expand(r[side]["coveredIds"], len(g.instrs)))
            for o in r["exits"][0]["outputs"]:
                for u in o["uses"]:
                    if u["kind"] in ("operand", "write"):
                        places[s].add(g.home[g.index[u[name]]])
                    elif u["kind"] in ("edge", "guard"):
                        places[s].update(edges[s][u[name]])
        for k in {k for s in (0, 1) for b in places[s] for k in homes[s].get(b, ())}:
            require(r["id"] in where[k][1], f"relations.obligations miss region {r['id']} of loop {k}")


__all__ = ["Audit", "check_loops"]
