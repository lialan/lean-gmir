"""Index one FlowGraph/v1 document.

Values get dense integers. A read of a mutable location resolves to the value
source that reaches it, so SSA registers and reused slots share one analysis.
Derived facts stay in this object and never enter the document digest.
"""
from functools import cached_property

from ..canon import InvalidProgram, RegionError, digest, require
from .. import schema
from . import cfg

CONST = "const"
PHI = "phi"


def load(doc):
    schema.check(doc, "FlowGraph/v1")
    return Graph(doc)


def graph_digest(doc):
    return digest(doc)


def content_digest(doc):
    """Digest of the program alone, without the printed form it came from."""
    body = {k: v for k, v in doc.items() if k not in ("rawDigest", "profileRef", "instrs")}
    body["instrs"] = [{k: v for k, v in i.items() if k != "origin"} for i in doc["instrs"]]
    return digest(body)


def full_write(w):
    return w["bitRange"] is None and w["laneSet"] is None and w["guard"] is None


def keeps_old(w):
    """Some part of the old value can survive this write.

    With `zero`, a false guard clears the place. The old value then matters
    only outside the written bits or lanes.
    """
    return (w["bitRange"] is not None or w["laneSet"] is not None
            or w["guard"] is not None and w["otherwise"] != "zero")


def write_form(w):
    """Everything about a write except which values it reads.

    An absent guard differs from every guard. New fields compare by default.
    """
    form = {k: v for k, v in w.items() if k not in ("value", "guard")}
    return dict(form, value=w["value"]["type"], guard=None if w["guard"] is None else w["guard"]["type"])


def width(ty):
    """Bits of an integer type, or None for any other type."""
    return int(ty[1:]) if ty[:1] == "i" and ty[1:].isdecimal() else None


def check_write(w, whole):
    """`whole` is the type of the location, or None when no read shows it."""
    if w["bitRange"] is not None:
        require(len(w["bitRange"]) == 2, "writes[].bitRange")
        lo, size = w["bitRange"]
        limit = whole and width(whole)
        require(lo >= 0 and size > 0 and (limit is None or lo + size <= limit)
                and width(w["value"]["type"]) in (None, size), "writes[].bitRange")
    require(w["laneSet"] is None or w["laneSet"] > 0, "writes[].laneSet")


class Graph:
    """Value kinds: instr, entry, merge, write, unknown.

    `value[v]` is (kind, a, b). For instr it is (instruction, result). For
    merge it is (block, location). For write it is (instruction, write index).
    """

    def __init__(self, doc):
        self.doc, self.side = doc, doc["side"]
        self.instrs = doc["instrs"]
        self.blocks = [b["id"] for b in doc["blocks"]]
        require(len(set(self.blocks)) == len(self.blocks), "blocks[].id")
        self.block_index = {b: i for i, b in enumerate(self.blocks)}
        require(doc["entry"] in self.block_index, "entry")
        self.entry = self.block_index[doc["entry"]]
        self.index = {i["id"]: n for n, i in enumerate(self.instrs)}
        require(len(self.index) == len(self.instrs), "instrs[].id")
        # Instructions are stored in block order, so a block is an index range.
        self.ranges, n = [], 0
        self.home = [0] * len(self.instrs)
        for b, block in enumerate(doc["blocks"]):
            require(block["ordinal"] == b, "blocks[].ordinal")
            start = n
            for x in block["instrs"]:
                require(self.index.get(x) == n, "blocks[].instrs")
                self.home[n] = b
                n += 1
            self.ranges.append((start, n))
        require(n == len(self.instrs), "blocks[].instrs coverage")
        self.edges, self.succ = doc["edges"], [[] for _ in self.blocks]
        self.out, self.into = [[] for _ in self.blocks], [[] for _ in self.blocks]
        slots = set()
        for e, edge in enumerate(self.edges):
            require(edge["from"] in self.block_index, "edges[].from")
            u = self.block_index[edge["from"]]
            require((u, edge["slot"]) not in slots and edge["id"] == f"{edge['from']}@{edge['slot']}",
                    "edges[].id")
            slots.add((u, edge["slot"]))
            self.out[u].append(e)
            if edge["to"] is None:
                continue
            require(edge["to"] in self.block_index, "edges[].to")
            v = self.block_index[edge["to"]]
            self.succ[u].append(v)
            self.into[v].append(e)
        self.order = cfg.rpo(self.entry, self.succ)
        self.reachable = set(self.order)
        self.idom = cfg.dominators(self.entry, self.succ)
        self.loops, self.irreducible = cfg.loops(self.entry, self.succ, self.idom)
        self.exits = doc["exits"]
        for x in self.exits:
            require(x["block"] in self.block_index, "exits[].block")
        self.value, self.types, self.lookup = [], [], {}
        self.visited = [0, 0]
        self.sources()

    @cached_property
    def digest(self):
        return digest(self.doc)

    @cached_property
    def entry_reads(self):
        """Trace actual reads through logical merges, including loop backedges.

        A join creates merge candidates even for registers only ever written.
        An unused candidate alone does not read the incoming physical register.
        Explicit PHI operands, like other instruction operands, are always reads.
        """
        needed = {v for v, uses in enumerate(self.uses) if uses}
        needed.update(v for row in self.write_reads.values() for v in row)
        needed.update(c[0] for c in self.conditions if c)
        needed.update(v for row in self.observed for _, v in row or ())
        needed.update(v for block in self.phis for v in block)
        pending = list(needed & self.incoming.keys())
        while pending:
            for v in self.incoming[pending.pop()].values():
                if v not in needed:
                    needed.add(v)
                    if v in self.incoming:
                        pending.append(v)
        return {self.value[v][1] for v in needed if self.value[v][0] == "entry"}

    @cached_property
    def edge_index(self):
        """Positions of the validated, unique edge IDs in document order."""
        return {edge["id"]: i for i, edge in enumerate(self.edges)}

    def source(self, e):
        return self.block_index[self.edges[e]["from"]]

    def target(self, e):
        to = self.edges[e]["to"]
        return None if to is None else self.block_index[to]

    def add(self, kind, a, b, ty, name):
        v = len(self.value)
        self.value.append((kind, a, b))
        self.types.append(ty)
        self.lookup[name] = v
        return v

    def name(self, v):
        kind, a, b = self.value[v]
        if kind == "instr":
            return f"{self.instrs[a]['id']}#{b}"
        if kind == "write":
            return f"{self.instrs[a]['id']}!{b}"
        if kind == "entry":
            return "entry/" + a
        if kind == "merge":
            return f"merge/{self.blocks[a]}/{b}"
        return a

    def sources(self):
        """Resolve every read. Mutable locations use pruned logical merges."""
        instrs = self.instrs
        self.results = []
        self.is_phi = []
        self.const = {}
        self.phis = [[] for _ in self.blocks]
        locations, parts = {}, {}
        for i, ins in enumerate(instrs):
            row = [self.add("instr", i, k, ty, f"{ins['id']}#{k}") for k, ty in enumerate(ins["defs"])]
            self.results.append(row)
            phi = ins["opKey"] == PHI
            self.is_phi.append(phi)
            if phi:
                require(len(row) == 1 and not ins["reads"] and not ins["writes"], "phi shape")
                self.phis[self.home[i]].append(row[0])
                start = self.ranges[self.home[i]][0]
                require(i == start or self.is_phi[i-1], "phi after ordinary instruction")
            if ins["opKey"] == CONST:
                require(len(row) == 1 and len(ins["reads"]) == 1 and "imm" in ins["reads"][0], "const shape")
                self.const[row[0]] = (ins["defs"][0], ins["reads"][0]["imm"])
            for r in ins["reads"]:
                if "loc" in r:
                    locations.setdefault(r["loc"], r["type"])
            for w in ins["writes"]:
                # A partial write does not tell the type of the location.
                (parts if w["bitRange"] else locations).setdefault(w["location"], w["value"]["type"])
                for r in (w["value"], w["guard"]):
                    if r and "loc" in r:
                        locations.setdefault(r["loc"], r["type"])
        for x in self.exits:
            for o in x["observes"]:
                if "loc" in o["read"]:
                    locations.setdefault(o["read"]["loc"], o["read"]["type"])
        for edge in self.edges:
            reads = [t["value"] for t in edge["transfer"]]
            if edge["condition"]:
                reads.append(edge["condition"]["read"])
            for r in reads:
                if "loc" in r:
                    locations.setdefault(r["loc"], r["type"])
        for ins in instrs:
            for w in ins["writes"]:
                check_write(w, locations.get(w["location"]))
        for loc, ty in parts.items():
            locations.setdefault(loc, ty)
        self.locations = locations
        first = {}
        for loc, ty in locations.items():
            first[loc] = self.add("entry", loc, None, ty, "entry/" + loc)
        # Merge candidates sit at each block with several incoming edges.
        self.merges = [{} for _ in self.blocks]
        if locations:
            for b in self.order:
                n = sum(self.source(e) in self.reachable for e in self.into[b])
                if n > 1 or (b == self.entry and n):
                    for loc, ty in locations.items():
                        self.merges[b][loc] = self.add("merge", b, loc, ty, f"merge/{self.blocks[b]}/{loc}")
        self.operands = [None] * len(instrs)
        self.write_info = {}
        # What the writes of each instruction read, also for a full write, which has no value of its own.
        self.write_reads = {}
        self.out_state = [None] * len(self.blocks)
        pending = {}
        self.in_state = [None] * len(self.blocks)
        for b in self.order:
            if self.merges[b]:
                state = dict(self.merges[b])
            elif b == self.entry:
                state = dict(first)
            else:
                state = dict(self.out_state[self.source(next(
                    e for e in self.into[b] if self.source(e) in self.reachable))])
            self.in_state[b] = dict(state)
            for i in range(*self.ranges[b]):
                ins = instrs[i]
                if self.is_phi[i] or ins["opKey"] == CONST:
                    self.operands[i] = []
                    continue
                self.operands[i] = [self.read(r, state, pending) for r in ins["reads"]]
                for k, w in enumerate(ins["writes"]):
                    value = self.read(w["value"], state, pending)
                    self.write_reads.setdefault(i, []).append(value)
                    loc = w["location"]
                    if full_write(w):
                        state[loc] = value
                        continue
                    guard = None if w["guard"] is None else self.read(w["guard"], state, pending)
                    if guard is not None:
                        self.write_reads[i].append(guard)
                    v = self.add("write", i, k, locations[loc], f"{ins['id']}!{k}")
                    self.write_info[v] = (value, guard, state[loc] if keeps_old(w) else None)
                    state[loc] = v
            self.out_state[b] = state
        self.incoming = {}
        for b in self.order:
            rows = [e for e in self.into[b] if self.source(e) in self.reachable]
            for loc, v in self.merges[b].items():
                self.incoming[v] = {e: self.out_state[self.source(e)][loc] for e in rows}
                if b == self.entry:
                    self.incoming[v][None] = first[loc]
            for v in self.phis[b]:
                self.incoming[v] = {}
        self.conditions = [None] * len(self.edges)
        for e, edge in enumerate(self.edges):
            u = self.source(e)
            if u not in self.reachable:
                continue
            state = self.out_state[u]
            # All right-hand sides read the state before the transfer.
            if edge["condition"]:
                self.conditions[e] = (self.read(edge["condition"]["read"], state, pending),
                                      edge["condition"]["when"])
            for t in edge["transfer"]:
                v = self.lookup.get(t["def"])
                require(v in self.incoming and e not in self.incoming[v], "edges[].transfer")
                self.incoming[v][e] = self.read(t["value"], state, pending)
        for b in self.order:
            rows = [e for e in self.into[b] if self.source(e) in self.reachable]
            for v in self.phis[b]:
                require(set(rows) <= set(self.incoming[v]), "missing phi incoming edge")
        self.observed = []
        for x in self.exits:
            b = self.block_index[x["block"]]
            state = self.out_state[b]
            self.observed.append(None if state is None else
                                 [(o["slot"], self.read(o["read"], state, pending)) for o in x["observes"]])
        self.prune()
        self.build_uses()
        self.check_dominance()
        self.ambiguous = [b for b in self.order if not self.deterministic(b)]

    def read(self, r, state, pending):
        if "def" in r:
            v = self.lookup.get(r["def"])
            require(v is not None, "unknown DefId " + r["def"])
            return v
        if "loc" in r:
            return state[r["loc"]]
        key = ("imm", r["type"], r["imm"])
        if key not in pending:
            name = f"imm/{r['type']}/{r['imm']}"
            v = self.add("unknown", name, None, r["type"], name)
            self.const[v] = (r["type"], r["imm"])
            pending[key] = v
        return pending[key]

    def prune(self):
        """Replace a merge whose sources are one value, until nothing changes."""
        replace = {}

        def find(v):
            while v in replace:
                v = replace[v]
            return v
        changed = True
        merges = [v for table in self.merges for v in table.values()]
        while changed:
            changed = False
            for v in merges:
                if v in replace:
                    continue
                values = {find(x) for x in self.incoming[v].values()} - {v}
                if len(values) == 1:
                    replace[v], = values
                    changed = True
        self.replaced = replace
        if not replace:
            return
        for i, row in enumerate(self.operands):
            if row:
                self.operands[i] = [find(v) for v in row]
        self.write_info = {v: tuple(None if x is None else find(x) for x in t)
                           for v, t in self.write_info.items()}
        self.write_reads = {i: [find(v) for v in row] for i, row in self.write_reads.items()}
        self.incoming = {v: {e: find(x) for e, x in t.items()}
                         for v, t in self.incoming.items() if v not in replace}
        self.conditions = [c and (find(c[0]), c[1]) for c in self.conditions]
        self.observed = [x and [(s, find(v)) for s, v in x] for x in self.observed]
        for table in (*self.merges, *(s for s in self.out_state if s), *(s for s in self.in_state if s)):
            for loc in table:
                table[loc] = find(table[loc])

    def deterministic(self, b):
        """A block returns, goes on, or takes one of two opposite outcomes."""
        rows = self.out[b]
        if any(x["block"] == self.blocks[b] for x in self.exits) or not rows:
            return not rows and any(x["block"] == self.blocks[b] for x in self.exits)
        conds = [self.conditions[e] for e in rows]
        return conds == [None] or (len(conds) == 2 and None not in conds and conds[0][0] == conds[1][0]
                                   and conds[0][1] != conds[1][1])

    def depends(self, i):
        """Every value that instruction i reads, as (role, value).

        This is the one list of instruction dependencies. Uses, liveness and
        the checker all read it. A role names an operand or a part of a write.
        """
        rows = [(k, v) for k, v in enumerate(self.operands[i] or ())]
        for k, v in self.partial[i]:
            rows += [(("write", v, j), x) for j, x in enumerate(self.write_info[v]) if x is not None]
        return rows

    def build_uses(self):
        """Inverse of the operand table. `uses[v]` lists (instruction, operand)."""
        self.uses = [[] for _ in self.value]
        self.partial = [[] for _ in self.instrs]
        for v in self.write_info:
            self.partial[self.value[v][1]].append((self.value[v][2], v))
        for i in range(len(self.instrs)):
            for role, v in self.depends(i):
                self.uses[v].append((i, role))
        self.visited = [len(self.instrs), len(self.edges)]

        self.reach_instr = {i for b in self.order for i in range(*self.ranges[b])}

    def check_dominance(self):
        """Each definition must come before its use on every path.

        This covers each read of a reachable instruction, edge and exit. The
        executor and the proofs rely on it: without it a value has no meaning.
        """
        known = set()

        def ordered(condition, message, v):
            if not condition:
                raise InvalidProgram(f"{message} {self.name(v)}")

        def before(v, b, i):
            kind, a, _ = self.value[v]
            if kind not in ("instr", "merge", "write"):
                return
            d = self.home_of(v)
            if d == b:
                ordered(kind == "merge" or a < i, "definition after its use", v)
            elif (d, b) not in known:
                ordered(d in self.reachable and cfg.dominates(self.idom, d, b),
                        "definition does not dominate its use", v)
                known.add((d, b))
        for v in self.phis[self.entry]:
            # The first run of the entry block comes from no predecessor, also if a loop leads back to it.
            ordered(False, "phi without a value at the function entry", v)
        for i, row in enumerate(self.operands):
            for v in row or ():
                before(v, self.home[i], i)
        for i, row in self.write_reads.items():
            for v in row:
                # A write can store a result of its own instruction.
                before(v, self.home[i], i + 1)
        end = len(self.instrs)
        for v, table in self.incoming.items():
            for e, x in table.items():
                if e is not None and self.source(e) in self.reachable:
                    before(x, self.source(e), end)
        for e, c in enumerate(self.conditions):
            if c:
                before(c[0], self.source(e), end)
        for x, rows in zip(self.exits, self.observed, strict=True):
            for _, v in rows or ():
                before(v, self.block_index[x["block"]], end)

    def is_phi_name(self, name, b):
        """DefId `name` belongs to a phi of block b."""
        v = self.lookup.get(name)
        return v is not None and self.value[v][0] == "instr" and self.is_phi[self.value[v][1]] and self.home_of(v) == b

    def home_of(self, v):
        """Block that assigns a merge or defines an instruction result."""
        kind, a, _ = self.value[v]
        return a if kind == "merge" else self.home[a]

    def producer(self, v):
        """Instruction that defines v, or None for an entry, merge or literal."""
        kind, a, _ = self.value[v]
        return a if kind in ("instr", "write") else None

    def point(self, block, k):
        """Encode the point before instruction k of a block. Never inside phis."""
        start, end = self.ranges[block]
        require(0 <= k <= end - start, "point index")
        require(k == end - start or not self.is_phi[start + k], "point inside the phi group")
        return [self.side, self.blocks[block], k]

    def head(self, block):
        """The block entry cut lies after the edge transfer and the phi group."""
        start, end = self.ranges[block]
        k = 0
        while start + k < end and self.is_phi[start + k]:
            k += 1
        return k

    def live(self):
        """Values live at block entry, stored per block.

        Edge transfers apply before the instructions of the successor.
        """
        gen, kill = {}, {}
        for b in self.order:
            need, made = set(), self.joined(b)
            kill[b] = made
            for i in range(*self.ranges[b]):
                # A later write of one instruction can read an earlier one.
                made.update(v for _, v in self.partial[i])
                need.update(v for _, v in self.depends(i) if v not in made)
                made.update(self.results[i])
            for x, rows in zip(self.exits, self.observed, strict=True):
                if self.block_index[x["block"]] == b and rows:
                    need.update(v for _, v in rows if v not in made)
            gen[b] = need
        live_in = {b: set(gen[b]) for b in self.order}
        todo = list(self.order)
        while todo:
            b = todo.pop()
            out = self.live_out(b, live_in)
            new = gen[b] | (out - kill[b])
            if new != live_in[b]:
                live_in[b] = new
                todo.extend(self.source(e) for e in self.into[b] if self.source(e) in self.reachable)
        return live_in

    def joined(self, b):
        """Values that an incoming edge of block b assigns."""
        return {*self.phis[b], *(v for v in self.merges[b].values() if self.value[v][:2] == ("merge", b))}

    def live_out(self, b, live_in):
        out = set()
        for e in self.out[b]:
            if self.conditions[e]:
                out.add(self.conditions[e][0])
            t = self.target(e)
            if t is None:
                continue
            merged = self.joined(t)
            out |= live_in[t] - merged
            out |= {self.incoming[v][e] for v in merged if e in self.incoming[v]}
        return out


__all__ = ["CONST", "PHI", "Graph", "RegionError", "content_digest", "graph_digest", "load"]
