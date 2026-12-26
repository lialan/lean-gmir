"""Search a proof or a counterexample for a function pair with sequential memory. Untrusted.

`compose` proposes a `MemoryComposition/v1` document. `refutation` proposes an entry state with one execution of the
new side. region_memory.py writes the Lean text of a proposal, and the kernel decides. A wrong proposal is
rejected there, so nothing here is trusted.

The planner follows both sides of a block from the top. The state is the relation of the registers (pairs
`old ⊑ new`) and the relation of the memories, computed as `MemRel` in GMIR/MemorySim.lean computes it. The old side
runs its pure instructions first. The new side then finds each of its values among the old registers. At an access
the planner tries the rules in a fixed order and goes back if the rest of the block has no proof.

The first search starts each block without facts about memory. If it finds no proof, a second search gives each block
the facts that all its incoming edges give (`MemRel.crosses` in GMIR/MemoryFlow.lean). An edge from a block that changes a
fact removes it, so a loop needs more than one round. A third search follows if a range with different bytes could lose its
root register. region_alias_search.py finds the alias facts, region_flow_search.py the facts that go through a PHI and the
facts of a value from two sources, region_weave_search.py the accesses with other sizes, region_summary.py the effect of a
complete region, and region_bulk_search.py the steps for the test of a copy. After such a test, the rest of the block has two
chains of steps.
"""
from copy import copy
from types import SimpleNamespace
from typing import NamedTuple

import region_alias_search as alias
import region_bulk_search as bulk
import region_float_memory_search as float_sites
import region_flow_search as flow
import region_edges
import region_float_memory
import region_free_search as free
import region_load_search as loads
import region_memory
import region_partial
import region_pointer
import region_summary as summaries
import region_unread
import region_weave_search as weaves
import symbolic
import symbolic_memory
from families.logic import inverted_guard
from region_alias_search import covers, resolve, store_of
from region_choice import Exhausted, is_site
from region_cycle import Transfer, read
from region_compose import literal, reads as operands
from region_float import is_fp
from region_core import evidence
from region_core.canon import RegionError, digest, expand
from region_core.contract import REFINES
from region_core.exec import POISON
from region_plan import constant_result
from region_core.schema import stamp
from region_program import LOCATIONS, admissible, can_trap, location, target, width

STEPS = 8000
# The steps after a first proof of a block that leaves a new difference of the memories, to find one that leaves none.
TIDY = 200
# The rules that keep a constant of the instructions that they take (`litsOf` in Lean). A certificate can read it.
CONSTANT = {"newOnly", "again", "sums", "certified"}


class Failure(Exception):
    """No proof was found. This says nothing about the pair."""


class Chain:
    """The steps of a block or of its rest, and the relations after them. With a test of a copy, `parts` has one chain for
    equal ranges and one for ranges without a common byte. Each of them goes to the end of the block. With `overlap`, a test
    of a copy, the old side is undefined after the steps, so the chain has no end."""

    def __init__(self, steps, pairs, mem, test=None, parts=(), overlap=None):
        self.steps, self.pairs, self.mem, self.test, self.parts, self.overlap = steps, pairs, mem, test, parts, overlap

    def ends(self):
        """The relations at the end of the block, one for each case."""
        return [e for p in self.parts for e in p.ends()] if self.test or self.overlap else [(self.pairs, self.mem)]

    def every(self):
        return [*self.steps, *(s for p in self.parts for s in p.every())]


def reads(inst):
    atoms = inst[2][3] if inst[2][0] == "op" else [inst[2]]
    return {(a[2], a[1]) for a in atoms if a[0] == "in"}


def used(inst):
    """The registers that an instruction of any kind reads."""
    if is_fp(inst):
        return {*operands(inst)}
    if inst[0] == "access":
        e = inst[1]
        out = {(e["aw"], e["addr"])} | ({(e["w"], e["reg"])} if e["kind"] == "store" else set())
        return out | ({(e["aw"], e["place"][2])} if e["place"][0] == "frame" else set())
    if not is_site(inst):
        return reads(inst)
    kind, *rest = inst
    return {"pick": set(), "freeze": {(rest[0], rest[-1])}, "anyext": {(rest[0], rest[-1])},
            "use": {(rest[0], rest[2]), (1, rest[-1])} if kind == "use" else set()}[kind]


def defined(inst):
    if is_fp(inst):
        return target(inst)
    if inst[0] == "access":
        return (inst[1]["w"], inst[1]["reg"]) if inst[1]["kind"] == "load" else None
    if is_site(inst):
        return (inst[2], inst[3]) if inst[0] == "anyext" else (inst[1], inst[2])
    return inst[0], inst[1]


# The relation of the memories. Each function is the function of the same name in GMIR/MemorySim.lean.


def root(facts, inst):
    w, _, e = inst
    if e[0] == "lit":
        return None, int(e[2], 16)
    if e[0] == "in":
        return resolve(facts, w, e[1])
    if e[1] == "G_ADD" and e[3][0][0] == "in":
        p, k = resolve(facts, w, e[3][0][1])
        if e[3][1][0] == "lit":
            return p, k + int(e[3][1][2], 16)
        q, j = resolve(facts, w, e[3][1][1])
        return (p, k + j) if q is None else (q, k + j) if p is None else None
    if e[0] == "op" and not can_trap(inst):
        # `Inst.fold`: a value from known constants. Without a constant for each operand the planner proposes none.
        known = {(v, q): resolve(facts, v, q) for v, q in reads(inst)}
        if all(p is None for p, _ in known.values()):
            value = constant_result(inst, {x: k % 2 ** x[0] for x, (_, k) in known.items()})
            return None if value in (None, POISON) else (None, value)
    return None


class Memory:
    """`MemRel`. `done` and `defs` hold positions (block, index) of old instructions. `conds` has the equations of branch
    conditions, (register, value), which are a part of `MemRel.defs`."""
    FIELDS = ("facts", "held", "dirty", "lost", "done", "defs", "bits", "parts", "aparts", "conds", "sites", "big")

    def __init__(self, facts=(), held=(), dirty=(), lost=(), done=(), defs=(), bits=(), parts=(), aparts=(), conds=(), sites=(), big=False):
        self.big = big
        self.sites = tuple(sites)
        self.facts, self.held, self.dirty, self.lost, self.done, self.defs, self.bits, self.parts, self.aparts, self.conds = map(
            tuple, (facts, held, dirty, lost, done, defs, bits, parts, aparts, conds))

    def key(self):
        return tuple(getattr(self, f) for f in self.FIELDS)

    def but(self, **changes):
        return Memory(**{f: changes.get(f, getattr(self, f)) for f in self.FIELDS})

    def forget(self, x, old):
        return self.but(
            facts=[f for f in self.facts if x not in ((f[0], f[1]), (f[0], f[2]))],
            held=[h for h in self.held if h[0][1] != x and x != (h[1], h[2])],
            done=[d for d in self.done if x not in address(old(d))],
            defs=[d for d in self.defs if x != defined(old(d)) and x not in reads(old(d))],
            bits=[r for r in self.bits if x != (r[0], r[1]) and r[2][0] != x],
            parts=[p for p in self.parts if p[0][1] != x and x != (p[1], p[2])],
            aparts=[a for a in self.aparts if x not in (a[0][1], a[2][1])],
            conds=[c for c in self.conds if x != (1, c[0])],
            sites=[s for s in self.sites if x not in {defined(old(s[:2])), *used(old(s[:2]))}])

    def free(self, x):
        return all(d[1] != x for d in self.dirty)

    def locate(self, e):
        p, k = resolve(self.facts, e["aw"], e["addr"])
        if e["place"][0] == "space":
            return store_of(e["place"]), None if p is None else (e["aw"], p), k % 2 ** e["aw"] if p is None else k, e["size"]
        q, j = resolve(self.facts, e["aw"], e["place"][2])
        if p != q:
            return None
        return store_of(e["place"]), None, (k + (2 ** e["aw"] - j % 2 ** e["aw"])) % 2 ** e["aw"], e["size"]

    def clean(self, e, old):
        store, span = store_of(e["place"]), self.locate(e)
        return store not in self.lost and all(
            d[0] != store or span is not None and alias.far(self, old, e, span, d) for d in self.dirty)

    def loaded(self, e, at, old):
        x, span, kept = (e["w"], e["reg"]), self.locate(e), self.forget((e["w"], e["reg"]), old)
        # A repeated load has the bits of the value that the memory still holds.
        again = next((h for h in self.held if span and h[0] == span and h[1] == e["w"]), None)
        fact = again and loads.row_fact(self.bits, e["w"], again[2])
        held = list(kept.held)
        if span and span[1] != x:
            # heldAt takes the first match. Keep the vector's actual lanes ahead of the
            # whole-range check so a scalar load gathers the same bits as their merge.
            held.insert(e.get("vectorParts", 0), (span, e["w"], e["reg"], False))
        return kept.but(bits=[*([(*x, fact)] if fact and fact[0] != x else []), *kept.bits],
                        held=held,
                        done=[*([at] if x not in address(("access", e)) else []), *kept.done])

    def stored(self, e, at, dirty, lost, old):
        span, store = self.locate(e), store_of(e["place"])
        return self.but(held=[*([(span, e["w"], e["reg"], True)] if span else []),
                              *(h for h in self.held if h[0][0] != store or span and alias.far(self, old, e, span, h[0]))],
                        dirty=dirty, lost=lost, done=[at, *self.done],
                        parts=[*([(span, e["w"], e["reg"], tuple(range(span[3])))] if span else []),
                               *(p for p in (alias.cut(self, old, e, p) for p in self.parts) if p[3])])

    def after(self, inst, at, old):
        kept = self.forget(defined(inst), old)
        kept = kept.but(bits=[*loads.row(inst, self.bits, defined(inst)), *kept.bits])
        if is_site(inst) or region_partial.on_edge(inst[2]):
            return kept     # The value of such an operation has two readings, and `MemRel.defs` states one.
        found = root(self.facts, inst)
        return kept.but(facts=[*([(inst[0], inst[1], *found)] if found and found[0] != inst[1] else []), *kept.facts],
                        defs=[*([at] if (inst[0], inst[1]) not in reads(inst) else []), *kept.defs])

    # The edges of GMIR/MemoryFlow.lean

    def taken(self, c, answer):
        return self.but(bits=[(1, c, (None, ("1" if answer else "0",))), *self.bits], conds=[(c, answer), *self.conds])

    def coarse(self, gone):
        """Complete stores in place of the ranges for which `gone` is true."""
        lost = {*self.lost, *(d[0] for d in self.dirty if gone(d))}
        return self.but(dirty=[d for d in self.dirty if d[0] not in lost], lost=sorted(lost))

    def leave(self, xs, old):
        out = self.coarse(lambda d: d[1] in xs)
        for x in sorted(xs):
            out = out.forget(x, old)
        return out

    def meet(self, other):
        """What both relations say."""
        lost = {*self.lost, *other.lost}
        keep = {p[:3]: p[3] for p in reversed(other.parts)}
        parts = [(*p[:3], tuple(i for i in p[3] if i in keep.get(p[:3], ()))) for p in self.parts]
        return Memory(big=self.big, dirty=[d for d in dict.fromkeys((*self.dirty, *other.dirty)) if d[0] not in lost], lost=sorted(lost),
                      parts=[p for p in parts if p[3]],
                      **{f: [x for x in getattr(self, f) if x in getattr(other, f)]
                         for f in ("facts", "held", "done", "defs", "bits", "aparts", "conds")})

    def document(self):
        span = weaves.document
        return dict(facts=[list(f) for f in self.facts], dirty=[span(s) for s in self.dirty], lost=list(self.lost),
                    held=[dict(span=span(s), w=w, v=v, exact=x) for s, w, v, x in self.held],
                    done=[list(x) for x in self.done], defs=[list(x) for x in self.defs],
                    conds=[dict(register=c, value=v) for c, v in self.conds],
                    bits=[dict(w=w, q=q, root=r and list(r), bits=" ".join(x if type(x) is str else f"b{x}" for x in b))
                          for w, q, (r, b) in self.bits],
                    parts=[dict(span=span(s), w=w, v=v, keep=list(k)) for s, w, v, k in self.parts],
                    aparts=[dict(l=span(l), la=la, d=span(d), da=da) for l, la, d, da in self.aparts])


def address(inst):
    e = inst[1]
    return {(e["aw"], e["addr"])} | ({(e["aw"], e["place"][2])} if e["place"][0] == "frame" else set())


class Planner:
    def __init__(self, graphs, request, records=(), regions=False, contexts=(), sides=None):
        """`contexts` has changed calculations with a certificate under facts (region_memory_facts.py).

        `sides` has other programs than the ones of the graphs.
        """
        # With `regions`, a complete region can be one step. `offered` says that the search had such a step.
        self.graphs, self.regions, self.offered = graphs, regions, False
        read, self.memory = region_memory.programs(graphs, request)
        sides = sides or read
        self.model = digest(request["memory"])
        self.old, self.new = sides["old"], sides["new"]
        # Integer summaries do not describe FP sites or their choices.
        if self.old.FLOATS:
            self.regions = False
        self.each = region_partial.needs_check(self.old, self.new)
        if self.each and self.old.FLOATS:
            region_float_memory.require_total(sides)
        if len(self.old.blocks) != len(self.new.blocks):
            raise Failure("the block counts differ")
        self.kill = max([n for p in sides.values() for n in p.names.values()], default=0) + 1
        self.spent = 0
        self.prefer_extend = set()
        # What each block reads, and the blocks that can run after it.
        self.reads = [[terminal(t).union(*map(used, insts)) for insts, t in p.blocks] for p in (self.old, self.new)]
        self.after = []
        for b in range(len(self.old.blocks)):
            seen, work = set(), [b]
            while work:
                for p in (self.old, self.new):
                    work += [t for t in targets(p.blocks[work[0]][1]) if t not in seen]
                    seen.update(work[1:])
                work.pop(0)
            self.after.append(seen)
        self.certified = [r for r in map(self.region, records) if r] + list(contexts)

    def region(self, row):
        """A changed calculation in one block with a certificate that `MemorySim.certified` can use, or None."""
        if row["status"] != "PROVED" or not row["certificate"] or row["rewrite"] != evidence.statement_name(row["certificate"]):
            return None
        found = self.place(row)
        return found and dict(found, context=None, certificate=row["certificate"])

    def place(self, row, whole=True):
        """The place of a changed region: its block, its instructions, its inputs and its outputs, or None.

        Without `whole`, the old instructions can be in other blocks and can have any kind. The result does not name them.
        """
        roots = [row["dag"]["outputs"][p["slot"]][0] for p in row["outputs"]] if row["dag"] else []
        if any(r[0] == "n" and row["dag"]["nodes"][r[1]][0] == "not" for r in roots):
            return None     # The statement about an exchanged branch needs another rule.
        places, blocks = {}, set()
        for side, prog in (("old", self.old), ("new", self.new)):
            starts = sorted(set(prog.where.values()))
            places[side] = []
            for index in expand(row["coveredIds"][side], len(self.graphs[side]["instrs"])):
                if (index, 0) not in prog.where:
                    if side == "old" and not whole:
                        continue
                    return None
                b, k = prog.where[index, 0]
                count = max(1, len(self.graphs[side]["instrs"][index]["defs"]))
                end = max(prog.where.get((index, count - 1), (b, k))[1] + 1,
                          next((x for a, x in starts if a == b and x > k), len(prog.blocks[b][0])))
                if side == "new" or whole:
                    blocks.add(b)
                    places[side] += range(k, end)
        if not whole and not blocks:
            # The region only removes code. Its place is the last block that defines one of its old outputs.
            home = {defined(i): b for b, (insts, _) in enumerate(self.old.blocks) for i in insts if defined(i)}
            outs = [self.port(p) for p in row["outputs"]]
            blocks = {home[o[:2]] for o in outs if o and o[:2] in home}
        if len(blocks) != 1:
            return None
        b, = blocks
        lists = {s: [p.blocks[b][0][k] for k in sorted(set(places[s]))] for s, p in (("old", self.old), ("new", self.new))}
        if any(is_site(i) or can_trap(i) for x in lists.values() for i in x):
            return None
        exits = sorted(row["outputs"], key=lambda p: p["slot"])
        ins, outs = ([self.port(p) for p in ports] for ports in (sorted(row["inputs"], key=lambda p: p["slot"]), exits))
        if None in ins or None in outs:
            return None
        slots = [p["slot"] for p in exits]
        # A constant from another part of the function is a literal in the certificate.
        consts = {}
        for s, prog, n in (("old", self.old, 1), ("new", self.new, 2)):
            table = {(i[0], i[1]): k for k, i in enumerate(prog.blocks[b][0]) if not is_site(i) and literal(i) is not None}
            read = {r for i in lists[s] for r in reads(i)} | {(o[0], o[n]) for o in outs}
            own = {defined(i) for i in lists[s]}
            consts[s] = sorted({table[r] for r in read - own if r in table})
        return dict(block=b, old=[(b, k) for k in sorted({*places["old"], *consts["old"]})], new=sorted(set(places["new"])),
                    needs=consts["new"],
                    ins=ins, outs=outs, slots=slots if len(set(slots)) < len(slots) else None)

    def port(self, p):
        """(width, old register, new register) of a port of a region, or None. A location serves both sides."""
        old, new = p["old"] or p["new"], p["new"] or p["old"]
        if (not p["old"] or not p["new"]) and not (old or "").startswith("entry/"):
            return None
        return (width(p["type"]), *(location(x[6:]) if x.startswith("entry/") else prog.names[x]
                                    for x, prog in ((old, self.old), (new, self.new))))

    def related(self, pairs, w, a, b):
        return (w, a, b) in pairs or a == b and a >= self.kill

    def partner(self, pairs, w, b):
        """The old registers that `b` stands for."""
        return [a for v, a, c in sorted(pairs) if (v, c) == (w, b)] + ([b] if b >= self.kill else [])

    def new_partners(self, pairs, w, a):
        """The new registers related to old register `a`, including implicit identity."""
        mates = {b for v, x, b in pairs if (v, x) == (w, a)}
        if a >= self.kill:
            mates.add(a)
        return sorted(mates)

    @staticmethod
    def write(pairs, old=(), new=(), outs=()):
        return frozenset(p for p in pairs if (p[0], p[1]) not in old and (p[0], p[2]) not in new) | frozenset(outs)

    def match(self, pairs, a, b):
        """The operands of two instructions with one operation and related operands, for `InstsSim.congr`, or None."""
        if a[0] != b[0] or a[2][0] != b[2][0] or a[2][0] == "op" and a[2][1] != b[2][1]:
            return None
        left, right = ([x[2]] if x[2][0] != "op" else x[2][3] for x in (a, b))
        one, two = [], []
        if len(left) != len(right):
            return None
        for x, y in zip(left, right):
            if x[0] != y[0]:
                return None
            if x[0] == "lit":
                if x != y:
                    return None
                continue
            if x[2] != y[2] or not self.related(pairs, x[2], x[1], y[1]):
                return None
            one.append(x[1])
            two.append(y[1])
        return dict(left=one, right=two)

    def twin(self, pairs, one, two):
        if any(one[k] != two[k] for k in ("aw", "size", "w")) or one["align"] % two["align"] or \
                not self.related(pairs, one["aw"], one["addr"], two["addr"]) or one["place"][:2] != two["place"][:2]:
            return False
        return one["place"][0] == "space" or self.related(pairs, one["aw"], one["place"][2], two["place"][2])

    # One block

    def block(self, b, pairs, memory):
        """The steps of one block and the relations at its end: a `Chain`."""
        olds, news = self.old.blocks[b][0], self.new.blocks[b][0]
        told, tnew = self.old.blocks[b][1], self.new.blocks[b][1]
        exchanged = region_edges.exchanged(told, tnew)
        live = [terminal(tnew).union(*(self.reads[1][c] for c in self.after[b]))]
        for inst in reversed(news):
            live.append(live[-1] | used(inst))
        live.reverse()
        needed = [terminal(told).union(*(self.reads[0][c] for c in self.after[b]))]
        for inst in reversed(olds):
            needed.append(needed[-1] | used(inst))
        needed.reverse()

        def old(at):
            return self.old.blocks[at[0]][0][at[1]]

        def prune(found, j):
            return frozenset(p for p in found if (p[0], p[2]) in live[j])

        # The constants of the new side that a certificate can read.
        read = {k for r in self.certified if r["block"] == b for k in (*r["needs"], *r["new"]) if literal(news[k]) is not None}

        def drops(j, size):
            return any(k in read for k in range(j, j + size))

        def options(i, j, found, mem):
            """The steps of `proposals` without those that lose a constant of a certificate."""
            return (x for x in proposals(i, j, found, mem) if x[0]["rule"] in CONSTANT or not drops(j, x[0]["new"]))

        def proposals(i, j, found, mem):
            """Yield (step, next state) in the order of preference."""
            a, c = olds[i] if i < len(olds) else None, news[j] if j < len(news) else None

            def step(rule, di, dj, after, memory, **fields):
                # The rules of the stores keep the relation of the registers.
                after = after if after is found else prune(after, j + dj)
                return dict(rule=rule, old=di, new=dj, **fields), (i + di, j + dj, after, memory)
            if exchanged and i == len(olds) and j + 2 == len(news):
                r = inverted_guard(news[j:], tnew[1])
                if r is not None and self.related(found, 1, told[1], r):
                    yield step("invert", 0, 2, self.write(found, new=list(map(defined, news[j:]))), mem)
                    return
            # A value from two sources is its own root. The rule needs the operands, so it comes before anything else.
            fact = flow.merged(olds[i - 1], lambda w, q: loads.row_fact(mem.bits, w, q)) if (b, i - 1) in mem.defs else None
            if fact and not any((w, q) == fact[0] for w, q, _ in mem.bits):
                yield step("merge", 0, 0, found, mem.but(bits=[(*fact[0], fact), *mem.bits]), of=[b, i - 1])
                return
            more = alias.learn(mem, old, a[1] if a is not None and a[0] == "access" else None)
            if more:
                yield step("learn", 0, 0, found, more)
                return
            more = bulk.distant(mem, old, a[1] if a is not None and a[0] == "access" else None)
            if more:
                yield step("distant", 0, 0, found, more[1], test=more[0])
                return
            gone = next((h for h in mem.held if h[3] and h[0] in mem.dirty and self.poisoned(mem, old, h[1], h[2])), None)
            if gone:
                yield step("fade", 0, 0, found, mem.but(dirty=[d for d in mem.dirty if d != gone[0]]), span=weaves.document(gone[0]),
                           same=[list(gone[1:3])])
                return
            gone = free.faded(mem, old)
            if gone:
                yield step("fadeBytes", 0, 0, found, mem.but(dirty=[d for d in mem.dirty if d != gone]), value=free.DEPTH,
                           span=weaves.document(gone))
                return
            more = self.implied(found, mem, live[j])
            if more:
                yield step("sums", 0, 0, found | {(w, x, y) for w, x, _, y in more}, mem, outs=[list(o) for o in more])
                return
            more = loads.implied(sorted(found), mem, live[j], needed[i])
            if more:
                yield step("known", 0, 0, found | set(more), mem, outs=[list(o) for o in more])
                return
            size = summaries.tail(olds, i, news, j) if self.regions else 0
            if size:
                part, xs = olds[i:i + size], summaries.outputs(olds[i:i + size])
                self.offered = True
                yield step("region", size, 0, self.write(found, set(xs)), summaries.region(mem, part, old))
            yield from proved(step, found, mem, j)
            plain = a is not None and not is_site(a)
            # Only `EachMemory.pair` has a theorem for such an operation of the new side (GMIR/MemoryReading.lean). So the old
            # one waits for it, while the new side has other instructions.
            waits = self.each and [x is not None and not is_site(x) and not region_partial.settled(dict(old=[], new=[x]))
                                   for x in (a, c)]
            if waits and all(waits) and mem.free(defined(a)) and (ins := self.match(found, a, c)) is not None:
                yield step("pair", 1, 1, self.write(found, [defined(a)], [defined(c)], [(a[0], a[1], c[1])]),
                           mem.after(a, (b, i), old), **ins)
                return
            if plain and a[1] < LOCATIONS and not (waits and waits[0] and not waits[1] and c is not None):
                x = defined(a)
                if mem.free(x) and (test := bulk.tested(a)) and test[2] != x[1]:
                    after = mem.after(a, (b, i), old)
                    yield step("passed", 1, 0, self.write(found, [x]), after.but(bits=[(1, test[2], (None, ("1",))), *after.bits]))
                    return
                if mem.free(x):
                    yield step("oldOnly", 1, 0, self.write(found, [x]), mem.after(a, (b, i), old))
                return
            # A target copy can prune the mate needed by recanon. Leave
            # unmatched sites until after copies that can pair their inputs.
            if self.old.FLOATS and (c is None or not is_fp(c)):
                yield from float_sites.recanon(self, step, found, mem, a, old)
            if c is not None and not is_site(c) and c[1] < LOCATIONS and (test := bulk.tested(c)):
                for x in self.partner(found, 1, test[2]):
                    if alias.truth(mem, x) is True:
                        yield step("safe", 0, 1, self.write(found, (), [defined(c)]), mem, value=x)
                        return
            if c is not None and not is_site(c) and c[1] < LOCATIONS and not can_trap(c):
                # The rule `sums` needs the constants of a sum among its own instructions. So a constant that has a partner can
                # still be the start of a longer part.
                y, constant, whole = defined(c), literal(c) is not None, False
                for at in mem.defs if not (waits and waits[1]) else ():
                    d = old(at)
                    ins = None if can_trap(d) else self.match(found, d, c)
                    if ins is not None:
                        out = d[0], d[1], c[1]
                        yield step("again", 0, 1, self.write(found, (), [y], [out]), mem, of=list(at), outs=[list(out)],
                                   **ins)
                        if not constant:
                            return
                        break
                least = 1
                while sums := self.sums(found, mem, news, j, least):
                    size, outs = sums
                    ys = [defined(x) for x in news[j:j + size]]
                    yield step("sums", 0, size, self.write(found, (), ys, [(w, a, y) for w, a, _, y in outs]), mem,
                               outs=[list(o) for o in outs])
                    whole |= literal(news[j + size - 1]) is None
                    if whole and not constant:
                        return
                    least = size + 1
                if whole:
                    return
            if a is not None and c is not None:
                more = free.wanted(mem, old, a, c, lambda *x: self.related(found, *x))
                if more:
                    yield step("dead", 0, 0, found | {more}, mem, value=free.DEPTH, outs=[list(more)])
                yield from both(step, found, mem, a, c, i)
            if self.old.FLOATS:
                yield from float_sites.steps(self, step, found, mem, a, c, (b, i), old)
            more = free.entering(mem, old, edges, lambda *x: self.related(found, *x)) if a is None and c is None else ()
            if more:
                yield step("dead", 0, 0, found | set(more), mem, value=free.DEPTH, outs=[list(o) for o in more])
            insts = loads.chunk(news, j, can_trap)
            for size, outs in loads.known(sorted(found), mem, insts):
                ys = [defined(x) for x in insts[:size]]
                yield step("known", 0, size, self.write(found, (), ys, outs), mem, outs=[list(o) for o in outs])
                if size == 1 and not drops(j, size):
                    return
            if a is not None and a[0] == "anyext":
                x = defined(a)
                if mem.free(x):
                    for size, reg in weaves.choose(found, mem, old, a, news[j:], can_trap):
                        ys = [defined(y) for y in news[j:j + size]]
                        yield step("weaveChoose", 1, size, self.write(found, [x], ys, [(*x, reg)]),
                                   mem.forget(x, old), first=weaves.DEPTH, value=reg)
                yield from choose(step, found, mem, a, insts, live[j])
            elif a is not None and a[0] != "access" and is_site(a) and not is_fp(a) and mem.free(defined(a)):
                yield step("forgetChoice", 1, 0, self.write(found, [defined(a)]), mem.after(a, (b, i), old))
            if a is not None and a[0] == "access":
                if a[1]["kind"] == "store":
                    if bulk.rewrites(mem, a[1]):
                        yield step("rewrite", 1, 0, found, mem.stored(a[1], (b, i), mem.dirty, mem.lost, old))
                    for size, first, outs, after in bulk.between(found, mem, old, (b, i), a[1], news, j, live, can_trap):
                        ys = [x for x in map(defined, news[j:j + size]) if x]
                        yield step("between", 1, size, self.write(found, (), ys, outs), after, value=weaves.DEPTH, first=first,
                                   outs=[list(o) for o in outs])
                yield from alone(step, found, mem, a[1], i, j)
            if c is not None and c[0] == "access":
                yield from again(step, found, mem, c[1])
                yield from narrow(step, found, mem, c[1], loads.chunk(news, j + 1, can_trap))
            more = weaves.implied(found, mem, old, live[j], needed[i])
            if more:
                yield step("weave", 0, 0, found | set(more), mem, value=weaves.DEPTH, outs=[list(o) for o in more])
            for kind, *rest in weaves.steps(found, mem, old, news, j, live, can_trap) if c is not None else ():
                if kind == "split":
                    parts = [*(alias.byte(rest[0], k) for k in range(rest[0][3])), *(d for d in mem.dirty if d != rest[0])]
                    yield step("split", 0, 0, found, mem.but(dirty=parts), span=weaves.document(rest[0]))
                    return
                size, outs, after = rest
                ys = [defined(x) for x in news[j:j + size]]
                yield step("weave", 0, size, self.write(found, (), ys, outs), after, value=weaves.DEPTH,
                           outs=[list(o) for o in outs])
            if c is not None and not is_site(c) and c[1] < LOCATIONS and not can_trap(c):
                yield step("newOnly", 0, 1, self.write(found, (), [defined(c)]), mem)
            elif c is not None and c[0] != "access" and is_site(c) and not is_fp(c):
                yield step("newSite", 0, 1, self.write(found, (), [defined(c)]), mem)

        def proved(step, found, mem, j):
            """The changed calculations with a certificate that can be the next step."""
            for r in self.certified:
                rest = [k for k in r["new"] if k >= j]
                context = r["context"]
                if r["block"] != b or any(k < j and literal(news[k]) is None for k in r["new"]) or not {
                        *r["old"]} <= {tuple(x) for x in mem.defs} or any(k >= j for k in r["needs"]) or \
                        context and not {tuple(x) for x in context["conds"]} <= set(mem.conds):
                    continue
                rest = rest if any(literal(news[k]) is None for k in rest) else []
                size = rest[-1] + 1 - j if rest else 0
                # Another constant between the instructions of the region does not change its values.
                if rest and rest[0] != j or any(is_site(news[k]) or k not in rest and literal(news[k]) is None
                                                for k in range(j, j + size)):
                    continue
                if not all(self.related(found, *x) for x in r["ins"]):
                    continue
                if not size and all(x in found or (x[0], x[2]) not in live[j] for x in r["outs"]):
                    continue
                before = [k for k in r["new"] if k < j]
                constants = [(*defined(news[k]), literal(news[k])) for k in sorted({*r["needs"], *before})]
                yield step("certified", 0, size, self.write(found, (), [defined(x) for x in news[j:j + size]], r["outs"]), mem,
                           ins=[list(x) for x in r["ins"]], outs=[list(x) for x in r["outs"]], certificate=r["certificate"],
                           constants=[list(x) for x in constants], **{"from": [list(x) for x in r["old"]]},
                           **(dict(slots=r["slots"]) if r["slots"] else {}),
                           **(dict(context=dict(conds=[dict(register=c, value=v) for c, v in context["conds"]],
                                                base=[list(x) for x in context["base"]])) if context else {}))

        def both(step, found, mem, a, c, i):
            if a[0] == c[0] == "access":
                e, f = a[1], c[1]
                if e["kind"] != f["kind"] or not self.twin(found, e, f):
                    return
                if e["kind"] == "store" and not self.related(found, e["w"], e["reg"], f["reg"]) and \
                        self.poisoned(mem, old, e["w"], e["reg"]):
                    out = e["w"], e["reg"], f["reg"]
                    yield step("poison", 0, 0, found | {out}, mem, outs=[list(out)])
                span = mem.locate(e)
                if e["kind"] == "load":
                    x, y = (e["w"], e["reg"]), (f["w"], f["reg"])
                    if mem.clean(e, old) and mem.free(x):
                        yield step("load", 1, 1, self.write(found, [x], [y], [(e["w"], e["reg"], f["reg"])]),
                                   mem.loaded(e, (b, i), old))
                elif self.related(found, e["w"], e["reg"], f["reg"]):
                    dirty = [d for d in mem.dirty if not (span and covers(span, d))]
                    yield step("store", 1, 1, found, mem.stored(e, (b, i), dirty, mem.lost, old))
            elif is_site(a) and is_site(c) and "access" not in (a[0], c[0]) and not is_fp(a) and not is_fp(c):
                x, y = defined(a), defined(c)
                good = a[0] == c[0] and x[0] == y[0] and mem.free(x)
                if a[0] in ("freeze", "anyext"):
                    good = good and a[1] == c[1] and self.related(found, a[1], a[-1], c[-1])
                elif a[0] == "use":
                    good = good and self.related(found, a[1], a[3], c[3]) and self.related(found, 1, a[4], c[4])
                if good:
                    yield step("site", 1, 1, self.write(found, [x], [y], [(x[0], x[1], y[1])]), mem.after(a, (b, i), old))
            elif not is_site(a) and not is_site(c) and defined(a) == defined(c) and not can_trap(c) and \
                    mem.free(defined(a)):
                ins = self.match(found, a, c)
                if ins is not None:
                    out = a[0], a[1], c[1]
                    yield step("pair", 1, 1, self.write(found, [defined(a)], [defined(c)], [out]),
                               mem.after(a, (b, i), old), **ins)

        def choose(step, found, mem, a, insts, alive):
            """An extension without a rule on the old side."""
            x = defined(a)
            if not mem.free(x):
                return
            for size, b, row, outs in loads.choose(sorted(found), mem, a, insts, alive):
                kept = mem.forget(x, old)
                yield step("choose", 1, size, self.write(found, [x], [defined(y) for y in insts[:size]], [(*x, b), *outs]),
                           kept.but(bits=[*row, *kept.bits]), value=b, outs=[list(o) for o in outs])
            kept = mem.forget(x, old)
            for high, row in free.fills(mem, a):
                yield step("fill", 1, 0, self.write(found, [x]), kept.but(bits=[*row, *kept.bits]),
                           value=int(high) if type(high) is str else high + 2)
            yield step("forgetSite", 1, 0, self.write(found, [x]), kept.but(bits=[*loads.row(a, mem.bits, x), *kept.bits]))

        def narrow(step, found, mem, f, insts):
            """A new load that reads fewer bytes than an old load at its address."""
            for at in mem.done if f["kind"] == "load" else ():
                g = old(at)[1]
                span = mem.locate(g)
                if g["size"] <= f["size"] or not span or not self.twin(found, g, dict(f, size=g["size"], w=g["w"])) or \
                        not mem.clean(g, old):
                    continue
                for s, w, v, _ in mem.held:
                    if s == span and w == g["w"]:
                        for size, outs in loads.narrow(sorted(found), mem, (w, v), f, insts):
                            ys = [(f["w"], f["reg"]), *map(defined, insts[:size])]
                            yield step("narrow", 0, 1 + size, self.write(found, (), ys, outs), mem, of=list(at), value=v,
                                       outs=[list(o) for o in outs])

        def alone(step, found, mem, e, i, j):
            span = mem.locate(e)
            if e["kind"] == "store":
                dirty, gone = (([span, *mem.dirty], mem.lost) if span else (mem.dirty, [store_of(e["place"]), *mem.lost]))
                yield step("oldStore", 1, 0, found, mem.stored(e, (b, i), dirty, gone, old))
                return
            x = e["w"], e["reg"]
            if not mem.free(x):
                return
            values = [v for s, w, v, _ in mem.held if s == span and w == e["w"]] if span else []
            same = [[v, c] for w, v, c in sorted(found) if w == e["w"] and v in values and v != e["reg"]]
            outs = [(e["w"], e["reg"], c) for c in dict.fromkeys(c for _, c in same)]
            yield step("oldLoad", 1, 0, self.write(found, [x], (), outs), mem.loaded(e, (b, i), old), same=same)

        def again(step, found, mem, f):
            for at in mem.done:
                g = old(at)[1]
                span = mem.locate(g)
                if not span or not self.twin(found, g, f):
                    continue
                for s, w, v, exact in mem.held:
                    if s != span or w != g["w"]:
                        continue
                    if f["kind"] == "load" and mem.clean(g, old):
                        out = f["w"], v, f["reg"]
                        yield step("newLoad", 0, 1, self.write(found, (), [(f["w"], f["reg"])], [out]), mem, of=list(at), value=v)
                        return
                    if f["kind"] == g["kind"] == "store" and exact and self.related(found, w, v, f["reg"]):
                        dirty = [d for d in mem.dirty if not covers(span, d)]
                        yield step("newStore", 0, 1, found, mem.but(dirty=dirty), of=list(at), value=v)
                        return

        def closed(found, mem, last):
            """The part of `memoryTermOK` that does not depend on the next blocks."""
            if told[0] != tnew[0]:
                return False
            if exchanged:
                return last and last["rule"] == "invert"
            if told[0] == "ret":
                hidden = {16 + k for k, f in enumerate(self.memory["frames"]) if not f["observed"]}
                return told[1] == tnew[1] and len(told[2]) == len(tnew[2]) and all(
                    v == w and (r == s or max(r, s) < LOCATIONS) and self.related(found, w, r, s)
                    for (v, r), (w, s) in zip(told[2], tnew[2])) and {*mem.lost, *(d[0] for d in mem.dirty)} <= hidden
            return told[0] == "br" and told[1] == tnew[1] or told[0] == "brcond" and self.related(
                found, 1, told[1], tnew[1]) and (told[2], told[4]) == (tnew[2], tnew[4])

        def rest_of(start):
            """The steps from the state `start` to the end of the block: a `Chain`."""
            path, tried, spare, limit = [(None, start, options(*start))], set(), None, STEPS
            while path:
                last, state, rest = path[-1]
                if last and last["rule"] == "passed" and (x := bulk.copy_test(state[3], old, bulk.tested(olds[state[0] - 1])[2])):
                    # The ranges of the copy are equal or have no common byte. The rest of the block has a proof for each case.
                    parts = [rest_of((*state[:3], mem)) for mem in bulk.cases(x, state[3])]
                    return Chain([(row, s) for row, s, _ in path[1:]], state[2], state[3], x, parts)
                x = free.overlaps(state[3], old, olds[state[0]]) if state[0] < len(olds) else None
                if x:
                    return Chain([(row, s) for row, s, _ in path[1:]], state[2], state[3], overlap=x)
                if state[0] == len(olds) and state[1] == len(news) and closed(*state[2:], last):
                    # The next blocks can need an equality or a fact that no instruction of this block needs. `options` gives it
                    # as a step, and such a step takes no instruction.
                    more = None if told[0] == "ret" or exchanged else next(rest, None)
                    if more is None or (*more[1][:3], more[1][3].key()) in tried:
                        found = Chain([(row, s) for row, s, _ in path[1:]], state[2], state[3])
                        if told[0] == "ret" or {*state[3].lost, *state[3].dirty} <= before:
                            return found
                        if spare is None:
                            spare, limit = found, self.spent + TIDY
                        path.pop()
                        continue
                    tried.add((*more[1][:3], more[1][3].key()))
                    path.append((*more, options(*more[1])))
                    continue
                self.spent += 1
                if spare and self.spent > min(limit, STEPS):
                    return spare
                if self.spent > STEPS:
                    raise Failure("the search has a limit")
                for proposal, after in rest:
                    key = *after[:3], after[3].key()
                    if key not in tried:
                        tried.add(key)
                        path.append((proposal, after, options(*after)))
                        break
                else:
                    path.pop()
            if spare:
                return spare
            raise Failure(f"block {b} has no proof with these rules")
        before, edges = {*memory.lost, *memory.dirty}, self.edges(b)
        return rest_of((0, 0, prune(pairs, 0), memory))

    @staticmethod
    def poisoned(mem, old, w, q):
        """`MemRel.poisoned` in GMIR/MemoryVector.lean."""
        root_, _ = resolve(mem.facts, w, q)
        for i in map(old, mem.defs):
            if root_ is not None and defined(i) == (w, root_) and i[2][0] == "op" and i[2][1] == "G_SHL" and i[2][3][1][0] == "in":
                _, k, v = i[2][3][1]
                base, c = resolve(mem.facts, v, k)
                if base is None and c % 2 ** v >= w:
                    return True
        return False

    def implied(self, pairs, mem, live):
        """Outputs of `MemorySim.sums` without a new instruction: an old register that is equal to a related one."""
        out = []
        for w, a, root_a, k in mem.facts:
            for v, x, y in sorted(pairs):
                if v == w and x != a and (w, y) in live and (w, a, y) not in pairs:
                    r, j = resolve(mem.facts, w, x)
                    if r == root_a and (j - k) % 2 ** w == 0:
                        out.append((w, a, x, y))
        return list({(o[0], o[1], o[3]): o for o in out}.values())

    def sums(self, pairs, mem, news, j, least=1):
        """The first new values from `j`, at least `least`, that are a root plus a constant: (number of instructions, outputs), or None."""
        facts, rows = [], []
        for inst in news[j:]:
            if is_site(inst) or inst[1] >= LOCATIONS or not (found := root(facts, inst)):
                break
            facts.insert(0, (inst[0], inst[1], *found))
            rows.append(inst)
        for size in range(least, len(rows) + 1):
            chunk, outs = rows[:size], []
            facts = []
            for inst in chunk:
                facts.insert(0, (inst[0], inst[1], *root(facts, inst)))
            own = {(x[0], x[1]) for x in chunk}
            for w, q, p, k in facts:
                if (w, p) in own:
                    continue
                known = dict.fromkeys(x[1] for x in mem.facts if x[0] == w)
                for v in [0] if p is None else self.partner(pairs, w, p):
                    r, j0 = (None, 0) if p is None else resolve(mem.facts, w, v)
                    a = next((a for a in [*known, v] if (t := resolve(mem.facts, w, a))[0] == r
                              and (t[1] - j0 - k) % 2 ** w == 0 and (p is not None or a in known)), None)
                    if a is not None:
                        outs.append((w, a, v, q))
            # Take the shortest part whose last value has a partner. The other values can have none.
            if any(o[3] == chunk[-1][1] for o in outs):
                return size, outs
        return None

    # The complete function

    def edges(self, b):
        """(target, PHIs of the old side, PHIs of the new side, (condition, its value) or None)."""
        told, tnew = self.old.blocks[b][1], self.new.blocks[b][1]
        if told[0] == "br":
            return [(told[1], told[2], tnew[2], None)]
        if region_edges.exchanged(told, tnew):
            return [(told[2], told[3], tnew[5], (told[1], True)),
                    (told[4], told[5], tnew[3], (told[1], False))]
        return [(told[2], told[3], tnew[3], (told[1], True)),
                (told[4], told[5], tnew[5], (told[1], False))] if told[0] == "brcond" else []

    def written_after(self, b):
        """The old registers that an instruction can write after the entry of the block `b`."""
        seen, work = set(), [b]
        while work:
            if (at := work.pop()) not in seen:
                seen.add(at)
                work += [t for t, *_ in self.edges(at)]
        return {x for at in seen for x in (*map(defined, self.old.blocks[at][0]), *(p[:2] for e in self.edges(at) for p in e[1]))}

    def cross(self, pairs, xs, ys):
        outs = {(x[0], x[1], y[1]) for x in xs for y in ys if x[0] == y[0] and (
            x[2][0] == y[2][0] == "in" and self.related(pairs, x[0], x[2][1], y[2][1])
            or x[2][0] == y[2][0] == "lit" and x[2] == y[2])}
        return self.write(pairs, {x[:2] for x in xs}, {y[:2] for y in ys}, outs)

    def solve(self, carry, rooted=False):
        """The relations at the entry of each block and the steps. With `carry`, facts about memory go to the next blocks.

        A range needs its root. With `rooted`, a range whose root a later instruction can write becomes a complete store.
        """
        self.spent, self.unrooted = 0, False
        self.first_failure = None
        self.prefer_extend.clear()
        try:
            return self._solve(carry, rooted)
        except Failure:
            if not self.old.FLOATS or self.spent >= STEPS:
                raise
            # A twin can close a predecessor but leave a successor without the truncated value.
            # Retry once with fresh edge relations and the remaining search budget.
            for b, plan in enumerate(self.reached[1]):
                if plan and self.at[0] in self.after[b]:
                    self.prefer_extend.update((b, i) for i in float_sites.missed_trips(self.old.blocks[b][0], plan))
            if not self.prefer_extend:
                raise
            # Contextual goals may be needed at either failure, with different entry relations.
            self.first_failure = self.at, self.reached
        return self._solve(carry, rooted)

    def _solve(self, carry, rooted):
        size = len(self.old.blocks)
        gamma, entry, plans, rounds = [None] * size, [None] * size, [None] * size, [0] * size
        again = [self.written_after(b) for b in range(size)]
        gamma[0], entry[0], work = frozenset(), Memory(big=self.old.big), [0]
        self.reached = gamma, plans

        def old(at):
            return self.old.blocks[at[0]][0][at[1]]
        while work:
            b = work.pop(0)
            rounds[b] += 1
            self.at = b, gamma[b]       # After a Failure this is the block without a proof.
            plans[b] = self.block(b, gamma[b], entry[b])
            edges = list(self.edges(b))
            for pairs, mem in plans[b].ends():
                if mem.sites:
                    mem = mem.but(sites=())  # Site facts hold in one block.
                for target, xs, ys, condition in edges:
                    # The rules of the stores keep a relation as it is, so a pair that no later block reads goes away here.
                    live = self.reads[1][target].union(*(self.reads[1][c] for c in self.after[target]))
                    after = frozenset(p for p in self.cross(pairs, xs, ys) if (p[0], p[2]) in live)
                    if target == 0 or not carry:
                        # Nothing is known at the entry of the function, also if an edge leads there.
                        facts = Memory(big=self.old.big, lost=mem.coarse(lambda d: True).lost)
                    else:
                        facts = flow.cross(mem.taken(*condition) if condition else mem, xs, old, root)
                        # After some rounds, take the complete stores: then the rounds have an end.
                        facts = facts.coarse(lambda d: rounds[target] > 3)
                        self.unrooted |= any(d[1] in again[target] for d in facts.dirty)
                        if rooted:
                            facts = facts.coarse(lambda d: d[1] in again[target])
                    if target == 0:
                        after = frozenset()
                    merged = after if gamma[target] is None else gamma[target] & after
                    known = facts if entry[target] is None else flow.meet(entry[target], facts, {x[:2] for x in xs})
                    if merged != gamma[target] or entry[target] is None or known.key() != entry[target].key():
                        gamma[target], entry[target] = merged, known
                        if target not in work:
                            work.append(target)
        for b in range(size):
            if plans[b] is None:
                # No path leads to this block, but the theorem has a proof for each block.
                gamma[b], entry[b] = frozenset(), Memory(big=self.old.big)
                plans[b] = self.block(b, gamma[b], entry[b])
        return gamma, entry, plans

    def document(self, carry=False, rooted=False):
        gamma, entry, plans = self.solve(carry, rooted)
        if not any(p.overlap or any(row["rule"] in ("known", "narrow", "choose", "learn", "weave", "between", "passed", "safe", "fill")
                                    for row, _ in p.every()) for p in plans):
            # No step needs a fact about bits, and a relation can always say less. Only a test of a copy gives a block two chains.
            plans = [Chain([(row, (*s[:3], s[3].but(bits=()))) for row, s in p.steps if row["rule"] != "merge"], p.pairs, p.mem)
                     for p in plans]
            entry = [m.but(bits=()) for m in entry]
        relations, memories = {}, {}

        def index(table, key):
            return table.setdefault(key, len(table))
        # A relation at the start of a block has no constant. In a block it has those that a certificate reads.
        starts, facts = [index(relations, (g, ())) for g in gamma], [index(memories, m.key()) for m in entry]

        def chain_of(p, rows, read):
            # In a pure suffix before a return only sums can read address facts.
            # Keep all differences of observable memory and let Lean check each weakening.
            suffix = len(p.steps)
            if not p.test and not p.overlap and self.old.blocks[b][1][0] == "ret":
                while suffix and p.steps[suffix - 1][0]["rule"] in (
                        "oldOnly", "newOnly", "pair", "site", "newSite", "forgetChoice", "sums"):
                    suffix -= 1

            def memory(i, m):
                if i >= suffix:
                    return Memory(facts=m.facts, dirty=m.dirty, lost=m.lost, big=m.big)
                return m.but(sites=())

            out = dict(steps=[dict(step, to=index(relations, (s[2], tuple(x for x in rows[:s[1]] if x in read))),
                                   memory=index(memories, memory(i, s[3]).key())) for i, (step, s) in enumerate(p.steps)])
            if p.overlap:
                out["overlap"] = p.overlap
            if p.test:
                begins = [index(memories, m.but(sites=()).key()) for m in bulk.cases(p.test, p.mem)]
                out["cases"] = dict(zip(("same", "apart"), (dict(memory=m, chain=chain_of(x, rows, read))
                                                            for m, x in zip(begins, p.parts))), test=p.test)
            return out
        blocks = []
        for b, p in enumerate(plans):
            read = {tuple(x) for step, _ in p.every() for x in step.get("constants", ())}
            rows = [(*defined(i), literal(i)) if not is_site(i) and literal(i) is not None else None for i in self.new.blocks[b][0]]
            blocks.append(chain_of(p, rows, read))
        return stamp("MemoryComposition/v1", conclusion=REFINES, model=self.model,
                     graphs={s: digest(self.graphs[s]) for s in ("old", "new")},
                     relations=[[list(p) for p in sorted(r)] for r, _ in relations],
                     constants=[[list(x) for x in c] for _, c in relations],
                     memories=[Memory(*k).document() for k in memories],
                     gamma=starts, entry=facts, blocks=blocks)


def targets(term):
    return {"br": term[1:2], "brcond": term[2:5:2]}.get(term[0], ())


def terminal(term):
    if term[0] == "ret":
        return set(map(tuple, term[2]))
    phis = term[2] if term[0] == "br" else [*term[3], *term[5]]
    return {r for i in phis for r in reads(i)} | ({(1, term[1])} if term[0] == "brcond" else set())


def compose(graphs, request, records=(), contexts=()):
    """Return a proof proposal. `records` are the instance records of the regions, and `contexts` is as in `Planner`.

    Raises Failure or region_program.Unsupported.
    """
    from families.loads import packing
    sides, _ = region_memory.programs(graphs, request)
    region_memory.require_proof_scope(graphs, sides)
    if contexts:
        # The search without them had no proof (region_memory_facts.py).
        return search(graphs, request, records, contexts)
    if records and Planner(graphs, request, records).certified:
        try:
            return search(graphs, request, records)
        except Failure:
            # The steps of a certificate can use the search limit, and their constants exclude other steps.
            pass
    try:
        return search(graphs, request)
    except Failure as exc:
        if not region_partial.needs_check(*sides.values()) and packing.plan(sides, request):
            return packing.document(graphs, sides, request)
        # Alignment constrains readable addresses in a refutation. It does
        # not establish defined contents for additional observable lanes.
        if len(sides["old"].found) == len(sides["new"].found) == 1:
            a, b = (next(iter(sides[key].found.values())) for key in ("old", "new"))
            if (a["kind"] == b["kind"] == "load" and a["place"] == b["place"] and
                    "lanes" in a and "lanes" in b and a["size"] < b["size"] <= a["align"]):
                raise Failure(f"{exc}; widened vector load {a['size']} to {b['size']} bytes: "
                              f"alignment does not establish defined padding or read permission "
                              f"for bytes [{a['size']}, {b['size']})") from exc
        raise


def search(graphs, request, records=(), contexts=(), sides=None):
    """`sides` is as in `Planner`. Such a proof has no step for a complete region."""
    failed, unrooted = None, False
    for carry, rooted in ((False, False), (True, False), (True, True)):
        if rooted and not unrooted:
            break
        for regions in (False,) if sides else (True, False):
            planner = Planner(graphs, request, records, regions, contexts, sides)
            if carry and len(planner.old.blocks) == 1:
                raise failed
            try:
                doc = planner.document(carry, rooted)
                try:
                    doc["edgeProofs"] = region_edges.obligations(planner.old, planner.new)
                except RegionError as exc:
                    raise Failure(str(exc)) from exc
                return doc
            except Failure as exc:
                failed = exc
            unrooted |= planner.unrooted
            # A step for a region forgets what its loads gave, and another block can need it.
            if not planner.offered:
                break
    raise failed


# Counterexamples


def merge(rows):
    """Permission rows (store, first byte, length, level) from single accesses. The higher level wins."""
    level = {}
    for store, at, size, need in rows:
        for i in range(size):
            level[store, at + i] = max(level.get((store, at + i), 0), need)
    out = []
    for (store, at), need in sorted(level.items()):
        last = out[-1] if out else None
        if last and last[0] == store and last[1] + last[2] == at and last[3] == need:
            last[2] += 1
        else:
            out.append([store, at, 1, need])
    return out


def through(graphs, request, old):
    """(program, fields of the witness): a program with one result for each large choice of `old`, if a proof shows that `old`
    refines it. Without a proof this is `old` and no field."""
    sites = region_unread.large(old.blocks, 8)
    if not sites:
        return old, {}
    mid = copy(old)
    mid.blocks = region_unread.lowered(old.blocks, sites)
    pair = dict(old=graphs["old"], new=graphs["old"])
    try:
        return mid, dict(through=dict(sites=sites, proof=search(pair, request, sides=dict(old=mid, new=old))))
    except Failure:
        return old, {}


class MemoryVariable(NamedTuple):
    # Resolve every address bit before the permissions and bytes it selects.
    group: int
    bit: int
    serial: int


def address_dependencies(insts):
    """Backwards reachability from access addresses through all definitions, including PHI copies."""
    edges, found = {}, set()
    for inst in insts:
        if inst[0] == "access":
            found.add((inst[1]["aw"], inst[1]["addr"]))
        else:
            edges.setdefault(defined(inst), set()).update(used(inst))
    todo = list(found)
    while todo:
        for reg in edges.get(todo.pop(), ()):
            if reg not in found:
                found.add(reg)
                todo.append(reg)
    return found


class World(Transfer):
    """Finite array constraints for MemoryEffect.cell and entryMemory.

    Equal (store, address) terms share both byte and permission, even across
    programs. Store forwarding uses the last equal address on the current path.
    The only possible final differences are at addresses written on either side.
    """

    variable = MemoryVariable

    def __init__(self, inputs, frames, programs, blocks=None, source_frames=None, required=()):
        super().__init__([])
        self.blocksizes = blocks or {}
        self.limit = 600000
        # Put address bits before the values controlled by alias tests.
        insts = [i for p in programs for body, _ in p.blocks for i in body]
        # PHIs on back edges can introduce new base registers and displacements.
        for program in programs:
            for _, term in program.blocks:
                if term[0] == "br":
                    insts.extend(term[2])
                elif term[0] == "brcond":
                    insts.extend([*term[3], *term[5]])
        addresses = address_dependencies(insts)
        objects = {frame["object"] for frame in frames}
        for name, w in inputs:
            if name in objects:
                continue
            if region_pointer.described(name) or name.startswith(region_pointer.FIXED):
                raise Failure("a memory refutation cannot select the address " + name)
            key = w, location(name)
            word = self.fresh(w, key in required, -2 if key in addresses else 1)
            self.inputs[name] = self.entry[key] = word
        self.frames, self.cells = frames, {}
        self.source_frames = frames if source_frames is None else source_frames
        # Interleave like bits of loaded lanes for lane-wise arithmetic.
        self.lane = min((i[0] for i in insts if type(i[0]) is int and i[0] % 8 == 0), default=8)
        # Solve the ordered, aligned, disjoint frame intervals by their least
        # possible starts. The frame base cancels from frame-relative accesses.
        self.frame_end = 1
        for frame in frames:
            name = frame["object"]
            _, _, size, align, _ = region_pointer.described(name)
            base = -(-self.frame_end // align) * align
            self.frame_end = base + size
            if self.frame_end > region_pointer.LIMIT:
                raise Failure("no space for aligned frame objects")
            self.inputs[name] = self.entry[32, location(name)] = self.lit(32, base)
            # require_layout excludes non-object inputs even at the one-past address.
            for reg, (ok, bits) in self.inputs.items():
                if reg in objects or base >= 1 << len(bits):
                    continue
                before = self.add(bits, self.lit(len(bits), base)[1], True)[1]
                end = self.frame_end + 1
                after = self.neg(self.add(bits, self.lit(len(bits), end)[1], True)[1]) if end < 1 << len(bits) else 0
                self.domain = self.both(self.domain, self.any((self.neg(ok), before, after)))

    def initial(self, store, address, value):
        cell = self.allocate(store, address, value)
        size = self.blocksizes.get(store, 1)
        if size > 128:
            raise Failure("alignment exceeds memory footprint")
        if size > 1:
            low = size.bit_length() - 1
            for i in range(size):
                at = self.lit(low, i)[1] + address[low:]
                sibling = self.allocate(store, at, self.fresh(8))
                self.domain = self.both(self.domain, self.equal(cell[1][1], sibling[1][1]))
        return cell

    def allocate(self, store, address, value):
        key = store, address
        if key in self.cells:
            return self.cells[key]
        # A model must give one finite array independent of all source coins.
        if not self.universal.isdisjoint(self.support(address)):
            raise Failure("source choice affects an access address")
        # Keep the two access bits of a byte adjacent in the decision order.
        readable, writable = (self.fresh(1, group=-1)[1][0] for _ in range(2))
        # Do not grant a null byte or place external private storage in a frame.
        valid = self.neg(self.all(reversed(address)))
        if store == 0:
            valid = self.both(valid, self.any(reversed(address)))
        if store == 5 and self.frames:
            valid = self.both(valid, self.neg(self.add(address, self.lit(32, self.frame_end)[1], True)[1]))
        level = (1, (self.both(valid, self.either(readable, writable)), self.both(valid, writable)))
        for (other, at), (byte, perm) in self.cells.items():
            if store == other:
                aliasing = self.equal(address, at)
                value = self.mux(aliasing, byte, value)
                level = self.mux(aliasing, perm, level)
        self.cells[key] = value, level
        return value, level

    def byte(self, store, address, writes):
        value = self.lit(8, None) if store >= 16 else self.cells[store, address][0]
        for i in reversed(range(len(writes))):
            other, at, data = writes[i]
            if store == other and address == at:
                value, writes = data, writes[i + 1:]
                break
        for other, at, data in writes:
            if store == other:
                value = self.mux(self.equal(address, at), data, value)
        return value

    def access(self, e, regs, writes, *, old=False):
        place, w, size = e["place"], e["aw"], e["size"]
        store, loading = store_of(place), e["kind"] == "load"
        if place[0] == "space" and place[1] == 4 and not loading:
            return writes, 0, 1
        ok, addr = read(regs, (w, e["addr"]))
        low = e["align"].bit_length() - 1
        valid = [ok, self.neg(self.any(addr[:low])),
                 self.neg(self.add(addr, self.lit(w, size - 1)[1])[1])]
        # Only the aligned branch can observe a cell. Propagate those known
        # bits before building alias predicates, retaining the original guard.
        addr = (0,) * low + addr[low:]
        if place[0] == "frame":
            good, base = read(regs, (w, place[2]))
            addr = self.add(addr, base, True)[0]
            frames = self.source_frames if old else self.frames
            count = frames[place[1]]["size"] - size + 1
            valid.extend((good, self.add(addr, self.lit(w, count)[1], True)[1] if count > 0 else 0))
        key = e["w"], e["reg"]
        val, data = read(regs, key)
        initial = tuple(bit for k in range(0, 8 * size, self.lane)
                        for bit in self.fresh(min(self.lane, 8 * size - k))[1])
        loaded = []
        for i in (reversed(range(size)) if e["big"] else range(size)):
            address = self.add(addr, self.lit(w, i)[1])[0]
            j = size - 1 - i if e["big"] else i
            span = slice(8 * j, 8 * (j + 1))
            if store < 16:
                _, (_, (r, wr)) = self.initial(store, address, (1, initial[span]))
                valid.append(self.both(r, self.neg(wr)) if place[1] == 4 else r if loading else wr)
            if loading:
                loaded.append(self.byte(store, address, writes))
            else:
                writes = (*writes, (store, address, (val, data[span])))
        safe = self.all(valid)
        defined = self.all(x[0] for x in loaded)
        if loading:
            regs[key] = defined, tuple(b for _, bits in loaded for b in bits)
        return writes, safe, self.either(self.neg(safe), defined)

    def differences(self, a, b):
        yield from super().differences(a, b)
        if a.end["kind"] != "returns" or b.end["kind"] != "returns" or a.writes == b.writes:
            return
        keys = dict.fromkeys((s, at) for s, at, _ in (*a.writes, *b.writes) if s < 16)
        for s, at in keys:
            yield self.differs(self.byte(s, at, a.writes), self.byte(s, at, b.writes))

    def witness(self, model):
        cells, rows = {}, []
        for (store, address), (byte, level) in self.cells.items():
            at = model((1, address))
            cells[store, at] = model(byte)
            if permission := model(level):
                rows.append((store, at, 1, permission.bit_length()))
        return dict(rows=merge(rows), cells=[[*k, v] for k, v in sorted(cells.items())],
                    probes=[list(k) for k in sorted(cells)])


def refutation(graphs, request, *, budget=50000):
    """One model of the joint register, permission and byte difference, for check_refutation."""
    answer = symbolic_memory.refute(graphs, request, budget=budget, check=False)
    if answer["status"] == "candidate":
        return answer["inputs"], answer["ends"], answer["memory"]
    if answer["status"] == "none":
        return None
    if answer["status"] == "limit":
        raise Failure(answer["reason"])
    # Only shapes outside the finite-array encoding need diagram transfer,
    # for example frame placement, vector accesses and source choices.
    sides, memory = region_memory.programs(graphs, request, refute=True)
    if sides['old'].FLOATS:
        if not memory["frames"] or request["events"] or memory["premises"] or request["conclusion"] != REFINES:
            raise Failure(answer['reason'])
        from symbolic_float_memory import joint
        answer = symbolic.attempt(joint, sides, request, budget, graphs)
        if answer["status"] == "candidate":
            return answer["inputs"], answer["ends"], answer["memory"]
        raise Failure(answer["reason"])
    from families.loads import packing
    if not region_partial.needs_check(*sides.values()) and (proposal := packing.reverse_plan(sides, request)):
        from symbolic_float_memory import joint
        # Check the whole writable range before modeling the lane writes. The
        # synthetic range read has no users. Its slot stays within the same
        # choice-free expansion. Lean checks the original order with vector_store_runs.
        _, _, cut, stop, _, _ = proposal
        target = copy(sides["new"])
        body, term = target.blocks[0]
        target.blocks = [([*body[:cut], body[stop], *body[cut:stop], *body[stop + 1:]], term)]
        answer = symbolic.attempt(joint, dict(sides, new=target), request, budget, graphs)
        if answer["status"] == "candidate" and answer["ends"]["new"]["kind"] == "returns":
            return answer["inputs"], answer["ends"], answer["memory"]
    source, more = through(graphs, request, sides["old"])
    source = SimpleNamespace(blocks=region_unread.without(source.blocks))
    inputs = [(x["location"], width(x["type"])) for x in request["entry"]["inputs"]]
    try:
        frames = memory["frames"]
        restricted = region_memory.frame_extents(sides["old"], frames)
        blocks = region_memory.read_blocks(sides["old"])
        required = admissible(request)
        world = World(inputs, frames, sides.values(), blocks, restricted, required)
        found = world.solve(source, sides["new"])
        if not found and frames != restricted and region_memory.shared_frame_padding(sides, frames):
            # A second symbolic obligation. A target trap on a missing byte
            # cannot justify reading the tail.
            world = World(inputs, frames, sides.values(), blocks, required=required)
            found = world.solve(source, sides["new"])
            if found and found[3] != "returns":
                return None
    except (Exhausted, region_memory.Unsupported) as exc:
        raise Failure(str(exc)) from exc
    if found:
        given, fuel, coins, kind, model = found
        witness = dict(world.witness(model), coins=coins, fuel=fuel, **more)
        return given, dict(old=dict(kind="returns"), new=dict(kind=kind)), witness
    return None


def refute_memory(graphs, request, *, budget):
    """Check a single model of the original memory programs."""
    try:
        found = refutation(graphs, request, budget=budget)
    except Failure as exc:
        return dict(status="limit", reason=str(exc))
    if found is None:
        return dict(status="none", reason="no separating memory path")
    checked = symbolic.attempt(region_memory.check_refutation, graphs, *found, request)
    if "theorem" not in checked:
        return checked
    given, ends, witness = found
    return dict(status="candidate", inputs=given, ends=ends, memory=witness, facts=checked)
