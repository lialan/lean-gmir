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
from itertools import chain, islice, product, takewhile
import random
from types import SimpleNamespace

import region_alias_search as alias
import region_bulk_search as bulk
import region_flow_search as flow
import region_free_search as free
import region_load_search as loads
import region_memory
import region_partial
import region_pointer
import region_summary as summaries
import region_unread
import region_weave_search as weaves
from region_alias_search import covers, resolve, store_of
from region_choice import Exhausted, evaluate, is_site, jump, numbers, run_one
from region_compose import literal
from region_core import evidence
from region_core.canon import digest, expand
from region_core.contract import REFINES
from region_core.exec import POISON
from region_core.schema import stamp
from region_program import LOCATIONS, can_trap, location, width

STEPS = 8000
# The steps after a first proof of a block that leaves a new difference of the memories, to find one that leaves none.
TIDY = 200
# The first entry state with pointers a few bytes apart.
CLOSE = 96
# The rules that keep a constant of the instructions that they take (`litsOf` in Lean). A certificate can read it.
CONSTANT = {"newOnly", "again", "sums", "certified"}
# Entry states for a counterexample. The last ones of the first group have close pointers, and the second group has numbers at
# the constants of the functions. Each state has its own seed, and the seed gives the kind.
SAMPLES, NEAR = CLOSE + 64, 48
# The states of `shifted` have the numbers from here.
SHIFTED = SAMPLES + NEAR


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
            value = evaluate(inst, {x: k % 2 ** x[0] for x, (_, k) in known.items()})
            return None if value in (None, POISON) else (None, value)
    return None


class Memory:
    """`MemRel`. `done` and `defs` hold positions (block, index) of old instructions. `conds` has the equations of branch
    conditions, (register, value), which are a part of `MemRel.defs`."""
    FIELDS = ("facts", "held", "dirty", "lost", "done", "defs", "bits", "parts", "aparts", "conds")

    def __init__(self, facts=(), held=(), dirty=(), lost=(), done=(), defs=(), bits=(), parts=(), aparts=(), conds=()):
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
            conds=[c for c in self.conds if x != (1, c[0])])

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
        return kept.but(bits=[*([(*x, fact)] if fact and fact[0] != x else []), *kept.bits],
                        held=[*([(span, e["w"], e["reg"], False)] if span and span[1] != x else []), *kept.held],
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
        return Memory(dirty=[d for d in dict.fromkeys((*self.dirty, *other.dirty)) if d[0] not in lost], lost=sorted(lost),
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
        self.each = region_partial.needs_check(self.old, self.new)
        if len(self.old.blocks) != len(self.new.blocks):
            raise Failure("the block counts differ")
        self.kill = max([n for p in sides.values() for n in p.names.values()], default=0) + 1
        self.spent = 0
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
                yield from choose(step, found, mem, a, insts, live[j])
            elif a is not None and a[0] != "access" and is_site(a) and mem.free(defined(a)):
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
            elif c is not None and c[0] != "access" and is_site(c):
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
            elif is_site(a) and is_site(c) and "access" not in (a[0], c[0]):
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

        def closed(found, mem):
            """The part of `memoryTermOK` that does not depend on the next blocks."""
            if told[0] != tnew[0]:
                return False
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
                if state[0] == len(olds) and state[1] == len(news) and closed(*state[2:]):
                    # The next blocks can need an equality or a fact that no instruction of this block needs. `options` gives it
                    # as a step, and such a step takes no instruction.
                    more = None if told[0] == "ret" else next(rest, None)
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
                for step, after in rest:
                    key = *after[:3], after[3].key()
                    if key not in tried:
                        tried.add(key)
                        path.append((step, after, options(*after)))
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
        size = len(self.old.blocks)
        gamma, entry, plans, rounds = [None] * size, [None] * size, [None] * size, [0] * size
        again, self.unrooted = [self.written_after(b) for b in range(size)], False
        gamma[0], entry[0], work = frozenset(), Memory(), [0]
        self.spent, self.reached = 0, (gamma, plans)

        def old(at):
            return self.old.blocks[at[0]][0][at[1]]
        while work:
            b = work.pop(0)
            rounds[b] += 1
            self.at = b, gamma[b]       # After a Failure this is the block without a proof.
            plans[b] = self.block(b, gamma[b], entry[b])
            for (pairs, mem), (target, xs, ys, condition) in product(plans[b].ends(), self.edges(b)):
                # The rules of the stores keep a relation as it is, so a pair that no later block reads goes away here.
                live = self.reads[1][target].union(*(self.reads[1][c] for c in self.after[target]))
                after = frozenset(p for p in self.cross(pairs, xs, ys) if (p[0], p[2]) in live)
                if target == 0 or not carry:
                    # Nothing is known at the entry of the function, also if an edge leads there.
                    facts = Memory(lost=mem.coarse(lambda d: True).lost)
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
                gamma[b], entry[b] = frozenset(), Memory()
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
            out = dict(steps=[dict(step, to=index(relations, (s[2], tuple(x for x in rows[:s[1]] if x in read))),
                                   memory=index(memories, s[3].key())) for step, s in p.steps])
            if p.overlap:
                out["overlap"] = p.overlap
            if p.test:
                begins = [index(memories, m.key()) for m in bulk.cases(p.test, p.mem)]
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
    region_memory.require_proof_scope(graphs, region_memory.programs(graphs, request)[0])
    if contexts:
        # The search without them had no proof (region_memory_facts.py).
        return search(graphs, request, records, contexts)
    if records and Planner(graphs, request, records).certified:
        try:
            return search(graphs, request, records)
        except Failure:
            # The steps of a certificate can use the search limit, and their constants exclude other steps.
            pass
    return search(graphs, request)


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
                return planner.document(carry, rooted)
            except Failure as exc:
                failed = exc
            unrooted |= planner.unrooted
            # A step for a region forgets what its loads gave, and another block can need it.
            if not planner.offered:
                break
    raise failed


# Counterexamples


def kind(seed):
    return "random" if seed < CLOSE else "close" if seed < SAMPLES else "near" if seed < SHIFTED else "shifted"


class Entry:
    """One entry state. `rows` has the permissions as in `GMIR.entryMemory`, and `cells` the bytes."""

    def __init__(self, regs, rows, seed, memory, near=()):
        self.regs, self.rows, self.seed, self.memory, self.near = regs, rows, seed, memory, near

    def byte(self, store, at):
        if store >= 16:
            return POISON
        if kind(self.seed) == "near" and self.near:
            # Each aligned word of 32 bits has one of the numbers.
            return random.Random(f"{self.seed}/{store}/{at // 4}").choice(self.near) >> 8 * (at % 4) & 255
        # Some states have one byte everywhere, because a random byte seldom is at the end of a range.
        edge = {4: 0xff, 5: 0x80, 6: 0x7f, 7: 0}.get(self.seed % 8) if kind(self.seed) != "shifted" else None
        return random.Random(f"{self.seed}/{store}/{at}").randrange(256) if edge is None else edge

    def level(self, place, at):
        if place[0] == "frame":
            return 2 if at < self.memory["frames"][place[1]]["size"] else 0
        store = store_of(place)
        found = next((r[3] for r in self.rows if r[0] == store and r[1] <= at < r[1] + r[2]), 0)
        return int(found == 1) if place[1] == 4 else found


class Run:
    """`GMIR.World` with the bytes that the execution wrote. `touched` has the bytes that it needed."""

    def __init__(self, entry, regs, written=None):
        self.entry, self.regs, self.written = entry, regs, written or {}

    def byte(self, key):
        return self.written[key] if key in self.written else self.entry.byte(*key)


def cell(e, regs):
    at = regs.get((e["aw"], e["addr"]), POISON)
    if at == POISON or at % e["align"] or at + e["size"] > 1 << e["aw"]:
        return None
    if e["place"][0] == "space":
        return at
    base = regs.get((e["aw"], e["place"][2]), POISON)
    return None if base == POISON else (at - base) % (1 << e["aw"])


def step(run, inst, number, trace):
    """`MemoryInst.run`. `trace` gets (effect, address, reads a poison byte) for each access with an address."""
    if inst[0] != "access":
        regs = run_one(inst, run.regs, number)
        return None if regs is None else Run(run.entry, regs, run.written)
    e = inst[1]
    at, store = cell(e, run.regs), store_of(e["place"])
    if at is None:
        return None
    keys = [(store, at + i) for i in range(e["size"])]
    level = 1 if e["kind"] == "load" else 2
    good = all(run.entry.level(e["place"], a) >= level for _, a in keys)
    if e["kind"] == "load":
        found = [run.byte(k) for k in keys]
        trace.append((e, at, good and POISON in found))
        value = POISON if POISON in found else int.from_bytes(bytes(found), "little")
        return Run(run.entry, {**run.regs, (e["w"], e["reg"]): value}, run.written) if good else None
    trace.append((e, at, False))
    value = run.regs.get((e["w"], e["reg"]), POISON)
    data = [POISON] * e["size"] if value == POISON else value.to_bytes(e["size"], "little")
    return Run(run.entry, run.regs, {**run.written, **dict(zip(keys, data))}) if good else None


def amount(every):
    """`len`, also for a range with more than 2^63 numbers."""
    return max(0, -((every.start - every.stop) // every.step)) if type(every) is range else len(every)


def ends(inst, regs):
    """Some choice numbers, for an instruction with many: no high bit, the lowest one, and all of them."""
    every = numbers(inst, regs)
    return every if amount(every) <= 256 else [every[k] for k in (0, 1, -1)]


def few(inst, regs):
    """Some choice numbers, for an instruction with many: no high bit, all of them, and each one alone."""
    every = numbers(inst, regs)
    return every if amount(every) <= 256 else [every[k] for k in (0, -1, *(1 << i for i in range((amount(every) - 1).bit_length())))]


def executions(program, entry, limit, choices=numbers):
    """Yield (coins, end, bytes written, trace) for each execution. `end` is as in `region_choice.jump`.

    With `ends` or `few` as `choices`, some executions can be missing. This is enough to find an execution of the new side.
    """
    spent, stack = 0, [(0, 0, Run(entry, dict(entry.regs)), [], [], [])]
    while stack:
        at, k, run, coins, taken, trace = stack.pop()
        spent += 1
        if spent > limit:
            raise Exhausted(f"more than {limit} steps")
        insts, term = program.blocks[at]
        if k == len(insts):
            end, coins = jump(term, run.regs), [*coins, taken]
            if end[0] == "next":
                stack.append((end[1], 0, Run(entry, end[2], run.written), coins, [], trace))
            else:
                yield coins, end, run.written, trace
            continue
        inst, after = insts[k], []
        every = range(1) if inst[0] == "access" else choices(inst, run.regs)
        if amount(every) > limit:
            raise Exhausted(f"more than {limit} choices")
        for n in every:
            here = list(trace)
            done = step(run, inst, n, here)
            if done is None:
                yield [*coins, [*taken, n]], ("undefined",), {}, here
            else:
                after.append((at, k + 1, done, coins, [*taken, n], here))
        stack += reversed(after)


def difference(entry, old, new):
    """The keys of the bytes that separate two results, () for the registers, or None if the old result allows the new one."""
    (end, one), (last, two) = old, new
    if last[0] == "undefined":
        return ()
    if end[1] != last[1] or len(end[2]) != len(last[2]) or any(
            a[:2] != b[:2] or a[2] not in (POISON, b[2]) for a, b in zip(end[2], last[2])):
        return ()
    for key in sorted({*one, *two}):
        if key[0] < 16:
            a, b = (w.get(key, entry.byte(*key)) for w in (one, two))
            if a not in (POISON, b):
                return key
    return None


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


def constants(sides):
    """The constants of both functions and the numbers next to them. A range of values ends there."""
    found = {n for p in sides.values() for insts, _ in p.blocks for i in insts
             if not is_site(i) and i[0] >= 8 and literal(i) is not None for n in (literal(i) - 1, literal(i), literal(i) + 1)}
    return sorted(n for n in found if n >= 0)[:64]


def entries(request, seeds, numbers=()):
    """Yield register values: apart and equal pointers, and small, large and random numbers, or one of `numbers`."""
    names = [(x["location"], width(x["type"])) for x in request["entry"]["inputs"]]
    integers = {x["location"] for x in request["entry"]["inputs"] if x["type"].startswith("i")}
    for k in seeds:
        rng, regs = random.Random(k), {}
        gap = random.Random(f"gap/{k}").choice((0, 0, 1, 1, 2, 4))
        for n, (name, w) in enumerate(names):
            if region_pointer.described(name):
                regs[name] = 0      # `region_pointer.place` gives the objects one possible layout below its LIMIT.
            elif kind(k) == "near" and numbers and name in integers and rng.randrange(4) < (1 if w == 64 else 3):
                # An input of 64 bits is mostly an address. The other inputs keep the usual choice below.
                regs[name] = rng.choice(numbers) % (1 << w)
            elif w >= 32:
                # Above each frame object, so that no input is an address of one.
                place, near = 0x20000 * (n + 1), 0x20000 + 4 * rng.randrange(4)
                regs[name] = place if k < 2 else rng.choice([place, place, near, 0, rng.randrange(1 << 8), rng.randrange(1 << w)])
                if kind(k) == "close":
                    # Pointers that are equal or differ in a few bytes, and small numbers around zero.
                    page, few = 0x20000, rng.randrange(8)
                    regs[name] = rng.choice([page, page, page + gap, page + gap, few, (1 << w) - 1 - few])
            else:
                regs[name] = rng.choice([0, 1, (1 << w) - 1, rng.randrange(1 << w)]) if k else 0
        yield k, region_pointer.place(regs)


def bases(program, inputs):
    """{"load": rows, "store": rows}, with a row (size of the access, input register of its address, constant that is added)."""
    every = [i for insts, _ in program.blocks for i in insts]
    made = {region_unread.defined(i) if is_site(i) else i[1]: i for i in every if i[0] != "access"}
    found = dict(load=set(), store=set())
    for e in (i[1] for i in every if i[0] == "access"):
        seen, left = set(), [(e["addr"], 0)]
        while left:
            reg, more = left.pop()
            if reg in inputs:
                found[e["kind"]].add((e["size"], reg, more % (1 << e["aw"])))
            if reg in seen or reg not in made:
                continue
            seen.add(reg)
            reads = sorted(region_unread.operands(made[reg]))
            fixed = {r: literal(made[r]) for r in reads if r in made and not is_site(made[r]) and literal(made[r]) is not None}
            if not is_site(made[reg]) and made[reg][2][:2] == ("op", "G_ADD"):
                more += sum(fixed.values())
            left += [(r, more) for r in reads if r not in fixed]
    return found


def shifted(sides, request, limit=4):
    """Yield states in which a stored range and a loaded range are a few bytes apart, in both directions.

    Two ranges that overlap separate a move from accesses in a wrong order. `entries` has few such states with a distance that
    is no multiple of 4. Here each distance is a power of two below the size of the larger access.
    """
    inputs = {location(x["location"]): (x["location"], width(x["type"])) for x in request["entry"]["inputs"]
              if width(x["type"]) >= 32 and not region_pointer.described(x["location"])}
    rows = [bases(p, inputs) for p in sides.values()]
    loads, stores = (sorted(set().union(*(r[k] for r in rows)), reverse=True)[:64] for k in ("load", "store"))
    # The largest accesses come first: the ranges of a move contain those of its expansion.
    chosen = {}
    for (one, a, more), (two, b, less) in sorted(product(stores, loads), key=lambda x: -max(x[0][0], x[1][0])):
        if a != b and inputs[a][1] == inputs[b][1]:
            chosen.setdefault((a, b, less - more), max(one, two))
    seed = SHIFTED
    for (a, b, apart), size in islice(chosen.items(), limit):
        for k in takewhile(lambda k: k < size, (1 << n for n in range(5))):
            for gap in (k, -k):
                rng = random.Random(seed)
                regs = {x["location"]: 0 if region_pointer.described(x["location"]) else rng.randrange(1 << width(x["type"]))
                        for x in request["entry"]["inputs"]}
                (name, w), page = inputs[a], 0x10000 if inputs[a][1] == 64 else 0x1000
                regs[name], regs[inputs[b][0]] = (page + apart + gap) % (1 << w), page
                yield seed, region_pointer.place(regs)
                seed += 1


def grant(program, regs, memory, limit, seed=0, near=()):
    """The permissions with which the function has no undefined access, if the entry admits them.

    `seed` and `near` give the bytes, because a branch can read them. The states with random bytes use one memory for this.
    """
    rows = []
    for _ in range(64):
        entry = Entry(regs, merge(rows), seed, memory, near)
        # Some of the executions are sufficient for a proposal.
        yield_rows = [(store_of(e["place"]), at, e["size"], 1 if e["kind"] == "load" else 2)
                      for _, _, _, trace in islice(executions(program, entry, limit, ends), 64)
                      for e, at, _ in trace
                      if e["place"][0] == "space"]
        if merge([*rows, *yield_rows]) == merge(rows):
            break
        rows += yield_rows
    return rows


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


def refutation(graphs, request, samples=SAMPLES, limit=20000):
    """(inputs, ends, witness) for `region_memory.render_refutation`, or None. Raises region_program.Unsupported."""
    sides, memory = region_memory.programs(graphs, request, refute=True)
    # Lean removes the same choices (`region_memory.render_refutation`).
    source, more = through(graphs, request, sides["old"])
    sides = dict(sides, old=SimpleNamespace(blocks=region_unread.without(source.blocks)))
    near = constants(sides)
    seeds = [*range(samples), *(range(SAMPLES, SAMPLES + NEAR) if near else ())]
    for seed, inputs in chain(entries(request, seeds, near), shifted(sides, request)):
        types = {x["location"]: width(x["type"]) for x in request["entry"]["inputs"]}
        regs = {(types[n], location(n)): v for n, v in inputs.items()}
        try:
            bytes_ = (seed, near) if kind(seed) == "near" else ()
            needs = grant(sides["old"], regs, memory, limit, *bytes_)
            # Start with bytes that both sides can use, so that the final memory shows the difference. Then use only
            # the bytes that the old side needs, so that an additional access of the new side is undefined.
            for rows in (merge([*needs, *grant(sides["new"], regs, memory, limit, *bytes_)]), merge(needs)):
                # No object is at address 0 of the spaces 0, 1 and 4 (region_memory.render_refutation).
                found = all(r[0] or r[1] for r in rows) and not region_memory.wraps(rows) and separate(sides, Entry(regs, rows, seed, memory, near), limit)
                if found:
                    return inputs, dict(old=dict(kind="returns"), new=dict(kind=found[1])), dict(found[0], **more)
        except Exhausted:
            continue
    return None


def separate(sides, entry, limit):
    """(witness, end of the new side) if an execution of the new side is no result of the old side, or None."""
    olds, fuel = [], 0
    for coins, end, written, _ in executions(sides["old"], entry, limit):
        if end[0] != "returns":
            return None
        olds.append((end, written))
        fuel = max(fuel, len(coins))
    # `few` has many executions if there are several sites, so the short list comes first.
    for coins, end, written, trace in chain(executions(sides["new"], entry, limit, ends), executions(sides["new"], entry, limit, few)):
        if any(poison for *_, poison in trace):
            continue
        gaps = [difference(entry, o, (end, written)) for o in olds]
        if None in gaps:
            continue
        cells = sorted({(store_of(e["place"]), at + i) for part in (trace, *(t for *_, t in executions(sides["old"], entry, limit)))
                        for e, at, _ in part for i in range(e["size"]) if e["place"][0] == "space"})
        return dict(rows=[list(r) for r in entry.rows], cells=[[*key, entry.byte(*key)] for key in cells], coins=coins,
                    probes=[list(p) for p in dict.fromkeys(g for g in gaps if g)], fuel=fuel), end[0]
    return None
