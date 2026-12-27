"""Relation discovery for small abstract transition systems. Untrusted search.

Input: two programs in a tiny explicit IR, a fixed alignment (cut pairs with a
phase name, and arcs that say which side moves and at which hit of the target
block the moving side stops), and no hint about relations. Output: for every
cut pair a relation in the closed typed syntax of `RegionCore.Relation`, the
enabling condition of every arc combination that leaves a cut, an optional
old-side rank, and an attempt log. `lean_file` renders a solution as a Lean
file that proves `FunctionRefines` (and `FunctionTotal` when the rank is
requested) for all inputs. Only Lean checks the final theorem.

Backward liveness identifies the bit view (`r & C`) of each consumer.
Symbolic transfers, affine closure, branch predicates and memory address
forms supply the relations. Eliminate conjuncts that fail initialization
or preservation, then check coverage and observations. A symbolic model
of unequal observations requires its own Lean proof of non-refinement.

The IR. A program text:

    in n m          shared inputs, by position on both sides
    free t          one-sided arbitrary entry value
    bool E M        Boolean registers (lane masks)
    lanes           all registers are per-lane vectors (straight line only)
    mem             one memory `mem : W -> W` with `load` and `store`
    P:
      k = copy n    ops: copy const add sub and xor sel mw load
      a = const 0   `x = sel c, a, b`; `x = mw g, a` (masked write x := g ? a : x)
      store p, v
      jmp H
    H:
      br k == 0, X, T
    X:
      ret a
"""
from collections import ChainMap
import hashlib
import json
from tempfile import TemporaryDirectory
import re
from pathlib import Path
import subprocess
import time

from . import modular
from .logic import Limit, Logic
from .modular import W, M32

FAILURES = ("need-stronger-fact", "need-weaker-interface", "missing-source", "try-other-cut",
            "needs-expansion", "verifier-limit")
BUDGET = dict(iterations=12, pathSteps=64, nodes=250000, leanSeconds=300, candidates=400)


# ---------------------------------------------------------------------------
# Programs

def first_indices(names):
    """First position of each name, in declaration order."""
    indices = {}
    for i, name in enumerate(names):
        indices.setdefault(name, i)
    return indices


class Prog:
    def __init__(self, text, name):
        self.name, self.text = name, text
        self.params, self.frees, self.bools = [], [], set()
        self.lanes = self.mem = False
        self.order, self.blocks = [], {}
        cur = None
        for raw in text.splitlines():
            line = raw.split("#")[0].strip()
            if not line:
                continue
            word = line.split()
            if word[0] == "in":
                self.params += word[1:]
            elif word[0] == "free":
                self.frees += word[1:]
            elif word[0] == "bool":
                self.bools |= set(word[1:])
            elif word[0] == "lanes":
                self.lanes = True
            elif word[0] == "mem":
                self.mem = True
            elif line.endswith(":"):
                cur = line[:-1]
                self.order.append(cur)
                self.blocks[cur] = dict(instrs=[], term=None)
            else:
                if word[0] in ("jmp", "br", "ret"):
                    self.blocks[cur]["term"] = line
                else:
                    self.blocks[cur]["instrs"].append(line)
        self._pcs = first_indices(self.order)
        self.inputs = first_indices(self.params)
        regs = self.params + self.frees
        seen = set(regs)
        for b in self.order:
            for ins in self.blocks[b]["instrs"]:
                if ins.split()[0] != "store":
                    d = ins.split("=")[0].strip()
                    if d not in seen:
                        seen.add(d)
                        regs.append(d)
        self.regs = regs + (["mem"] if self.mem else [])
        self._identity = {r: ("v", r) for r in self.regs}
        self.summary = {b: self._summarize(b) for b in self.order}

    def kind(self, r):
        return "m" if r == "mem" and self.mem else "b" if r in self.bools else "w"

    def pc(self, b):
        return self._pcs[b]

    # -- parsing of operands and conditions
    def _opnd(self, tok):
        tok = tok.strip()
        try:
            return ("c", int(tok, 0) & M32)
        except ValueError:
            return ("v", tok)

    def _cond(self, text):
        text = text.strip()
        if "==" in text:
            a, b = text.split("==")
            return ("eq", self._opnd(a), self._opnd(b))
        parts = [p.strip() for p in text.split("&")]
        out = None
        for p in parts:
            e = ("bnot", ("v", p[1:])) if p.startswith("!") else ("v", p)
            out = e if out is None else ("band", out, e)
        return out

    def _summarize(self, b):
        # Only writes need their own entries. Every block starts with the
        # same symbolic register names, including the initial memory.
        env = ChainMap({}, self._identity)
        for ins in self.blocks[b]["instrs"]:
            if ins.startswith("store"):
                a, v = ins[len("store"):].split(",")
                env["mem"] = ("store", env["mem"], subst(self._opnd(a), env), subst(self._opnd(v), env))
                continue
            dst, rhs = (s.strip() for s in ins.split("=", 1))
            op, _, rest = rhs.partition(" ")
            args = [a for a in rest.split(",")] if rest else []
            if op == "copy":
                e = self._opnd(args[0])
            elif op == "const":
                e = ("c", int(args[0], 0) & M32)
            elif op in ("add", "sub", "and", "xor"):
                e = (op, self._opnd(args[0]), self._opnd(args[1]))
            elif op == "sel":
                e = ("sel", self._cond(args[0]), self._opnd(args[1]), self._opnd(args[2]))
            elif op == "mw":
                e = ("sel", self._cond(args[0]), self._opnd(args[1]), ("v", dst))
            elif op == "load":
                e = ("load", ("v", "mem"), self._opnd(args[0]))
            else:
                raise ValueError(f"unknown op {op!r} in {self.name}:{b}")
            env[dst] = subst(e, env)
        t = self.blocks[b]["term"].split(None, 1)
        if t[0] == "jmp":
            term = ("jmp", t[1].strip())
        elif t[0] == "br":
            c, x, y = t[1].rsplit(",", 2)
            term = ("br", subst(self._cond(c), env), x.strip(), y.strip())
        else:
            term = ("ret", [subst(self._opnd(a), env) for a in t[1].split(",")])
        return env, term

    def is_ret(self, b):
        return self.summary[b][1][0] == "ret"


def subst(e, env):
    if e[0] in ("v", "o", "n"):
        return env.get(e[1] if e[0] == "v" else e, e)
    if e[0] == "c":
        return e
    return (e[0],) + tuple(subst(x, env) if isinstance(x, tuple) else x for x in e[1:])


def tag(e, side):
    """Replace block variables `('v', r)` by side-tagged cut variables."""
    if e[0] == "v":
        return (side, e[1])
    if e[0] == "c":
        return e
    return (e[0],) + tuple(tag(x, side) if isinstance(x, tuple) else x for x in e[1:])


def leaves(e):
    if e[0] in ("v", "o", "n"):
        return {e}
    if e[0] == "c":
        return set()
    return set().union(*(leaves(x) for x in e[1:] if isinstance(x, tuple)))


# ---------------------------------------------------------------------------
# Symbolic transfers

def follow(prog, seq, side, env0=None):
    """Symbolic execution along a block sequence from tagged cut variables.
    Returns (conditions [(expr, bool)], env)."""
    env = {r: env0[r] if env0 else (side, r) for r in prog.regs}
    conds = []
    for b, nxt in zip(seq, seq[1:]):
        benv, term = prog.summary[b]
        if term[0] == "br":
            conds.append((subst_v(term[1], env), nxt == term[2]))
        # Substitute all right-hand sides in the incoming state before writing any.
        env.update({r: subst_v(e, env) for r, e in benv.maps[0].items()})
    return conds, env


def subst_v(e, sub):
    if e[0] == "v":
        return sub[e[1]]
    if e[0] in ("c", "o", "n"):
        return e
    return (e[0],) + tuple(subst_v(x, sub) if isinstance(x, tuple) else x for x in e[1:])


# ---------------------------------------------------------------------------
# Needs: liveness with bit views

def uses(e, acc, mask=M32):
    """Collect the bits of each variable that `e` reads."""
    if e[0] == "v":
        acc[e[1]] = acc.get(e[1], 0) | mask
    elif e[0] == "and" and e[2][0] == "c" and e[1][0] == "v":
        uses(e[1], acc, mask & e[2][1])
    elif e[0] == "and" and e[1][0] == "c" and e[2][0] == "v":
        uses(e[2], acc, mask & e[1][1])
    elif e[0] != "c":
        for x in e[1:]:
            if isinstance(x, tuple):
                uses(x, acc)
    return acc


def live(prog):
    """Live-in views of every block: register -> mask of read bits."""
    lin = {b: {} for b in prog.order}
    changed = True
    while changed:
        changed = False
        for b in reversed(prog.order):
            benv, term = prog.summary[b]
            acc = {}
            if term[0] == "ret":
                for e in term[1]:
                    uses(e, acc)
                succ = []
            elif term[0] == "jmp":
                succ = [term[1]]
            else:
                uses(term[1], acc)
                succ = [term[2], term[3]]
            out = {}
            for s in succ:
                for r, m in lin[s].items():
                    out[r] = out.get(r, 0) | m
            for r, m in out.items():
                e = benv[r]
                if e == ("v", r):
                    acc[r] = acc.get(r, 0) | m
                else:
                    uses(e if m == M32 else ("and", e, ("c", m)), acc)
            if acc != lin[b]:
                lin[b], changed = acc, True
    return lin


# ---------------------------------------------------------------------------
# Typed relation syntax. Terms: ('o', r) ('n', r) ('c', v) ('add'|'sub'|'and', a, b).
# Atoms: ('eq', w, a, b), ('ne', w, a, b), ('guarded', g, body). `w` is 32 or 1.

TERM_OPS = ("add", "sub", "and")


def is_term(e):
    if e[0] in ("o", "n"):
        return True
    if e[0] == "c":
        return not isinstance(e[1], bool)
    return e[0] in TERM_OPS and is_term(e[1]) and is_term(e[2])


def one_sided(a):
    if atom_lit(a) is None or a[2][0] == "and":
        return False
    sides = {x[0] for x in leaves(a[2]) | leaves(a[3])}
    return len(sides) == 1


def lit_atom(cond, pol):
    """A branch literal as an atom, or None if the syntax cannot say it."""
    if cond[0] == "eq" and is_term(cond[1]) and is_term(cond[2]):
        return ("eq" if pol else "ne", W, cond[1], cond[2])
    return None


def atom_lit(a):
    if a[0] in ("eq", "ne") and a[1] == W:
        return (("eq", a[2], a[3]), a[0] == "eq")
    return None


def show(e):
    """A short human form for logs and tests."""
    k = e[0]
    if k in ("o", "n"):
        return f"{k}.mem[{e[1][1]}]" if isinstance(e[1], tuple) else f"{k}.{e[1]}"
    if k == "natle":
        return f"toNat {show(e[2])} <= toNat {show(e[3])}"
    if k == "v":
        return e[1]
    if k == "c":
        return str(e[1])
    if k in ("eq", "ne") and isinstance(e[1], int):
        op = "=" if k == "eq" else "!="
        return f"{show(e[2])} {op}{'' if e[1] == W else '[' + str(e[1]) + ']'} {show(e[3])}"
    if k == "guarded":
        return f"({show(e[1])}) -> ({show(e[2])})"
    if k == "frame":
        return f"o.{e[1]} == n.{e[2]}"
    sym = dict(add="+", sub="-", and_="&", xor="^", eq="==").get(k if k != "and" else "and_", k)
    return f"({' '.join([show(e[1]), sym, show(e[2])])})" if len(e) == 3 else f"{k}({', '.join(show(x) for x in e[1:])})"


# ---------------------------------------------------------------------------
# Cut pairs and transfers

class Case:
    """Two programs, an alignment, and the derived lookup tables."""

    def __init__(self, old, new, alignment, name="case"):
        self.name = name
        self.old = old if isinstance(old, Prog) else Prog(old, "old")
        self.new = new if isinstance(new, Prog) else Prog(new, "new")
        if [self.old.kind(r) for r in self.old.params] != [self.new.kind(r) for r in self.new.params]:
            raise ValueError("the two programs take different input types")
        self.cuts = [dict(id=c[0], old=c[1], new=c[2]) for c in alignment["cuts"]]
        self.cid = {c["id"]: i for i, c in enumerate(self.cuts)}
        self.arcs = []
        for a in alignment["arcs"]:
            opt = a[4] if len(a) > 4 else {}
            self.arcs.append(dict(src=a[0], dst=a[1], oldMoves=a[2], newMoves=a[3],
                                  oldHit=opt.get("oldHit", 1), newHit=opt.get("newHit", 1)))
        self.entry = alignment.get("entry", self.cuts[0]["id"])
        if len(self.cid) != len(self.cuts) or self.entry not in self.cid:
            raise ValueError("duplicate cut or missing entry")
        start = self.cuts[self.cid[self.entry]]
        if (start["old"], start["new"]) != (self.old.order[0], self.new.order[0]):
            raise ValueError("entry cut does not start both programs")
        if any(a["src"] not in self.cid or a["dst"] not in self.cid for a in self.arcs):
            raise ValueError("arc outside alignment")
        for c in self.cuts:
            for side, p in (("old", self.old), ("new", self.new)):
                if c[side] not in p.blocks:
                    raise ValueError(f"cut {c['id']}: no block {c[side]} on the {side} side")

    def exit(self, c):
        cut = self.cuts[self.cid[c]]
        return self.old.is_ret(cut["old"]) and self.new.is_ret(cut["new"])

    def fingerprint(self):
        """Digest of what a retry must not change: programs, input domain,
        observation, direction and alignment."""
        doc = dict(old=self.old.text, new=self.new.text, direction="old->new", observation="ret",
                    cuts=[(c["id"], c["old"], c["new"]) for c in self.cuts],
                    arcs=[sorted(a.items()) for a in self.arcs],
                    inputs=dict(params=self.old.params, oldFree=self.old.frees, newFree=self.new.frees))
        return hashlib.sha256(json.dumps(doc, sort_keys=True).encode()).hexdigest()[:16]


def feature_term(f):
    side, r, mask = f
    t = (side, r)
    return t if mask == M32 else ("and", t, ("c", mask))


def segments(prog, start, target, hits=1):
    """Simple CFG paths between consecutive stops, including a backedge to start."""
    todo = [((start,), {start}, hits)]
    while todo:
        path, seen, remaining = todo.pop()
        for nxt in reversed(succs(prog, path[-1])):
            extended = (*path, nxt)
            if nxt == target:
                if remaining == 1:
                    yield extended
                else:
                    todo.append((extended, {target}, remaining - 1))
            elif nxt not in seen:
                todo.append((extended, seen | {nxt}, remaining))


def stride(prog, path):
    """Signed step of the modular difference in the header equality."""
    term = prog.summary[path[0]][1]
    if term[0] == "br" and term[1][0] == "eq":
        difference = ("sub", *term[1][1:])
        _, after = follow(prog, path, "v")
        return modular.delta(difference, subst_v(difference, after))


def trip(prog, head, side):
    """Return the initial distance D and decrements d in the exit equation
    D - sum(d) = 0 modulo the word size. Only compare like distances.
    """
    changes = [stride(prog, path) for path in segments(prog, head, head)]
    if not changes or not all(changes) or min(changes) < 0 < max(changes):
        return None
    paths = list(segments(prog, prog.order[0], head))
    if len(paths) != 1:
        return None
    entry = {r: ("v", i) for i, r in enumerate(prog.params)}
    entry.update({r: (side, r) for r in prog.frees})
    if prog.mem:
        entry["mem"] = ("v", "mem")
    _, state = follow(prog, paths[0], side, {r: entry.get(r, ("c", 0)) for r in prog.regs})
    x, y = prog.summary[head][1][1][1:]
    distance = ("sub", x, y) if changes[0] < 0 else ("sub", y, x)
    return modular.linear(subst_v(distance, state), {}), sorted({abs(d) for d in changes})


def solve_guard(a):
    """Isolate a single register with an odd coefficient in a branch equality."""
    _, w, lhs, rhs = a
    form = modular.linear(("sub", lhs, rhs), {})
    k = form.pop(None, 0)
    if len(form) == 1:
        (var, scale), = form.items()
        if var[0] in ("o", "n") and scale & 1:
            return ("eq", w, var, ("c", -k * pow(scale, -1, modular.MOD) & M32))
    return a


class Discovery:
    def __init__(self, case, budget=None, total=False, hints=None):
        self.case = case
        self.budget = dict(BUDGET, **(budget or {}))
        self.total, self.hints = total, hints or {}
        self.attempts = []
        self.fp = case.fingerprint()
        self.atoms = {c["id"]: [] for c in case.cuts}
        self.facts = {c["id"]: [] for c in case.cuts}
        self.routes = {c["id"]: [] for c in case.cuts}
        self.combos = {}
        self.status, self.unresolved, self.counterexample = None, [], None

    def log(self, kind, failure=None, **detail):
        if failure is not None:
            assert failure in FAILURES
        self.attempts.append(dict(schema="RelfindAttempt/v0", seq=len(self.attempts), kind=kind, failure=failure,
                                  fingerprint=self.fp, detail=detail))

    def features(self, c, views=True):
        cut = self.case.cuts[self.case.cid[c]]
        feats = []
        for side, prog, b in (("o", self.case.old, cut["old"]), ("n", self.case.new, cut["new"])):
            lv = live(prog)[b]
            for r in prog.regs:
                if r in lv and prog.kind(r) == "w":
                    feats.append((side, r, lv[r] if views else M32))
            if prog.mem:
                for r in addresses(prog):
                    if r in lv:
                        feats.append((side, ("load", r), M32))
        return feats

    def paths(self, arc, side, prog):
        start, end = (self.case.cuts[self.case.cid[arc[k]]][side] for k in ("src", "dst"))
        if not arc[side + "Moves"]:
            return [(start,)] if start == end else []
        count = arc[side + "Hit"]
        if count < 1 or count > self.budget["pathSteps"]:
            raise Limit("pathSteps")
        return segments(prog, start, end, count)

    def transfer(self, key):
        _, left, right = key
        oc, oe = follow(self.case.old, left, "o")
        nc, ne = follow(self.case.new, right, "n")
        env = {("o", r): e for r, e in oe.items()}
        env.update({("n", r): e for r, e in ne.items()})
        return oc + nc, env

    def prepare(self):
        case = self.case
        self.sides = (("o", case.old), ("n", case.new))
        self.combos = {c: [] for c in self.atoms}
        for i, a in enumerate(case.arcs):
            for left in self.paths(a, "old", case.old):
                for right in self.paths(a, "new", case.new):
                    if max(len(left), len(right)) - 1 > self.budget["pathSteps"]:
                        raise Limit("pathSteps")
                    self.routes[a["src"]].append((i, left, right))
                    if len(self.routes[a["src"]]) > self.budget["candidates"]:
                        raise Limit("candidates")
        self.phases = set()
        self.phase_guards = {}
        self.header = None
        for k in self.routes[case.entry]:
            h = case.arcs[k[0]]["dst"]
            if any(self.rounds(h)):
                self.header = h
                self.loop(h)
                break
        for c in self.atoms:
            if c != self.header and c not in self.phases:
                self.interface(c)
            if case.old.mem and case.new.mem:
                self.atoms[c].append(("frame", "mem", "mem"))
            if len(self.rel(c)) > self.budget["candidates"]:
                raise Limit("candidates")
            self.log("obligations", cut=c, conjuncts=[show(a) for a in self.rel(c)],
                     incoming=[i for i, a in enumerate(case.arcs) if a["dst"] == c],
                     outgoing=[k[0] for k in self.routes[c]], exit=case.exit(c),
                     progress="total" if self.total else "partial")

    def rounds(self, h):
        for key in self.routes[h]:
            dst = self.case.arcs[key[0]]["dst"]
            if dst == h:
                yield key, None
            else:
                for back in self.routes[dst]:
                    if self.case.arcs[back[0]]["dst"] == h:
                        yield key, back

    def loop(self, h):
        """Generate formal coefficient equations for initialization and a full round."""
        case = self.case
        terms = [feature_term(f) for f in self.features(h, False) if isinstance(f[1], str)]
        shared = {("o", p): ("n", q) for p, q in zip(case.old.params, case.new.params)}
        initial = []
        for key in self.routes[case.entry]:
            if case.arcs[key[0]]["dst"] == h:
                _, env = self.transfer(key)
                initial.append([subst(env[t], shared) for t in terms])
        cut = case.cuts[case.cid[h]]
        a, b = trip(case.old, cut["old"], "o"), trip(case.new, cut["new"], "n")
        comparable = a and b and a[0] == b[0]
        steps, phases, keep = [], {}, set()
        for key, back in self.rounds(h):
            left, right = key[1:]
            if back:
                left, right = left + back[1][1:], right + back[2][1:]
            old, new = stride(case.old, left), stride(case.new, right)
            if comparable and old and new and abs(old) != abs(new):
                continue
            keep.add(key)
            if back:
                phases.setdefault(case.arcs[key[0]]["dst"], []).append((key, back))
            _, env = self.transfer((None, left, right))
            steps.append([env[t] for t in terms])
            self.log("step", cut=h, old=old, new=new)
        # Only synchronized return edges can establish the header. Every omitted
        # path still contributes to the universal coverage obligation at its source.
        self.routes[h] = [k for k in self.routes[h] if k in keep or case.exit(case.arcs[k[0]]["dst"])]
        if steps:
            self.affine(h, terms, initial, steps)
            for step in steps:
                for term, image in zip(terms, step):
                    self.bounds(h, term, image)
        self.phases = set(phases)
        for c, pairs in phases.items():
            self.routes[c] = list(dict.fromkeys(back for _, back in pairs))
            self.phase(h, c, pairs)

    def affine(self, c, terms, initial, steps):
        for row in modular.invariant(terms, initial, steps):
            atom = modular.atom(row, terms)
            if atom:
                self.atoms[c].append(atom)

    def phase(self, h, c, pairs):
        """Pull back the continuation guards. Push the header invariant to this cut."""
        def conditions(back):
            return [a for e, p in self.transfer(back)[0] if (a := lit_atom(e, p))]
        common = [a for a in conditions(pairs[0][1]) if all(a in conditions(b) for _, b in pairs)]
        solved = [solve_guard(a) if a[0] == "eq" else a for a in common]
        self.phase_guards[c] = solved
        fixed = {a[2]: a[3] for a in solved if a[0] == "eq" and a[2][0] in ("o", "n") and a[3][0] == "c"}
        sub = {a[2]: a[3] for a in self.atoms[h] if a[0] == "eq" and a[2][0] in ("o", "n")}
        terms = [feature_term(f) for f in self.features(c, False) if isinstance(f[1], str)]
        initial = []
        for key, _ in pairs:
            _, env = self.transfer(key)
            # Substitute a solved guard at the predecessor only for a waiting or unchanged register.
            unchanged = {t: v for t, v in fixed.items() if env[t] == t}
            initial.append([fixed.get(t, subst(subst(env[t], sub), unchanged)) for t in terms])
        self.affine(c, terms, initial, [])
        self.facts[c] = [a for a in solved if a not in self.atoms[c]]
        if self.facts[c]:
            self.log("strengthen", failure="need-stronger-fact", cut=c, branch=[show(a) for a in self.facts[c]])

    def interface(self, c):
        """Read the shared entry contract or pull observation equality through def-use."""
        case = self.case
        if case.old.lanes or case.new.lanes:
            self.lane_interface(c)
            return
        views = {(s, r): mask for s, r, mask in self.features(c)}
        atoms = self.atoms[c]

        def pair(x, y):
            if x in views and y in views:
                atoms.append(("eq", W, x, y))
                if c != case.entry and (views[x] != M32 or views[y] != M32):
                    atoms.append(("eq", W, feature_term((*x, views[x])), feature_term((*y, views[y]))))

        def read(e):
            if e[0] == "load" and e[1][1] == "mem" and e[2][0] in ("o", "n"):
                return (e[2][0], ("load", e[2][1]))
            return e

        def demand(x, y):
            # Congruence reduces equal observations to equal operands. A load
            # also has a reader slot at its address in the cut state.
            if x[0] == y[0] and x[0] not in ("c", "o", "n"):
                for u, v in zip(x[1:], y[1:], strict=True):
                    demand(u, v)
            u, v = read(x), read(y)
            if u in views and v in views:
                pair(u, v)
            elif x[0] != y[0] and is_term(u) and is_term(v) and (leaves(u) or leaves(v)):
                if (leaves(u) | leaves(v)) <= views.keys():
                    atoms.append(("eq", W, u, v))

        if c == case.entry:
            for p, q in zip(case.old.params, case.new.params):
                pair(("o", p), ("n", q))
            for p, q in zip(case.old.params, case.new.params):
                pair(("o", ("load", p)), ("n", ("load", q)))
            return
        incoming = [k for routes in self.routes.values() for k in routes if case.arcs[k[0]]["dst"] == c]
        if case.exit(c):
            cut = case.cuts[case.cid[c]]
            for x, y in zip(case.old.summary[cut["old"]][1][1], case.new.summary[cut["new"]][1][1], strict=True):
                demand(tag(x, "o"), tag(y, "n"))
        elif incoming:
            terms = [t for t in views if isinstance(t[1], str)]
            images = []
            for key in incoming:
                src = case.arcs[key[0]]["src"]
                sub = {a[2]: a[3] for a in self.rel(src) if a[0] == "eq" and a[2][0] in ("o", "n")}
                _, env = self.transfer(key)
                images.append([subst(env[t], sub) for t in terms])
            self.affine(c, terms, images, [])
        self.atoms[c] = list(dict.fromkeys(atoms))
        for key in incoming:
            _, env = self.transfer(key)
            for term, mask in views.items():
                if mask == M32 and term in env:
                    self.bounds(c, term, env[term])

    def bounds(self, c, term, image):
        """Constants in a transfer's bit diagram bound its image. Require the
        resulting predicates on every incoming arc in the descending chain.
        """
        if image[0] != "and":
            return
        logic, state = self.state()
        bits = logic.expr(image, state)
        known = sum(1 << i for i, b in enumerate(bits) if b <= 1)
        ones = sum(1 << i for i, b in enumerate(bits) if b == 1)
        if known:
            for atom in (("eq", W, ("and", term, ("c", known)), ("c", ones)),
                         ("natle", W, term, ("c", (M32 ^ known) | ones))):
                if atom not in self.atoms[c]:
                    self.atoms[c].append(atom)

    def lane_interface(self, c):
        """Predicate each register demand by the selects on its def-use path."""
        logic = Logic(self.budget["nodes"])
        cut = self.case.cuts[self.case.cid[c]]
        aliases = {("o", p): ("n", q) for p, q in zip(self.case.old.params, self.case.new.params)
                   if self.case.old.kind(p) == "b"}
        bits = {v: logic.word(v, 1) for v in aliases.values()}
        bits.update({u: bits[v] for u, v in aliases.items()})
        demands, masks = {}, set()

        def visit(x, y, condition):
            if not condition:
                return
            if x[0] == "sel":
                masks.update(leaves(x[1]))
                test = logic.expr(x[1], bits)[0]
                visit(x[2], y, logic.both(condition, test))
                visit(x[3], y, logic.both(condition, logic.neg(test)))
            elif y[0] == "sel":
                test = logic.expr(y[1], bits)[0]
                visit(x, y[2], logic.both(condition, test))
                visit(x, y[3], logic.both(condition, logic.neg(test)))
            elif x[0] == "o" and y[0] == "n":
                demands[x, y] = logic.either(demands.get((x, y), 0), condition)
            elif x[0] == y[0] and x[0] != "c":
                for u, v in zip(x[1:], y[1:], strict=True):
                    visit(u, v, condition)

        def outputs(side, prog, block):
            seq = [block]
            while not prog.is_ret(seq[-1]):
                edges = succs(prog, seq[-1])
                if len(edges) != 1 or edges[0] in seq:
                    raise ValueError("lane control flow")
                seq.append(edges[0])
            _, env = follow(prog, seq, side)
            return [subst_v(expr, env) for expr in prog.summary[seq[-1]][1][1]]

        left = outputs("o", self.case.old, cut["old"])
        right = outputs("n", self.case.new, cut["new"])
        for x, y in zip(left, right, strict=True):
            visit(x, y, 1)
        guarded = []
        for (x, y), condition in demands.items():
            for cube in logic.cubes(condition):
                atom = ("eq", W, x, y)
                for var, value in reversed(cube):
                    atom = ("guarded", ("eq", 1, var, ("c", value)), atom)
                guarded.append((cube, atom))
        self.atoms[c] = [a for _, a in sorted(guarded)] + [("eq", 1, x, y) for x, y in aliases.items() if x in masks]

    def state(self, c=None, entry=False):
        """Fresh variables with the entry contract or a shared frame."""
        logic = Logic(self.budget["nodes"])
        env = {}
        shared = entry or (c is not None and ("frame", "mem", "mem") in self.rel(c))
        for side, prog in self.sides:
            for r in prog.regs:
                width = 1 if prog.kind(r) == "b" else W
                if prog.kind(r) == "m":
                    env[side, r] = ("mem" if shared else side, ())
                elif entry and r in prog.inputs:
                    env[side, r] = logic.word(("input", prog.inputs[r]), width)
                elif entry and r not in prog.frees:
                    env[side, r] = logic.constant(0, width)
                else:
                    env[side, r] = logic.word((side, r), width)
        return logic, env

    def premise(self, c):
        logic, env = self.state(c)
        # Solved word equations reduce the BDD before conjoining the remaining predicates.
        for a in self.rel(c):
            if (a[0] == "eq" and a[2] in env and a[2] not in leaves(a[3])
                    and all(isinstance(v[1], str) for v in leaves(a[3]))):
                env[a[2]] = logic.expr(a[3], env, a[1])
        pre = 1
        for a in self.rel(c):
            pre = logic.both(pre, logic.atom(a, env))
        return logic, env, pre

    def check(self):
        failed, gaps = {}, []
        initial, state = self.state(entry=True)
        for a in self.rel(self.case.entry):
            if initial.atom(a, state) != 1:
                failed[self.case.entry, a] = "initialization"
        for c in self.atoms:
            logic, env, pre = self.premise(c)
            self.combos[c] = []
            if self.case.exit(c):
                cut = self.case.cuts[self.case.cid[c]]
                values = [[logic.expr(tag(e, s), env) for e in p.summary[cut[b]][1][1]]
                          for (s, p), b in zip(self.sides, ("old", "new"))]
                if any(logic.both(pre, logic.neg(logic.same(x, y))) for x, y in zip(*values, strict=True)):
                    gaps.append((c, "observation"))
                continue
            covered = 0
            for key in self.routes[c]:
                dst = self.case.arcs[key[0]]["dst"]
                conds, transfer = self.transfer(key)
                path = pre
                for e, pol in conds:
                    bit = logic.expr(e, env)[0]
                    path = logic.both(path, bit if pol else logic.neg(bit))
                if not path:
                    continue
                after = {t: logic.expr(e, env) for t, e in transfer.items()}
                # A phase is entered under the pullback of its branch guards.
                # Require the disjunction of the enabled legs for every source state.
                for a in self.phase_guards.get(dst, ()):
                    path = logic.both(path, logic.atom(a, after))
                if not path:
                    continue
                self.combos[c].append(key)
                covered = logic.either(covered, path)
                for a in self.atoms[dst]:
                    if logic.both(path, logic.neg(logic.atom(a, after))):
                        failed[dst, a] = "initialization" if c == self.case.entry else "preservation"
            if logic.both(pre, logic.neg(covered)):
                gaps.append((c, "coverage"))
        return failed, gaps

    def eliminate(self):
        """Houdini descending chain. Never promote a failed implication to a fact."""
        # Computing phase preconditions is a backward pass before forward elimination.
        for _ in range(self.budget["iterations"] - bool(self.phases)):
            failed, gaps = self.check()
            for (c, a), duty in failed.items():
                self.atoms[c].remove(a)
                self.log("remove", failure="need-weaker-interface", cut=c, atom=show(a), duty=duty)
            if not failed:
                for c, need in gaps:
                    self.log("open", failure="need-stronger-fact", cut=c, need=need)
                    self.unresolved.append(dict(cut=c, failure="need-stronger-fact", need=need))
                return not gaps
        raise Limit("iterations")

    def rank(self):
        """Prove unsigned descent on every backedge before proposing a measure."""
        if self.header is None:
            return None
        old = self.case.old
        h = self.case.cuts[self.case.cid[self.header]]["old"]
        paths = list(segments(old, h, h))
        if not paths:
            return None
        for r in old.regs:
            if old.kind(r) != "w":
                continue
            for path in paths:
                logic, env = self.state()
                conditions, after = follow(old, path, "o")
                if modular.delta(("o", r), after[r]) is None:
                    break
                bad = logic.le(env["o", r], logic.expr(after[r], env))
                for e, pol in conditions:
                    bit = logic.expr(e, env)[0]
                    bad = logic.both(bad, bit if pol else logic.neg(bit))
                if bad:
                    break
            else:
                return dict(header=h, reg=r)

    def rel(self, c):
        return self.atoms[c] + self.facts[c]

    def guards(self, c):
        """The one-sided atoms of a cut: they restrict when an arc may enter it."""
        return [a for a in self.rel(c) if one_sided(a)]

    def lits(self, key):
        """Enabling literals of one arc combination, over the source cut variables."""
        a = self.case.arcs[key[0]]
        out, env = self.transfer(key)
        for f in self.guards(a["dst"]):
            lit = atom_lit(f)
            if lit is not None:
                out.append((subst(lit[0], env), lit[1]))
        uniq = []
        for x in out:
            if x not in uniq:
                uniq.append(x)
        return uniq

    def progress(self):
        """No arc lets both sides wait, and the wait arcs of each side form no cycle."""
        for a in self.case.arcs:
            if not a["oldMoves"] and not a["newMoves"]:
                return f"arc {a['src']}->{a['dst']} lets both sides wait"
        for side in ("oldMoves", "newMoves"):
            edges = {(a["src"], a["dst"]) for a in self.case.arcs if not a[side]}
            reach = set(edges)
            for _ in range(len(self.case.cuts)):
                reach |= {(x, z) for x, y in reach for y2, z in edges if y == y2}
            if any(x == y for x, y in reach):
                return f"the arcs on which the {side[:3]} side waits form a cycle"
        return None

    def run(self):
        try:
            bad = self.progress()
            if bad:
                self.log("progress", failure="try-other-cut", detail=bad)
                self.unresolved.append(dict(cut=None, failure="try-other-cut", need="progress"))
                self.status = "UNKNOWN"
                return self.result()
            self.prepare()
            ok = self.eliminate()
            self.rank_ = self.rank() if self.total else None
            if self.total and self.rank_ is None:
                ok = False
                self.unresolved.append(dict(cut=None, failure="need-stronger-fact", need="rank"))
            self.status = "DISCOVERED" if ok else "UNRESOLVED"
            if not ok and any(u["need"] in ("observation", "coverage") for u in self.unresolved):
                if self.loopy():
                    self.log("realign", failure="try-other-cut", detail="open loop obligation")
                    self.unresolved.append(dict(cut=None, failure="try-other-cut", need="alignment"))
                try:
                    self.refutation()
                except (Limit, RecursionError) as limit:
                    self.log("difference", failure="verifier-limit", limit=str(limit))
        except (Limit, RecursionError) as e:
            self.log("budget", failure="verifier-limit", limit=str(e))
            self.unresolved.append(dict(cut=None, failure="verifier-limit", need=str(e)))
            self.status = "UNKNOWN"
        return self.result()

    def difference(self, logic, initial, old, new):
        """Solve both path conditions and one unequal observable projection."""
        case = self.case
        both = logic.both(old[1], new[1])
        if not both:
            return False
        for index, (x, y) in enumerate(zip(old[2], new[2], strict=True)):
            address = None
            if isinstance(x[0], str):
                address = logic.word("observed-address")
                x, y = logic.load(x, address), logic.load(y, address)
            bad = logic.both(both, logic.neg(logic.equal(x, y)))
            if bad:
                model = logic.model(bad)
                inp = dict(params=[model(initial["o", r]) for r in case.old.params],
                           oldFree={r: model(initial["o", r]) for r in case.old.frees},
                           newFree={r: model(initial["n", r]) for r in case.new.frees},
                           memory=[[model(a), model(v)] for a, v in logic.reads.get("mem", {}).items()])
                witness = dict(input=inp, steps=[old[0], new[0]], index=index,
                               address=None if address is None else model(address),
                               old=model(x), new=model(y))
                ok, _, out = check_difference(self.result(), witness, self.budget["leanSeconds"])
                if ok:
                    self.status, self.counterexample = "REFUTED", witness
                    return True
                self.log("difference", failure="need-stronger-fact", error=first_error(out) or out[:200])
        return False

    def refutation(self):
        """Solve paired, returning paths from the actual entry. Bounds only limit
        refutation search. A gap or a non-return is never a witness.
        """
        logic, initial = self.state(entry=True)
        active = [(s, p, p.order[0], initial, 1) for s, p in self.sides]
        returns = {"o": [], "n": []}
        for depth in range(1, self.budget["pathSteps"] + 1):
            if not active:
                break
            following = []
            for side, prog, block, env, path in active:
                defs, term = prog.summary[block]

                def value(e):
                    return logic.expr(tag(e, side), env)

                if term[0] == "ret":
                    result = (depth, path, [value(e) for e in term[1]])
                    returns[side].append(result)
                    for other in returns["n" if side == "o" else "o"]:
                        old, new = (result, other) if side == "o" else (other, result)
                        if self.difference(logic, initial, old, new):
                            return
                    continue
                state = {(side, r): value(e) for r, e in defs.items()}
                if term[0] == "jmp":
                    following.append((side, prog, term[1], state, path))
                else:
                    cond = value(term[1])[0]
                    for target, guard in ((term[2], cond), (term[3], logic.neg(cond))):
                        enabled = logic.both(path, guard)
                        if enabled:
                            following.append((side, prog, target, state, enabled))
            if len(following) > self.budget["candidates"]:
                raise Limit("paths")
            active = following

    def loopy(self):
        return any(a["src"] == a["dst"] or any(b["src"] == a["dst"] and b["dst"] == a["src"] for b in self.case.arcs)
                   for a in self.case.arcs)

    def result(self):
        case = self.case
        arcs = []
        for ai, a in enumerate(case.arcs):
            keys = [k for k in self.combos.get(a["src"], []) if k[0] == ai]
            arcs.append(dict(a, combos=[dict(old=list(k[1]), new=list(k[2]),
                                             enabling=[("" if p else "not ") + show(e) for e, p in self.lits(k)])
                                        for k in sorted(keys)]))
        return dict(schema="RelfindSolution/v1", name=case.name, status=self.status,
                    hinted=bool(self.hints), old=case.old.text, new=case.new.text,
                    alignment=dict(cuts=[[c["id"], c["old"], c["new"]] for c in case.cuts],
                                   arcs=[[a["src"], a["dst"], a["oldMoves"], a["newMoves"],
                                          dict(oldHit=a["oldHit"], newHit=a["newHit"])] for a in case.arcs],
                                   entry=case.entry),
                    fingerprint=self.fp, relations={c["id"]: [enc(x) for x in self.atoms[c["id"]] + self.facts[c["id"]]]
                               for c in case.cuts},
                    facts={c["id"]: [enc(x) for x in self.guards(c["id"])] for c in case.cuts},
                    arcs=arcs, rank=getattr(self, "rank_", None), total=self.total,
                    ranges=[dict(cut=c, bound=enc(a)) for c in self.atoms for a in self.rel(c) if a[0] == "natle"],
                    unresolved=self.unresolved, counterexample=self.counterexample,
                    attempts=self.attempts)


def addresses(prog):
    """Registers that some `load` reads as its address."""
    out = []
    for b in prog.order:
        for ins in prog.blocks[b]["instrs"]:
            w = ins.replace(",", " ").split()
            if len(w) >= 4 and w[2] == "load" and w[3] not in out:
                out.append(w[3])
    return out


def bullet(lines):
    return ["· " + lines[0]] + ["  " + x for x in lines[1:]]


def succs(prog, b):
    t = prog.summary[b][1]
    return [t[1]] if t[0] == "jmp" else [t[2], t[3]] if t[0] == "br" else []


def enc(x):
    """Tuples to JSON lists, recursively."""
    if isinstance(x, tuple):
        return [enc(y) for y in x]
    return x


def dec(x):
    if isinstance(x, list):
        return tuple(dec(y) for y in x)
    return x


def discover(old, new, alignment, *, total=False, budget=None, hints=None, name="case"):
    """Run the discoverer. Hints have no authority over obligations."""
    return Discovery(Case(old, new, alignment, name), budget, total, hints).run()


# ---------------------------------------------------------------------------
# Lean rendering of a solution. The renderer reads only the solution: the
# programs, the alignment, the relations, the arc combinations and the rank.

IMPORTS = """import RegionCore.Simulation
import RegionCore.Relation
import RegionCore.Alignment

"""

PRELUDE = """open RegionCore RegionCore.Machine

namespace RegionDiscovery

set_option linter.unusedSimpArgs false

abbrev W := BitVec 32

/-- `a ≠ b` in the closed relation syntax. -/
def neAtom (w : Nat) (a b : Term w) : Atom := .guarded (.eq w a b) (.eq 1 (.const 0#1) (.const 1#1))

theorem imp_false_bit (P : Prop) : (P → (0#1 : BitVec 1) = 1#1) ↔ ¬ P :=
  ⟨fun h p => absurd (h p) (by decide), fun h p => absurd p h⟩

/-- A mask bit as a one-bit value. -/
def bit (b : Bool) (w : Nat) : BitVec w := if b then 1 else 0

/-- A memory write. -/
def wr (m : W → W) (a v : W) : W → W := fun x => if x = a then v else m x

macro "gclose" : tactic => `(tactic| first
  | assumption
  | with_reducible rfl
  | ((try dsimp only); bv_omega)
  | (simp only [BitVec.and_assoc, BitVec.reduceAnd, BitVec.add_zero, BitVec.zero_add] <;>
      first | with_reducible rfl | bv_omega)
  | simp_all
  | (simp_all <;> bv_omega))

macro "infeasible" : tactic => `(tactic| first
  | (exfalso; bv_omega)
  | (exfalso; simp_all)
  | simp_all)
"""


class Render:
    def __init__(self, sol, ns):
        self.sol, self.ns = sol, ns
        self.case = Case(sol["old"], sol["new"], sol["alignment"], sol["name"])
        self.rel = {c: [dec(a) for a in atoms] for c, atoms in sol["relations"].items()}
        # Guards come from the relations themselves, not from a saved list.
        self.facts = {c: [a for a in atoms if one_sided(a)] for c, atoms in self.rel.items()}
        self.lanes = self.case.old.lanes or self.case.new.lanes
        self.out = []
        self.obligations = 0
        self.L = " L" if self.lanes else ""
        self.slot_numbers = {side: first_indices(r for r, _ in self.slots(prog))
                             for side, prog in (("o", self.case.old), ("n", self.case.new))}

    def emit(self, s=""):
        self.out.append(s)

    # -- names
    def field(self, r):
        return "r_" + r

    def ty(self, prog, r):
        k = prog.kind(r)
        base = "Bool" if k == "b" else "(W → W)" if k == "m" else "W"
        return f"(Fin L → {base})" if self.lanes else base

    def M(self, side):
        return ("oldM" if side == "o" else "newM") + self.L

    def S(self, side):
        return ("OS" if side == "o" else "NS") + self.L

    def lit(self, v, kind):
        if kind == "b":
            return "true" if v else "false"
        return f"{v & M32}#32"

    # -- expressions. `var(tagged)` gives the text of a variable.
    def expr(self, e, var, lane=False):
        k = e[0]
        if k in ("o", "n", "v"):
            return var(e)
        if k == "c":
            if isinstance(e[1], bool):
                return "true" if e[1] else "false"
            return f"{e[1]}#32"
        if k in ("add", "sub", "and", "xor"):
            op = {"add": "+", "sub": "-", "and": "&&&", "xor": "^^^"}[k]
            return f"({self.expr(e[1], var)} {op} {self.expr(e[2], var)})"
        if k == "eq":
            return f"({self.expr(e[1], var)} = {self.expr(e[2], var)})"
        if k == "band":
            return f"({self.expr(e[1], var)} && {self.expr(e[2], var)})"
        if k == "bnot":
            return f"(!{self.expr(e[1], var)})"
        if k == "sel":
            c = e[1]
            cs = self.expr(c, var)
            if c[0] != "eq":
                cs = f"({cs} = true)"
            return f"(if {cs} then {self.expr(e[2], var)} else {self.expr(e[3], var)})"
        if k == "load":
            return f"({self.expr(e[1], var)} {self.expr(e[2], var)})"
        if k == "store":
            return f"(wr {self.expr(e[1], var)} {self.expr(e[2], var)} {self.expr(e[3], var)})"
        raise ValueError(k)

    def state(self, prog, pc, env, var):
        """A state literal. In lane mode a changed field is a function of `l`."""
        parts = [str(pc)]
        for r in prog.regs:
            e = env[r]
            if self.lanes and not (e[0] in ("o", "n", "v") and e[1] == r):
                if e[0] in ("o", "n", "v"):
                    parts.append(var(e, None))
                else:
                    parts.append(f"(fun l => {self.expr(e, lambda x: var(x, 'l'))})")
            elif self.lanes:
                parts.append(var(e, None))
            else:
                parts.append(self.expr(e, lambda x: var(x, None)))
        return "⟨" + ", ".join(parts) + "⟩"

    # -- the machines
    def machine(self, side, prog):
        S, M = ("OS", "oldM") if side == "o" else ("NS", "newM")
        self.emit(f"structure {S}{' (L : Nat)' if self.lanes else ''} where")
        self.emit("  pc : Nat")
        for r in prog.regs:
            self.emit(f"  {self.field(r)} : {self.ty(prog, r)}")
        self.emit()
        obs = self.obs_type(prog)
        self.emit(f"abbrev {M}{' (L : Nat)' if self.lanes else ''} : Machine where")
        self.emit(f"  State := {S}{self.L}")
        self.emit(f"  Obs := {obs}")
        self.emit("  step s := match s.pc with")

        def sv(x, lane):
            return f"s.{self.field(x[1])}" + (f" {lane}" if lane else "")
        for b in prog.order:
            benv, term = prog.summary[b]
            if term[0] == "ret":
                self.emit(f"    | {prog.pc(b)} => .done {self.tuple_(term[1], lambda e: self.obs_expr(e, sv))}")
                continue
            if term[0] == "jmp":
                self.emit(f"    | {prog.pc(b)} => .next {self.state(prog, prog.pc(term[1]), benv, sv)}")
            else:
                c = self.expr(term[1], lambda x: sv(x, None))
                self.emit(f"    | {prog.pc(b)} => if {c} then .next {self.state(prog, prog.pc(term[2]), benv, sv)}")
                self.emit(f"        else .next {self.state(prog, prog.pc(term[3]), benv, sv)}")
        self.emit("    | _ => .undef")
        self.emit()

    def obs_type(self, prog):
        rets = [prog.summary[b][1][1] for b in prog.order if prog.is_ret(b)]
        n = len(rets[0])
        kinds = []
        for e in rets[0]:
            kinds.append("(W → W)" if e[0] in ("store",) or e == ("v", "mem") else "W")
        if self.lanes:
            kinds = [f"(Fin L → {k})" for k in kinds]
        return kinds[0] if n == 1 else " × ".join(kinds)

    def obs_expr(self, e, var):
        if self.lanes:
            if e[0] == "v":
                return var(e, None)
            return f"(fun l => {self.expr(e, lambda x: var(x, 'l'))})"
        return self.expr(e, lambda x: var(x, None))

    def tuple_(self, items, f):
        xs = [f(e) for e in items]
        return xs[0] if len(xs) == 1 else "(" + ", ".join(xs) + ")"

    # -- readers and relations
    def slots(self, prog):
        out = [(r, prog.kind(r)) for r in prog.regs if prog.kind(r) != "m"]
        if prog.mem:
            out += [(("load", r), "w") for r in prog.regs if prog.kind(r) == "w"]
        return out

    def slot(self, side, r):
        return self.slot_numbers[side][r]

    def readers(self):
        for side, prog, name in (("o", self.case.old, "oldRd"), ("n", self.case.new, "newRd")):
            S = self.S(side)
            arg = " (l : Fin L)" if self.lanes else ""
            self.emit(f"def {name} (s : {S}){arg} : Reader := fun w slot => match slot with")
            for i, (r, k) in enumerate(self.slots(prog)):
                lane = " l" if self.lanes else ""
                if isinstance(r, tuple):
                    self.emit(f"  | {i} => (s.r_mem s.{self.field(r[1])}).setWidth w")
                elif k == "b":
                    self.emit(f"  | {i} => bit (s.{self.field(r)}{lane}) w")
                else:
                    self.emit(f"  | {i} => (s.{self.field(r)}{lane}).setWidth w")
            self.emit("  | _ => 0")
            self.emit()

    def term(self, t, w):
        k = t[0]
        if k in ("o", "n"):
            return f"(.{'oldRead' if k == 'o' else 'newRead'} {self.slot(k, t[1])})"
        if k == "c":
            return f"(.const {int(t[1])}#{w})"
        return f"(.{k} {self.term(t[1], w)} {self.term(t[2], w)})"

    def atom(self, a):
        if a[0] == "eq":
            return f".eq {a[1]} {self.term(a[2], a[1])} {self.term(a[3], a[1])}"
        if a[0] == "ne":
            return f"neAtom {a[1]} {self.term(a[2], a[1])} {self.term(a[3], a[1])}"
        if a[0] == "guarded":
            return f".guarded ({self.atom(a[1])}) ({self.atom(a[2])})"
        if a[0] == "natle":
            return f".natLe {a[1]} {self.term(a[2], a[1])} {self.term(a[3], a[1])}"
        raise ValueError(a)

    def plain_term(self, t, w, so, sn, lane):
        k = t[0]
        if k in ("o", "n"):
            s = so if k == "o" else sn
            prog = self.case.old if k == "o" else self.case.new
            if isinstance(t[1], tuple):
                return f"({s}.r_mem {s}.{self.field(t[1][1])})"
            v = f"{s}.{self.field(t[1])}" + (f" {lane}" if lane else "")
            return f"bit ({v}) {w}" if prog.kind(t[1]) == "b" else v
        if k == "c":
            return f"{int(t[1])}#{w}"
        op = {"add": "+", "sub": "-", "and": "&&&"}[k]
        return f"({self.plain_term(t[1], w, so, sn, lane)} {op} {self.plain_term(t[2], w, so, sn, lane)})"

    def plain(self, a, so, sn, lane):
        if a[0] in ("eq", "ne"):
            s = f"{self.plain_term(a[2], a[1], so, sn, lane)} = {self.plain_term(a[3], a[1], so, sn, lane)}"
            return f"({s})" if a[0] == "eq" else f"¬ ({s})"
        if a[0] == "guarded":
            return f"({self.plain(a[1], so, sn, lane)} → {self.plain(a[2], so, sn, lane)})"
        if a[0] == "natle":
            return (f"(({self.plain_term(a[2], a[1], so, sn, lane)}).toNat ≤ "
                    f"({self.plain_term(a[3], a[1], so, sn, lane)}).toNat)")
        if a[0] == "frame":
            return f"({so}.{self.field(a[1])} = {sn}.{self.field(a[2])})"
        raise ValueError(a)

    def typed(self, c):
        return [a for a in self.rel[c] if a[0] != "frame"]

    def frames(self, c):
        return [a for a in self.rel[c] if a[0] == "frame"]

    def relations(self):
        for i, cut in enumerate(self.case.cuts):
            c = cut["id"]
            atoms = self.typed(c)
            self.emit(f"/-- Cut `{c}`: old `{cut['old']}`, new `{cut['new']}`. -/")
            body = ",\n   ".join(self.atom(a) for a in atoms)
            self.emit(f"def rel{i} : Relation := [{body}]")
            lane = "l" if self.lanes else None
            rhs = " ∧ ".join(self.plain(a, "so", "sn", lane) for a in atoms) or "True"
            arg = " (l : Fin L)" if self.lanes else ""
            self.emit(f"theorem rel{i}_iff (so : {self.S('o')}) (sn : {self.S('n')}){arg} :")
            self.emit(f"    rel{i}.holds (oldRd so{' l' if self.lanes else ''}) (newRd sn{' l' if self.lanes else ''}) ↔")
            self.emit(f"      {rhs} := by")
            self.emit(f"  simp only [rel{i}, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,")
            self.emit("    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]")
            self.emit()
        self.emit(f"def V{' {L : Nat}' if self.lanes else ''} : Nat → {self.S('o')} → {self.S('n')} → Prop")
        for i, cut in enumerate(self.case.cuts):
            c = cut["id"]
            parts = [f"so.pc = {self.case.old.pc(cut['old'])}", f"sn.pc = {self.case.new.pc(cut['new'])}"]
            parts += [self.plain(a, "so", "sn", None) for a in self.frames(c)]
            if self.lanes:
                parts.append(f"∀ l, rel{i}.holds (oldRd so l) (newRd sn l)")
            else:
                parts.append(f"rel{i}.holds (oldRd so) (newRd sn)")
            self.emit(f"  | {i}, so, sn => " + " ∧ ".join(parts))
        self.emit("  | _, _, _ => False")
        self.emit()

    # -- arcs and progress
    def arc_list(self):
        seen = []
        for a in self.sol["arcs"]:
            t = (self.case.cid[a["src"]], self.case.cid[a["dst"]], a["oldMoves"], a["newMoves"])
            if t not in seen:
                seen.append(t)
        return seen

    def ranks(self, arcs):
        def rank(side):
            r = {i: 0 for i in range(len(self.case.cuts))}
            for _ in range(len(r) + 1):
                for s, d, om, nm in arcs:
                    moves = om if side == "o" else nm
                    if not moves and r[s] <= r[d]:
                        r[s] = r[d] + 1
            return r
        return rank("o"), rank("n")

    def rank_fn(self, name, r):
        self.emit(f"def {name} : Nat → Nat")
        for i, v in sorted(r.items()):
            if v:
                self.emit(f"  | {i} => {v}")
        self.emit("  | _ => 0")
        self.emit()

    # -- proof of one cut
    def local(self, side, r):
        return f"{side}_{r}"

    def cover(self):
        arcs = self.arc_list()
        self.emit(f"theorem cover{' {L : Nat}' if self.lanes else ''} : ∀ i so sn, V i so sn → ∀ n o, "
                  f"({self.M('o')}).run n so = .done o →")
        self.emit(f"    (∃ o', ({self.M('n')}).Returns sn o' ∧ o = o') ∨")
        self.emit(f"    ∃ a ∈ arcs, a.src = i ∧ ArcLeg ({self.M('o')}) ({self.M('n')}) V a so sn := by")
        self.emit("  intro i so sn v n o hn")
        for side, prog in (("o", self.case.old), ("n", self.case.new)):
            names = ", ".join(self.local(side, r) for r in prog.regs)
            self.emit(f"  obtain ⟨p{side}, {names}⟩ := {'so' if side == 'o' else 'sn'}")
        self.emit("  match i, v with")
        for i, cut in enumerate(self.case.cuts):
            self.cut_proof(i, cut, arcs)
        self.emit("  | _ + " + str(len(self.case.cuts)) + ", v => exact v.elim")
        self.emit()

    def cut_proof(self, i, cut, arcs):
        c = cut["id"]
        nf = len(self.frames(c))
        fr = "".join(f"hf{j}, " for j in range(nf))
        self.emit(f"  | {i}, ⟨hpo, hpn, {fr}hr⟩ =>")
        ind = "    "
        self.emit(ind + "simp only at hpo hpn" + "".join(f" hf{j}" for j in range(nf)))
        self.emit(ind + "subst hpo hpn")
        sub = {}
        atoms = self.typed(c)
        if not self.lanes:
            self.emit(ind + f"rw [rel{i}_iff] at hr")
            self.emit(ind + "try simp only at hr")
            if len(atoms) == 1:
                self.emit(ind + "have h0 := hr")
            elif atoms:
                self.emit(ind + "obtain ⟨" + ", ".join(f"h{j}" for j in range(len(atoms))) + "⟩ := hr")
        # Substitute solved variables: frames, then `x = t` atoms.
        order = [(("o", a[1]), ("n", a[2])) for a in self.frames(c)]
        if not self.lanes:
            for a in atoms:
                if a[0] == "eq" and a[1] == W:
                    order.append((a[2], a[3]))
        for lhs, rhs in order:
            for v, t in ((lhs, rhs), (rhs, lhs)):
                if v[0] in ("o", "n") and not isinstance(v[1], tuple) and v not in sub:
                    t2 = subst(t, sub)
                    if v not in leaves(t2) and all(x[0] in ("o", "n") for x in leaves(t2) | {v}):
                        sub = {k: subst(x, {v: t2}) for k, x in sub.items()}
                        sub[v] = t2
                        self.emit(ind + f"subst {self.local(*v)}")
                        break
        self.sub = sub
        self.cur_src = i
        if self.case.exit(c):
            self.exit_proof(i, cut, ind)
            return
        combos = []
        for a in self.sol["arcs"]:
            if a["src"] != c:
                continue
            for k in a["combos"]:
                combos.append((a, k))
        leaves_ = []
        for a, k in combos:
            ls = self.combo_lits(a, k)
            leaves_.append((a, k, ls))
        keys = []
        for _, _, ls in leaves_:
            for s, _ in ls:
                if s not in keys:
                    keys.append(s)
        self.tree(i, leaves_, keys, {}, ind, arcs)

    def var_text(self, x, lane=None):
        if isinstance(x[1], tuple):
            return f"({self.var_text((x[0], 'mem'))} {self.var_text((x[0], x[1][1]))})"
        y = subst(x, self.sub) if x in self.sub else x
        if y != x:
            return self.expr(y, lambda z: self.var_text(z, lane))
        name = self.local(x[0], x[1])
        return f"{name} {lane}" if lane else name

    def combo_lits(self, a, k):
        old, new = self.case.old, self.case.new
        oc, oenv = follow(old, k["old"], "o")
        nc, nenv = follow(new, k["new"], "n")
        env = {("o", r): oenv[r] for r in old.regs}
        env.update({("n", r): nenv[r] for r in new.regs})
        lits = list(oc) + list(nc)
        for f in self.facts.get(a["dst"], []):
            lit = atom_lit(f)
            if lit is not None:
                lits.append((subst(lit[0], env), lit[1]))
        out = []
        for e, p in lits:
            s = self.expr(e, lambda z: self.var_text(z))
            if (s, p) not in out:
                out.append((s, p))
        return out

    def tree(self, i, leaves_, keys, assign, ind, arcs):
        for line in self.tree_lines(i, leaves_, assign):
            self.emit(ind + line)

    def tree_lines(self, i, leaves_, assign):
        cons = [(a, k, ls) for a, k, ls in leaves_ if all(assign.get(s, p) == p for s, p in ls)]
        if not cons:
            self.obligations += 1
            return ["infeasible"]
        a, k, ls = cons[0]
        open_ = [s for s, _ in ls if s not in assign]
        if not open_:
            return self.leaf(i, a, k, ls, assign)
        s = open_[0]
        out = [f"by_cases c{len(assign)} : {s}"]
        for val in (True, False):
            out += bullet(self.tree_lines(i, leaves_, dict(assign, **{s: val})))
        return out

    def leaf(self, i, a, k, ls, assign):
        self.obligations += 1
        old, new = self.case.old, self.case.new
        names = {s: f"c{j}" for j, s in enumerate(assign)}
        oc, oenv = follow(old, k["old"], "o")
        nc, nenv = follow(new, k["new"], "n")
        hyp_o = [names[self.expr(e, lambda z: self.var_text(z))] for e, _ in oc]
        hyp_n = [names[self.expr(e, lambda z: self.var_text(z))] for e, _ in nc]

        def sv(x, lane):
            return self.var_text(x, lane)
        dst = self.case.cid[a["dst"]]
        dcut = self.case.cuts[dst]
        to = self.state(old, old.pc(dcut["old"]), oenv, sv)
        tn = self.state(new, new.pc(dcut["new"]), nenv, sv)
        src = self.case.cid[a["src"]]
        arc = f"⟨{src}, {dst}, {str(a['oldMoves']).lower()}, {str(a['newMoves']).lower()}⟩"
        if a["oldMoves"]:
            m = len(k["old"]) - 1
            simp = ", ".join([f"Machine.run", self.M("o").split()[0]] + hyp_o + ["↓reduceIte"])
            oleg = f"⟨{m}, by decide, by simp only [{simp}]⟩"
        else:
            oleg = "rfl"
        if a["newMoves"]:
            m = len(k["new"]) - 1
            simp = ", ".join([f"Machine.run", self.M("n").split()[0]] + hyp_n + ["↓reduceIte"])
            nleg = f"⟨{m}, by simp only [{simp}]⟩"
        else:
            nleg = "rfl"
        rel = self.rel_proof(dst, "")
        fr = "".join("rfl, " for _ in self.frames(a["dst"]))
        return [f"exact .inr ⟨{arc}, by decide, rfl, {to},", f"    {tn},", f"    {oleg},", f"    {nleg},",
                f"    rfl, rfl, {fr}{rel}⟩"]

    def rel_proof(self, j, ind):
        c = self.case.cuts[j]["id"]
        atoms = self.typed(c)
        if self.lanes:
            src = self.cur_src
            return (f"fun l => (rel{j}_iff _ _ l).mpr (by have h := (rel{src}_iff _ _ l).mp (hr l); "
                    f"{self.lane_close()})")
        if not atoms:
            return f"(rel{j}_iff _ _).mpr trivial"

        def proof(a):
            if a[0] == "natle":
                return "by dsimp only; first | decide | (rw [BitVec.toNat_and]; exact Nat.and_le_right)"
            if a[0] == "eq" and a[2][0] == "and" and a[2][2][0] == "c" and a[3][0] == "c":
                mask = a[2][2][1]
                if mask & (mask + 1) == 0:
                    return (f"by dsimp only; have law : ∀ x : W, (x &&& {mask}#32).toNat = x.toNat % {mask + 1} "
                            f":= fun x => (by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ {mask.bit_length()}); "
                            "simp only [← BitVec.toNat_inj, law, BitVec.toNat_add, "
                            "BitVec.toNat_sub, BitVec.toNat_ofNat] at * <;> omega")
                return "by dsimp only; first | decide | simp only [BitVec.and_assoc, BitVec.reduceAnd, BitVec.and_zero]"
            return "by gclose"

        if len(atoms) == 1:
            return f"(rel{j}_iff _ _).mpr ({proof(atoms[0])})"
        return f"(rel{j}_iff _ _).mpr ⟨" + ", ".join(map(proof, atoms)) + "⟩"

    def lane_close(self):
        bools = [f"{self.local('o', r)} l" for r in self.case.old.regs if self.case.old.kind(r) == "b"]
        bools += [f"{self.local('n', r)} l" for r in self.case.new.regs if self.case.new.kind(r) == "b"]
        cases = " <;> ".join(f"cases hb{j} : {b}" for j, b in enumerate(bools))
        return f"revert h; {cases} <;> simp_all [bit]" if bools else "simp_all"

    def exit_proof(self, i, cut, ind):
        self.obligations += 1
        old, new = self.case.old, self.case.new
        ot = old.summary[cut["old"]][1][1]
        nt = new.summary[cut["new"]][1][1]

        def tv(side):
            return lambda x, lane: self.var_text((side, x[1]) if x[0] == "v" else x, lane)
        oo = self.tuple_(ot, lambda e: self.obs_expr(e, tv("o")))
        no = self.tuple_(nt, lambda e: self.obs_expr(e, tv("n")))
        self.emit(ind + f"have e : o = {oo} := Returns.unique ⟨n, hn⟩ (Returns.of_step (by simp only [oldM]))")
        if self.lanes:
            proof = self.obs_lane_proof(i, len(ot))
        else:
            proof = self.obs_proof(len(ot))
        self.emit(ind + f"exact .inl ⟨{no}, Returns.of_step (by simp only [newM]), e.trans ({proof})⟩")

    def obs_proof(self, n):
        if n == 1:
            return "by gclose"
        inner = "by gclose"
        for _ in range(n - 1):
            inner = f"Prod.ext (by gclose) ({inner})"
        return inner

    def obs_lane_proof(self, i, n):
        if n != 1:
            raise ValueError("lane observations must be one vector")
        return (f"funext fun l => by have h := (rel{i}_iff _ _ l).mp (hr l); "
                f"{self.lane_close()}")

    # -- the old-side rank
    def total_proof(self):
        rk = self.sol["rank"]
        old = self.case.old
        entry = old.order[0]
        self.emit("theorem oldTotal : OldTotal oldM entryO (fun _ => True) := by")
        self.emit("  refine ⟨⟨default, trivial⟩, fun z _ => ?_⟩")
        if rk is None or rk.get("header") is None:
            raise ValueError("straight-line old programs need no rank; not supported here")
        h, reg = rk["header"], rk["reg"]
        hpc = old.pc(h)
        self.emit(f"  have loop : ∀ s : OS, s.pc = {hpc} → ∃ o, oldM.Returns s o := by")
        self.emit(f"    refine returns_of_measure (M := oldM) (fun s => s.pc = {hpc}) "
                  f"(fun s => s.{self.field(reg)}.toNat) ?_")
        self.emit("    intro s hs")
        names = ", ".join(self.local("o", r) for r in old.regs)
        self.emit(f"    obtain ⟨po, {names}⟩ := s")
        self.emit("    simp only at hs")
        self.emit("    subst hs")
        self.sub = {}
        paths = self.old_paths(h, h)
        self.old_tree(paths, {}, "    ", hpc, reg)
        # From the entry to the header.
        self.emit("  show ∃ o, oldM.Returns (entryO z) o")
        epaths = self.old_paths(entry, h)
        if len(epaths) != 1 or epaths[0][0] != "at" or epaths[0][1]:
            raise ValueError("the entry must reach the header on one straight path")
        _, conds, seq, env = epaths[0]
        st = self.state(old, hpc, env, lambda x, lane: f"(entryO z).{self.field(x[1])}")
        self.emit(f"  obtain ⟨o, ret⟩ := loop {st} rfl")
        self.emit(f"  exact ⟨o, Returns.of_reaches ⟨{len(seq) - 1}, by simp only [Machine.run, oldM]⟩ ret⟩")
        self.emit()

    def old_paths(self, start, target):
        old = self.case.old
        out = []

        def go(seq):
            if len(seq) > 40:
                raise ValueError("old path too long")
            b = seq[-1]
            t = old.summary[b][1]
            if t[0] == "ret":
                conds, env = follow(old, seq, "o")
                out.append(("done", conds, seq, old.summary[b][1][1], env))
                return
            for nb in succs(old, b):
                s2 = seq + [nb]
                if nb == target:
                    conds, env = follow(old, s2, "o")
                    out.append(("at", conds, s2, env))
                else:
                    go(s2)
        go([start])
        return out

    def old_tree(self, paths, assign, ind, hpc, reg):
        for line in self.old_lines(paths, assign, hpc, reg):
            self.emit(ind + line)

    def old_lines(self, paths, assign, hpc, reg):
        def key(e):
            return self.expr(e, lambda z: self.var_text(z))
        cons = [p for p in paths if all(assign.get(key(e), b) == b for e, b in p[1])]
        if not cons:
            return ["infeasible"]
        p = cons[0]
        open_ = [key(e) for e, _ in p[1] if key(e) not in assign]
        if open_:
            out = [f"by_cases c{len(assign)} : {open_[0]}"]
            for val in (True, False):
                out += bullet(self.old_lines(paths, dict(assign, **{open_[0]: val}), hpc, reg))
            return out
        names = {s: f"c{j}" for j, s in enumerate(assign)}
        hyps = [names[key(e)] for e, _ in p[1]]
        simp = ", ".join(["Machine.run", "oldM"] + hyps + ["↓reduceIte"])
        old = self.case.old
        if p[0] == "done":
            _, conds, seq, rets, env = p
            obs = self.tuple_([subst_v(e, {r: env[r] for r in old.regs}) for e in rets],
                              lambda e: self.expr(e, lambda z: self.var_text(z)))
            return [f"exact .inl ⟨{obs}, ⟨{len(seq)}, by simp only [{simp}]⟩⟩"]
        _, conds, seq, env = p
        st = self.state(old, hpc, env, lambda x, lane: self.var_text(x, lane))
        return [f"refine .inr ⟨{len(seq) - 1}, {st}, by decide, by simp only [{simp}], rfl, ?_⟩",
                f"show ({self.expr(env[reg], lambda z: self.var_text(z))}).toNat < "
                f"{self.var_text(('o', reg))}.toNat",
                "bv_omega"]

    # -- the whole case
    def render(self):
        old, new = self.case.old, self.case.new
        self.emit(f"/-! ## {self.sol['name']} -/")
        self.emit()
        self.emit(f"namespace {self.ns}")
        self.emit()
        if self.lanes:
            self.emit("variable {L : Nat}")
            self.emit()
        self.machine("o", old)
        self.machine("n", new)
        self.inputs()
        self.readers()
        self.relations()
        arcs = self.arc_list()
        self.emit("def arcs : List Arc :=")
        self.emit("  [" + ", ".join(f"⟨{s}, {d}, {str(om).lower()}, {str(nm).lower()}⟩"
                                    for s, d, om, nm in arcs) + "]")
        self.emit()
        ro, rn = self.ranks(arcs)
        self.rank_fn("rankOld", ro)
        self.rank_fn("rankNew", rn)
        self.emit("theorem progress : progressOK arcs rankOld rankNew = true := by decide")
        self.emit()
        self.cover()
        e = self.case.cid[self.case.entry]
        if self.lanes:
            rel = f"fun l => (rel{e}_iff _ _ l).mpr (by simp_all)"
        else:
            rel = self.rel_proof(e, "")
        frames = "".join("rfl, " for _ in self.frames(self.case.entry))
        self.emit(f"theorem refines{' {L : Nat}' if self.lanes else ''} : "
                  f"FunctionRefines ({self.M('o')}) ({self.M('n')}) entryO entryN (fun _ => True) Eq :=")
        self.emit(f"  functionRefines_of_cuts (fun z _ => ⟨{e}, rfl, rfl, {frames}{rel}⟩)")
        self.emit("    (cutObligation_of_arcs progress cover)")
        self.emit()
        theorems = [f"{self.ns}.refines"]
        if self.sol.get("total"):
            self.total_proof()
            self.emit("theorem total : FunctionTotal oldM newM entryO entryN (fun _ => True) Eq :=")
            self.emit("  ⟨oldTotal, refines⟩")
            self.emit()
            theorems.append(f"{self.ns}.total")
        self.emit(f"end {self.ns}")
        self.emit()
        return "\n".join(self.out), theorems

    def inputs(self):
        old, new = self.case.old, self.case.new
        fields = []
        for i, p in enumerate(old.params):
            fields.append((f"i{i}", self.ty(old, p)))
        for side, prog in (("o", old), ("n", new)):
            for r in prog.frees:
                fields.append((f"f{side}_{r}", self.ty(prog, r)))
        if old.mem or new.mem:
            fields.append(("mem", self.ty(old if old.mem else new, "mem")))
        self.emit(f"structure Inp{' (L : Nat)' if self.lanes else ''} where")
        for n, t in fields:
            self.emit(f"  {n} : {t}")
        self.emit("  deriving Inhabited" if not self.lanes and all("→" not in t for _, t in fields) else "")
        if not (not self.lanes and all("→" not in t for _, t in fields)):
            self.out.pop()
            self.emit(f"instance : Inhabited (Inp{self.L}) := ⟨⟨{', '.join('default' for _ in fields)}⟩⟩")
        self.emit()
        for side, prog, name, S in (("o", old, "entryO", self.S("o")), ("n", new, "entryN", self.S("n"))):
            vals = ["0"]
            for r in prog.regs:
                if r in prog.inputs:
                    vals.append(f"z.i{prog.inputs[r]}")
                elif r in prog.frees:
                    vals.append(f"z.f{side}_{r}")
                elif r == "mem" and prog.mem:
                    vals.append("z.mem")
                else:
                    zero = "false" if prog.kind(r) == "b" else "0#32"
                    vals.append(f"fun _ => {zero}" if self.lanes else zero)
            self.emit(f"abbrev {name} (z : Inp{self.L}) : {S} := ⟨{', '.join(vals)}⟩")
        self.emit()


def check_difference(sol, witness, timeout=300, root=None):
    """Check both returns and their unequal projection using the original Lean machines."""
    renderer = Render(sol, "Difference")
    emit = renderer.emit
    case = renderer.case
    emit(IMPORTS + PRELUDE)
    emit("namespace Difference")
    if renderer.lanes:
        emit("variable {L : Nat}")
    renderer.machine("o", case.old)
    renderer.machine("n", case.new)
    renderer.inputs()
    inp = witness["input"]
    fields = [renderer.lit(v, case.old.kind(r)) for r, v in zip(case.old.params, inp["params"], strict=True)]
    for prog, vals in ((case.old, inp["oldFree"]), (case.new, inp["newFree"])):
        fields.extend(renderer.lit(vals[r], prog.kind(r)) for r in prog.frees)
    if case.old.mem or case.new.mem:
        m = "(fun _ => 0#32)"
        for a, v in inp["memory"]:
            m = f"(wr {m} {int(a)}#32 {int(v)}#32)"
        fields.append(m)
    if renderer.lanes:
        fields = [f"fun _ => {x}" for x in fields]
    count = len(next(term[1] for _, term in case.old.summary.values() if term[0] == "ret"))
    index = int(witness["index"])
    projection = "v" + ".2" * index + (".1" if index < count - 1 else "")
    if renderer.lanes:
        projection += " 0"
    if witness["address"] is not None:
        projection += f" {int(witness['address'])}#32"
    size = " 1" if renderer.lanes else ""
    emit(f"def z : Inp{size} := ⟨{', '.join(fields)}⟩")
    emit(f"def read (v : (oldM{size}).Obs) : W := {projection}")
    for side, step in zip(("O", "N"), witness["steps"], strict=True):
        machine = ("oldM" if side == "O" else "newM") + size
        emit(f"def obs{side} : ({machine}).Obs :=")
        emit(f"  match ({machine}).run {int(step)} (entry{side} z) with")
        emit("  | .done v => v")
        emit("  | _ => default")
        emit(f"theorem ret{side} : ({machine}).Returns (entry{side} z) obs{side} := ⟨{int(step)}, rfl⟩")
    claim = "FunctionTotal" if sol["total"] else "FunctionRefines"
    emit(f"theorem difference : ¬ {claim} (oldM{size}) (newM{size}) entryO entryN (fun _ => True) Eq := by")
    emit("  intro h")
    emit(f"  obtain ⟨v, ret, eq⟩ := {'h.2' if sol['total'] else 'h'} z trivial obsO retO")
    emit("  have same := congrArg read (eq.trans (Returns.unique ret retN))")
    emit(f"  have left : read obsO = {int(witness['old'])}#32 := by decide")
    emit(f"  have right : read obsN = {int(witness['new'])}#32 := by decide")
    emit("  rw [left, right] at same")
    emit("  exact (by decide : ¬ _ = _) same")
    emit("#print axioms RegionDiscovery.Difference.difference")
    emit("end Difference\nend RegionDiscovery\n")
    return run_lean("\n".join(renderer.out), root or Path(__file__).resolve().parents[4], timeout)


def lean_case(sol, ns):
    """Render one solution. Returns (text, theorem names, obligation count)."""
    r = Render(sol, ns)
    r.cur_src = None
    text, thms = r.render()
    return text, thms, r.obligations


def lean_file(sols, header=""):
    """A complete Lean file for a list of (namespace, solution)."""
    parts = [IMPORTS + header + PRELUDE]
    names = []
    total = 0
    for ns, sol in sols:
        text, thms, n = lean_case(sol, ns)
        parts.append(text)
        names += thms
        total += n
    parts.append("end RegionDiscovery\n")
    parts.append("\n".join(f"#print axioms RegionDiscovery.{n}" for n in names) + "\n")
    return "\n".join(parts), total


def run_lean(text, root, timeout=300, path=None):
    """Check a Lean text with `lake env lean`. Returns (ok, seconds, output)."""
    with TemporaryDirectory(dir=path) as directory:
        source = Path(directory).resolve() / "RelFind.lean"
        source.write_text(text)
        t0 = time.monotonic()
        try:
            p = subprocess.run(["lake", "env", "lean", str(source)], cwd=root, capture_output=True, text=True,
                               timeout=timeout)
        except subprocess.TimeoutExpired:
            return False, time.monotonic() - t0, "timeout"
    dt = time.monotonic() - t0
    out = p.stdout + p.stderr
    expected = re.findall(r"^#print axioms (\S+)", text, re.M)
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.M)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    ok = (p.returncode == 0 and "error" not in out and "sorry" not in out and bool(expected)
          and [name for name, _ in reports] == expected
          and all(set(axioms.split(", ")) <= allowed for _, axioms in reports))
    return ok, dt, out


def lean_check(sol, root, ns="Case", log=None):
    """Lean judges one solution. A rejected proof is a failed candidate."""
    try:
        problems = bind(sol)
        if problems:
            return False, 0, "binding error: " + "; ".join(problems), 0
        text, n = lean_file([(ns, sol)])
    except (ValueError, KeyError, IndexError) as exc:
        return False, 0, f"render error: {exc}", 0
    ok, dt, out = run_lean(text, root)
    if log is not None:
        log.append(dict(schema="RelfindAttempt/v0", kind="lean", failure=None if ok else "need-stronger-fact",
                        seconds=round(dt, 2), detail=first_error(out)))
    return ok, dt, out, n


def first_error(out):
    for line in out.splitlines():
        if "error" in line:
            return line.strip()[:300]
    return None


def bind(sol):
    """Python binding check of a solution against its programs. Returns the
    mismatches; an empty list does not mean the solution is right."""
    case = Case(sol["old"], sol["new"], sol["alignment"], sol["name"])
    out = []

    def reg(t, want):
        prog = case.old if t[0] == "o" else case.new
        r = t[1][1] if isinstance(t[1], tuple) else t[1]
        if r not in prog.regs:
            out.append(f"{show(t)}: no register {r} on the {t[0]} side")
        elif isinstance(t[1], tuple) and not prog.mem:
            out.append(f"{show(t)}: no memory on the {t[0]} side")
        elif prog.kind(r) != ("b" if want == 1 else "w") and not isinstance(t[1], tuple):
            out.append(f"{show(t)}: width {want} does not match the register type")

    def term(t, w):
        if t[0] in ("o", "n"):
            reg(t, w)
            return True
        if t[0] == "c":
            return False
        a, b = term(t[1], w), term(t[2], w)
        return a or b

    def atom(a):
        if a[0] in ("eq", "ne", "natle"):
            if a[1] not in (1, W):
                out.append(f"{show(a)}: width {a[1]} is not a register width")
            if not (term(a[2], a[1]) | term(a[3], a[1])):
                out.append(f"{show(a)}: the atom reads no state")
        elif a[0] == "guarded":
            atom(a[1])
            atom(a[2])
        elif a[0] == "frame":
            for side, prog, r in (("old", case.old, a[1]), ("new", case.new, a[2])):
                if r not in prog.regs or prog.kind(r) != "m":
                    out.append(f"frame {a[1]}/{a[2]}: no memory {r} on the {side} side")
    for c, atoms in sol["relations"].items():
        if c not in case.cid:
            out.append(f"relation for unknown cut {c}")
        for a in atoms:
            atom(dec(a))
    for a in sol["arcs"]:
        if not any(a["src"] == b["src"] and a["dst"] == b["dst"] and a["oldMoves"] == b["oldMoves"]
                   and a["newMoves"] == b["newMoves"] for b in case.arcs):
            out.append(f"arc {a['src']}->{a['dst']} is not in the alignment")
        for k in a["combos"]:
            for side, prog in (("old", case.old), ("new", case.new)):
                seq = k[side]
                if any(y not in succs(prog, x) for x, y in zip(seq, seq[1:])):
                    out.append(f"arc {a['src']}->{a['dst']}: {side} route {seq} is not a program path")
    rk = sol.get("rank")
    if sol.get("total") and rk:
        if rk["reg"] not in case.old.regs or case.old.kind(rk["reg"]) != "w":
            out.append(f"rank register {rk['reg']} is not an old 32-bit register")
    return out


def verify(sol, root, ns="Case"):
    """Python binding check, then Lean. A rejected proof is a failed candidate."""
    sol = json.loads(json.dumps(sol))
    if sol["status"] != "DISCOVERED":
        return sol, None
    problems = bind(sol)
    if problems:
        sol["status"] = "UNRESOLVED"
        sol["attempts"].append(dict(schema="RelfindAttempt/v0", kind="binding", failure="need-stronger-fact",
                                    detail=problems))
        return sol, None
    try:
        text, n = lean_file([(ns, sol)])
    except (ValueError, KeyError, IndexError) as e:
        sol["status"] = "UNRESOLVED"
        sol["attempts"].append(dict(schema="RelfindAttempt/v0", kind="render", failure="need-stronger-fact",
                                    detail=str(e)))
        return sol, None
    ok, dt, out = run_lean(text, root)
    sol["attempts"].append(dict(schema="RelfindAttempt/v0", kind="lean", failure=None if ok else "need-stronger-fact",
                                detail=dict(seconds=round(dt, 2), error=first_error(out), obligations=n)))
    sol["lean"] = dict(ok=ok, seconds=round(dt, 2), obligations=n)
    if not ok:
        sol["status"] = "UNRESOLVED"
    return sol, out


def replay(text, root, ns="Replay"):
    """Check a saved solution without the discoverer: binding, render, Lean."""
    sol = json.loads(text)
    if sol["status"] == "REFUTED":
        ok, _, out = check_difference(sol, sol["counterexample"], root=root)
        return ok, out
    problems = bind(sol)
    if problems:
        return False, "binding: " + "; ".join(problems)
    try:
        lean, _ = lean_file([(ns, sol)])
    except (ValueError, KeyError, IndexError) as e:
        return False, f"render: {e}"
    ok, _, out = run_lean(lean, root)
    return ok, out


def save(sol):
    return json.dumps(sol, sort_keys=True, indent=1)
