"""Relation discovery for small abstract transition systems. Untrusted search.

Input: two programs in a tiny explicit IR, a fixed alignment (cut pairs with a
phase name, and arcs that say which side moves and at which hit of the target
block the moving side stops), and no hint about relations. Output: for every
cut pair a relation in the closed typed syntax of `RegionCore.Relation`, the
enabling condition of every arc combination that leaves a cut, an optional
old-side rank, and an attempt log. `lean_file` renders a solution as a Lean
file that proves `FunctionRefines` (and `FunctionTotal` when the rank is
requested) for all inputs. Lean decides; nothing here is trusted.

Method:
* needs: backward liveness from the observations and the branch conditions,
  with the bit view (`r & C`) that each consumer reads;
* candidates: the null space of the sampled states at each cut (old features
  first, so that each row solves one old value), split by the valuation of the
  live Boolean registers, which gives guarded atoms;
* samples only propose and refute (`need-weaker-interface` with a witness);
* a bounded pre-filter runs every arc from every state of a small boundary
  domain that satisfies the relation. A state from which no valid arc leaves is
  a coverage hole (`need-stronger-fact`); the facts of the unique valid arc
  combination close it. No combination: unresolved.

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
import hashlib
import itertools
import json
import os
from fractions import Fraction
from pathlib import Path
import random
import subprocess
import time

W = 32
M32 = (1 << W) - 1
FAILURES = ("need-stronger-fact", "need-weaker-interface", "missing-source", "try-other-cut",
            "needs-expansion", "verifier-limit")
BUDGET = dict(iterations=12, pathSteps=64, runSteps=4000, states=3000, leanSeconds=300, candidates=400)


class Limit(Exception):
    """The budget ran out."""


# ---------------------------------------------------------------------------
# Programs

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
        regs = list(self.params) + list(self.frees)
        for b in self.order:
            for ins in self.blocks[b]["instrs"]:
                if ins.split()[0] != "store":
                    d = ins.split("=")[0].strip()
                    if d not in regs:
                        regs.append(d)
        self.regs = regs + (["mem"] if self.mem else [])
        self.summary = {b: self._summarize(b) for b in self.order}

    def kind(self, r):
        return "m" if r == "mem" and self.mem else "b" if r in self.bools else "w"

    def pc(self, b):
        return self.order.index(b)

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
        env = {r: ("v", r) for r in self.regs}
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
        return env.get(e[1] if e[0] == "v" else e, e) if e[0] == "v" else env.get(e, e)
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
# Concrete semantics. Memory is a pair (base, writes) with base an int seed.

def mem_read(m, a):
    base, writes = m
    for x, v in reversed(writes):
        if x == a:
            return v
    x = ((base * 0x9E3779B1) ^ (a * 0x85EBCA6B) ^ 0x5bd1e995) & M32
    x ^= x >> 13
    x = (x * 0xC2B2AE35) & M32
    return x ^ (x >> 16)


def ev(e, env):
    k = e[0]
    if k in ("v", "o", "n"):
        return env[e[1] if k == "v" else e]
    if k == "c":
        return e[1]
    if k == "add":
        return (ev(e[1], env) + ev(e[2], env)) & M32
    if k == "sub":
        return (ev(e[1], env) - ev(e[2], env)) & M32
    if k == "and":
        return ev(e[1], env) & ev(e[2], env)
    if k == "xor":
        return ev(e[1], env) ^ ev(e[2], env)
    if k == "sel":
        return ev(e[2], env) if ev(e[1], env) else ev(e[3], env)
    if k == "eq":
        return ev(e[1], env) == ev(e[2], env)
    if k == "band":
        return ev(e[1], env) and ev(e[2], env)
    if k == "bnot":
        return not ev(e[1], env)
    if k == "load":
        return mem_read(ev(e[1], env), ev(e[2], env))
    if k == "store":
        base, writes = ev(e[1], env)
        return (base, writes + ((ev(e[2], env), ev(e[3], env)),))
    raise ValueError(k)


def mem_norm(m):
    base, writes = m
    last = {}
    for a, v in writes:
        last[a] = v
    return (base, tuple(sorted((a, v) for a, v in last.items() if v != mem_read((base, ()), a))))


def same(x, y):
    if isinstance(x, tuple) and isinstance(y, tuple) and len(x) == 2 and isinstance(x[1], tuple):
        return mem_norm(x) == mem_norm(y)
    return x == y


def step(prog, b, env):
    """One block. Returns ('next', block, env) or ('done', obs)."""
    benv, term = prog.summary[b]
    if term[0] == "ret":
        return ("done", tuple(ev(e, env) for e in term[1]))
    new = {r: ev(benv[r], env) for r in prog.regs}
    if term[0] == "jmp":
        return ("next", term[1], new)
    return ("next", term[2] if ev(term[1], env) else term[3], new)


def run_to(prog, b, env, target, hit, limit):
    """Move at least one step and stop at the `hit`-th arrival at `target`.
    Returns (block sequence, env) or None if the run returns, runs out, or
    passes its own start block again (a leg ends at the first cut it meets)."""
    seq, hits, start = [b], 0, b
    for _ in range(limit):
        r = step(prog, b, env)
        if r[0] == "done":
            return None
        _, b, env = r
        seq.append(b)
        if b == start and b != target:
            return None
        if b == target:
            hits += 1
            if hits == hit:
                return seq, env
    return None


def run_all(prog, b, env, limit):
    for _ in range(limit):
        r = step(prog, b, env)
        if r[0] == "done":
            return r[1]
        _, b, env = r
    return None


def follow(prog, seq, side, env0=None):
    """Symbolic execution along a block sequence from tagged cut variables.
    Returns (conditions [(expr, bool)], env)."""
    env = env0 or {r: (side, r) for r in prog.regs}
    conds = []
    for b, nxt in zip(seq, seq[1:]):
        benv, term = prog.summary[b]
        sub = {r: env[r] for r in prog.regs}
        if term[0] == "br":
            conds.append((subst_v(term[1], sub), nxt == term[2]))
        env = {r: subst_v(benv[r], sub) for r in prog.regs}
    return conds, env


def subst_v(e, sub):
    if e[0] == "v":
        return sub[e[1]]
    if e[0] in ("c", "o", "n"):
        return e
    return (e[0],) + tuple(subst_v(x, sub) if isinstance(x, tuple) else x for x in e[1:])


# ---------------------------------------------------------------------------
# Needs: liveness with bit views, specialised to a valuation of Boolean inputs

def specialise(e, cls):
    if e[0] == "v":
        return ("c", cls[e[1]]) if e[1] in cls else e
    if e[0] == "c":
        return e
    args = tuple(specialise(x, cls) if isinstance(x, tuple) else x for x in e[1:])
    if e[0] == "band" and args[0][0] == "c" and args[1][0] == "c":
        return ("c", args[0][1] and args[1][1])
    if e[0] == "band" and ("c", False) in args:
        return ("c", False)
    if e[0] == "bnot" and args[0][0] == "c":
        return ("c", not args[0][1])
    if e[0] == "sel" and args[0][0] == "c":
        return args[1] if args[0][1] else args[2]
    return (e[0],) + args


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


def live(prog, cls=None):
    """Live-in views of every block: register -> mask of read bits."""
    cls = cls or {}
    summ = {}
    for b in prog.order:
        benv, term = prog.summary[b]
        benv = {r: specialise(e, cls) for r, e in benv.items()}
        if term[0] == "br":
            term = ("br", specialise(term[1], cls)) + term[2:]
        elif term[0] == "ret":
            term = ("ret", [specialise(e, cls) for e in term[1]])
        summ[b] = (benv, term)
    lin = {b: {} for b in prog.order}
    changed = True
    while changed:
        changed = False
        for b in reversed(prog.order):
            benv, term = summ[b]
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
            for r in list(acc):
                if r in cls:
                    del acc[r]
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


def atom_holds(a, env):
    k = a[0]
    if k == "eq":
        return same(ev(a[2], env), ev(a[3], env))
    if k == "ne":
        return not same(ev(a[2], env), ev(a[3], env))
    if k == "guarded":
        return (not atom_holds(a[1], env)) or atom_holds(a[2], env)
    if k == "frame":
        return same(env[("o", a[1])], env[("n", a[2])])
    raise ValueError(k)


def one_sided(a):
    if atom_lit(a) is None:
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
# Inputs and the concrete pairing of runs along the alignment

class Case:
    """Two programs, an alignment, and the derived lookup tables."""

    def __init__(self, old, new, alignment, name="case"):
        self.name = name
        self.old = old if isinstance(old, Prog) else Prog(old, "old")
        self.new = new if isinstance(new, Prog) else Prog(new, "new")
        if len(self.old.params) != len(self.new.params):
            raise ValueError("the two programs take different numbers of inputs")
        self.cuts = [dict(id=c[0], old=c[1], new=c[2]) for c in alignment["cuts"]]
        self.cid = {c["id"]: i for i, c in enumerate(self.cuts)}
        self.arcs = []
        for a in alignment["arcs"]:
            opt = a[4] if len(a) > 4 else {}
            self.arcs.append(dict(src=a[0], dst=a[1], oldMoves=a[2], newMoves=a[3],
                                  oldHit=opt.get("oldHit", 1), newHit=opt.get("newHit", 1)))
        self.entry = alignment.get("entry", self.cuts[0]["id"])
        for c in self.cuts:
            for side, p in (("old", self.old), ("new", self.new)):
                if c[side] not in p.blocks:
                    raise ValueError(f"cut {c['id']}: no block {c[side]} on the {side} side")

    def exit(self, c):
        cut = self.cuts[self.cid[c]]
        return self.old.is_ret(cut["old"]) and self.new.is_ret(cut["new"])

    def entry_envs(self, inp):
        params, frees_o, frees_n, mem = inp
        envs = []
        for p, fr in ((self.old, frees_o), (self.new, frees_n)):
            env = {r: (False if p.kind(r) == "b" else 0) for r in p.regs}
            env.update(zip(p.params, params))
            env.update(fr)
            if p.mem:
                env["mem"] = (mem, ())
            envs.append(env)
        return envs

    def fingerprint(self):
        """Digest of what a retry must not change: programs, input domain,
        observation, direction and alignment."""
        doc = dict(old=self.old.text, new=self.new.text, direction="old->new", observation="ret",
                    cuts=[(c["id"], c["old"], c["new"]) for c in self.cuts],
                    arcs=[sorted(a.items()) for a in self.arcs],
                    inputs=dict(params=self.old.params, oldFree=self.old.frees, newFree=self.new.frees))
        return hashlib.sha256(json.dumps(doc, sort_keys=True).encode()).hexdigest()[:16]


def inputs(case, rng, small, count):
    """Input vectors. `small` draws loop-friendly values, else boundary and random ones."""
    out = []
    boundary = [16, 17, 255, 256, 1 << 31, M32, M32 - 15, 0x00ff00ff]
    for i in range(count):
        params = []
        for p in case.old.params:
            if case.old.kind(p) == "b":
                params.append(bool(rng.getrandbits(1)))
            elif small:
                params.append(rng.randrange(0, 13) if i else 0)
            else:
                params.append(boundary[i] if i < len(boundary) else rng.getrandbits(W))
        frees = []
        for prog in (case.old, case.new):
            frees.append({r: (bool(rng.getrandbits(1)) if prog.kind(r) == "b" else rng.getrandbits(W))
                          for r in prog.frees})
        out.append((tuple(params), frees[0], frees[1], rng.getrandbits(16)))
    return out


def pair_trace(case, inp, budget):
    """Pair one concrete run of both programs along the alignment (DFS over
    arc choices). Returns the visits [(cut, old env, new env)] or None."""
    so, sn = case.entry_envs(inp)
    visits, work = [], [0]
    arcs_from = {}
    for a in case.arcs:
        arcs_from.setdefault(a["src"], []).append(a)

    def dfs(c, ob, oe, nb, ne):
        work[0] += 1
        if work[0] > budget["runSteps"] or len(visits) > 300:
            return False
        visits.append((c, oe, ne))
        if case.exit(c):
            return True
        for a in arcs_from.get(c, []):
            d = case.cuts[case.cid[a["dst"]]]
            to = run_to(case.old, ob, oe, d["old"], a["oldHit"], budget["pathSteps"]) if a["oldMoves"] else ([ob], oe)
            if to is None or to[0][-1] != d["old"]:
                continue
            tn = run_to(case.new, nb, ne, d["new"], a["newHit"], budget["pathSteps"]) if a["newMoves"] else ([nb], ne)
            if tn is None or tn[0][-1] != d["new"]:
                continue
            if dfs(a["dst"], d["old"], to[1], d["new"], tn[1]):
                return True
        visits.pop()
        return False

    c0 = case.cuts[case.cid[case.entry]]
    return visits if dfs(case.entry, c0["old"], so, c0["new"], sn) else None


def tagged(oe, ne):
    env = {("o", r): v for r, v in oe.items()}
    env.update({("n", r): v for r, v in ne.items()})
    return env


# ---------------------------------------------------------------------------
# Candidates: null space of sampled cut states

def rref(rows, ncols):
    rows = [list(r) for r in rows]
    piv, r = [], 0
    for c in range(ncols):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        f = rows[r][c]
        rows[r] = [x / f for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                g = rows[i][c]
                rows[i] = [x - g * y for x, y in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    return rows[:r], piv


def nullspace(matrix, ncols):
    """Basis of {x : A x = 0} over the rationals, then in reduced row form."""
    red, piv = rref([[Fraction(v) for v in row] for row in matrix], ncols)
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        v = [Fraction(0)] * ncols
        v[f] = Fraction(1)
        for row, p in zip(red, piv):
            v[p] = -row[f]
        basis.append(v)
    if not basis:
        return []
    out, _ = rref(basis, ncols)
    return out


def feature_term(f):
    side, r, mask = f
    t = (side, r)
    return t if mask == M32 else ("and", t, ("c", mask))


def row_atom(row, feats):
    """`feats[p] = -(sum of the others)` as an atom, if all coefficients are ±1."""
    p = next(i for i, x in enumerate(row) if x != 0)
    if p == len(feats):
        return None
    pos, neg = [], []
    for i, x in enumerate(row[:-1]):
        if i == p or x == 0:
            continue
        if x == -1:
            pos.append(feature_term(feats[i]))
        elif x == 1:
            neg.append(feature_term(feats[i]))
        else:
            return None
    const = row[-1]
    if const.denominator != 1:
        return None
    k = int(-const) & M32
    rhs = None
    for t in pos:
        rhs = t if rhs is None else ("add", rhs, t)
    if rhs is None:
        rhs = ("c", k)
    elif k:
        rhs = ("add", rhs, ("c", k)) if k < (1 << 31) else ("sub", rhs, ("c", (-k) & M32))
    for t in neg:
        rhs = ("sub", rhs, t)
    if rhs is None:
        return None
    return ("eq", W, feature_term(feats[p]), rhs)


# ---------------------------------------------------------------------------
# Discovery

class Discovery:
    def __init__(self, case, budget=None, total=False, hints=None, seed=1):
        self.case = case
        self.budget = dict(BUDGET, **(budget or {}))
        self.total, self.hints = total, hints or {}
        self.rng = random.Random(seed)
        self.attempts = []
        self.fp = case.fingerprint()
        self.atoms = {c["id"]: [] for c in case.cuts}
        self.facts = {c["id"]: [] for c in case.cuts}
        self.samples = {c["id"]: [] for c in case.cuts}
        self.refute = {c["id"]: [] for c in case.cuts}
        self.combos = {}
        self.status, self.unresolved, self.counterexample = None, [], None
        self.unpaired = []
        self.started = time.monotonic()

    def log(self, kind, failure=None, **detail):
        if failure is not None:
            assert failure in FAILURES
        self.attempts.append(dict(schema="RelfindAttempt/v0", seq=len(self.attempts), kind=kind, failure=failure,
                                  fingerprint=self.fp, detail=detail))

    # -- sampling
    def collect(self):
        case = self.case
        for store, small, count in ((self.samples, True, 40), (self.refute, False, 40)):
            for inp in inputs(case, self.rng, small, count):
                vis = pair_trace(case, inp, self.budget)
                if vis is None:
                    # The old run returns, but the alignment pairs no run of the new side with it.
                    so, _ = case.entry_envs(inp)
                    if len(self.unpaired) < 4 and run_all(case.old, case.old.order[0], so,
                                                          self.budget["runSteps"]) is not None:
                        self.unpaired.append(dict(params=list(inp[0]), oldFree=inp[1], newFree=inp[2]))
                    continue
                for c, oe, ne in vis:
                    store[c].append((inp, tagged(oe, ne)))
        for c in case.cuts:
            self.log("sample", cut=c["id"], proposal=len(self.samples[c["id"]]), refutation=len(self.refute[c["id"]]))

    # -- candidate atoms at one cut
    def cut_bools(self, c):
        cut = self.case.cuts[self.case.cid[c]]
        out = []
        for side, prog, b in (("o", self.case.old, cut["old"]), ("n", self.case.new, cut["new"])):
            lv = live(prog)[b]
            out += [(side, r) for r in sorted(lv) if prog.kind(r) == "b"]
        return out

    def features(self, c, cls, views):
        cut = self.case.cuts[self.case.cid[c]]
        feats = []
        for side, prog, b in (("o", self.case.old, cut["old"]), ("n", self.case.new, cut["new"])):
            ccls = {r: v for (s, r), v in cls.items() if s == side}
            lv = live(prog, ccls)[b]
            for r in prog.regs:
                if r in lv and prog.kind(r) == "w":
                    feats.append((side, r, lv[r] if views else M32))
            if self.hints.get("slot-read") and prog.mem:
                for r in addresses(prog):
                    if r in lv:
                        feats.append((side, ("load", r), M32))
        return feats

    def fval(self, f, env):
        side, r, mask = f
        if isinstance(r, tuple):
            return mem_read(env[(side, "mem")], env[(side, r[1])])
        return env[(side, r)] & mask

    def propose(self, c, views):
        bools = self.cut_bools(c)
        groups = {}
        for inp, env in self.samples[c]:
            key = tuple((b, env[b]) for b in bools)
            groups.setdefault(key, []).append(env)
        cands = []
        for key, envs in sorted(groups.items()):
            feats = self.features(c, dict(key), views)
            if not feats:
                continue
            mat = [[self.fval(f, e) for f in feats] + [1] for e in envs]
            for row in nullspace(mat, len(feats) + 1):
                a = row_atom(row, [(s, (r if not isinstance(r, tuple) else r), m) for s, r, m in feats])
                if a is not None and a not in cands:
                    cands.append(a)
        # Equal Boolean registers on both sides.
        allenv = [e for _, e in self.samples[c]]
        for b1 in bools:
            for b2 in bools:
                if b1[0] == "o" and b2[0] == "n" and b1[1] == b2[1] and all(e[b1] == e[b2] for e in allenv):
                    cands.append(("eq", 1, b1, b2))
        return cands, bools

    def guard(self, atom, c, bools):
        """Unguarded if the atom holds on every sampled class, else guarded by
        the minimal cubes of the classes where it holds (absent classes are free)."""
        envs = self.samples[c] + self.refute[c]
        holds, fails = set(), set()
        regs = {x for x in leaves(atom[2]) | leaves(atom[3])} if atom[0] == "eq" else set()
        need = {}
        for _, env in envs:
            key = tuple(env[b] for b in bools)
            if key not in need:
                live_ = {(s, r) for s, r, _ in self.features(c, dict(zip(bools, key)), True)}
                live_ |= set(bools)
                need[key] = regs <= live_
            (holds if self._holds(atom, env) and need[key] else fails).add(key)
        if not fails:
            return [atom]
        if not holds:
            return []
        good = holds - fails
        if not good:
            return []
        # Cubes: drop variables (old side first) while no failing class enters.
        order = sorted(range(len(bools)), key=lambda i: (bools[i][0] != "o", i))
        cubes = []
        for k in sorted(good):
            cube = dict(enumerate(k))
            for i in order:
                trial = {j: v for j, v in cube.items() if j != i}
                if not any(all(f[j] == v for j, v in trial.items()) for f in fails):
                    cube = trial
            if cube not in cubes:
                cubes.append(cube)
        out = []
        for cube in cubes:
            g = atom
            for i in sorted(cube, reverse=True):
                g = ("guarded", ("eq", 1, bools[i], ("c", 1 if cube[i] else 0)), g)
            if g not in out:
                out.append(g)
        return out

    def _holds(self, a, env):
        def val(t):
            if t[0] in ("o", "n") and isinstance(t[1], tuple):
                return mem_read(env[(t[0], "mem")], env[(t[0], t[1][1])])
            if t[0] in ("o", "n"):
                v = env[t]
                return int(v) if isinstance(v, bool) else v
            if t[0] == "c":
                return int(t[1])
            x, y = val(t[1]), val(t[2])
            return dict(add=(x + y) & M32, sub=(x - y) & M32, **{"and": x & y})[t[0]]
        if a[0] == "eq":
            return val(a[2]) == val(a[3])
        if a[0] == "ne":
            return val(a[2]) != val(a[3])
        if a[0] == "natle":
            return val(a[2]) <= val(a[3])
        if a[0] == "guarded":
            return (not self._holds(a[1], env)) or self._holds(a[2], env)
        if a[0] == "frame":
            return same(env[("o", a[1])], env[("n", a[2])])
        raise ValueError(a)

    def relations(self):
        """Propose on the small samples, refute on the others; on a refutation
        weaken the features to the bits that the consumers read."""
        for c in self.case.cuts:
            cid = c["id"]
            cands, bools = self.propose(cid, views=False)
            self.log("propose", cut=cid, source="data-nullspace", atoms=[show(a) for a in cands])
            bad = [(a, w) for a in cands for w in [self.witness(a, cid, bools)] if w is not None]
            for a, w in bad:
                self.log("refute", failure="need-weaker-interface", cut=cid, atom=show(a), witness=w)
            if bad:
                self.samples[cid] = self.samples[cid] + self.refute[cid]
                cands, bools = self.propose(cid, views=True)
                self.log("weaken", cut=cid, source="data-nullspace+needs", atoms=[show(a) for a in cands])
            atoms = []
            for a in cands:
                for g in self.guard(a, cid, bools):
                    if g not in atoms:
                        atoms.append(g)
            # Memory: the frame atom `o.mem == n.mem`.
            if self.case.old.mem and self.case.new.mem:
                envs = [e for _, e in self.samples[cid] + self.refute[cid]]
                if envs and all(same(e[("o", "mem")], e[("n", "mem")]) for e in envs):
                    atoms.append(("frame", "mem", "mem"))
            self.atoms[cid] = atoms
            self.log("accept-candidates", cut=cid, atoms=[show(a) for a in atoms])
            if len(self.attempts) > self.budget["candidates"]:
                raise Limit("candidates")

    def witness(self, atom, c, bools):
        for inp, env in self.refute[c]:
            if not self._holds(atom, env):
                return dict(input=list(inp[0]), cut=c,
                            values={show(k): v for k, v in env.items() if not isinstance(v, tuple)})
        return None

    # -- bounded pre-filter over the cut relations
    def rel(self, c):
        return self.atoms[c] + self.facts[c]

    def guards(self, c):
        """The one-sided atoms of a cut: they restrict when an arc may enter it."""
        return [a for a in self.rel(c) if one_sided(a)]

    def states(self, c):
        """Reached states plus a bounded boundary domain filtered by the relation."""
        case = self.case
        cut = case.cuts[case.cid[c]]
        out = [env for _, env in self.samples[c] + self.refute[c]]
        lv = {("o", r): m for r, m in live(case.old)[cut["old"]].items()}
        lv.update({("n", r): m for r, m in live(case.new)[cut["new"]].items()})
        rel = self.rel(c)
        solved = {}
        for a in rel:
            if a[0] == "frame" and ("n", a[2]) not in solved:
                solved[("n", a[2])] = ("o", a[1])
        for a in rel:
            if a[0] == "eq" and a[2][0] in ("o", "n") and not isinstance(a[2][1], tuple) and a[2] not in solved \
                    and a[2] not in leaves(a[3]) and not (leaves(a[3]) & set(solved)):
                solved[a[2]] = a[3]
        free = [v for v in sorted(lv, key=str) if v not in solved]
        dom_w = [0, 1, 2, 3, 15, 16, 255, M32 - 1, M32]
        kinds = {}
        for v in free:
            prog = case.old if v[0] == "o" else case.new
            kinds[v] = prog.kind(v[1])
        doms = [[False, True] if kinds[v] == "b" else [(self.rng.getrandbits(16), ())] if kinds[v] == "m" else dom_w
                for v in free]
        total = 1
        for d in doms:
            total *= len(d)
        if total <= self.budget["states"]:
            combos = itertools.product(*doms)
        else:
            combos = (tuple(self.rng.choice(d) for d in doms) for _ in range(self.budget["states"]))
        base = out[0] if out else None
        for vals in combos:
            env = dict(base) if base else {}
            for side, prog in (("o", case.old), ("n", case.new)):
                for r in prog.regs:
                    env.setdefault((side, r), (False if prog.kind(r) == "b" else (0, ()) if prog.kind(r) == "m" else 0))
            env.update(zip(free, vals))
            for v, t in solved.items():
                env[v] = ev(t, env)
            if all(self._holds(a, env) for a in rel):
                out.append(env)
        return out

    def split(self, env):
        o = {r: env[("o", r)] for r in self.case.old.regs}
        n = {r: env[("n", r)] for r in self.case.new.regs}
        return o, n

    def check(self):
        """One pass of the bounded check. Returns (issues, combos)."""
        case = self.case
        issues = []
        combos = {}
        for c in case.cuts:
            cid = c["id"]
            sts = self.states(cid)
            if case.exit(cid):
                for env in sts:
                    o, n = self.split(env)
                    a, b = step(case.old, c["old"], o), step(case.new, c["new"], n)
                    if not all(same(x, y) for x, y in zip(a[1], b[1])):
                        issues.append(("exit", cid, env))
                        break
                continue
            stats = {}
            per_state = []
            for env in sts:
                o, n = self.split(env)
                enabled = []
                for ai, a in enumerate(case.arcs):
                    if a["src"] != cid:
                        continue
                    d = case.cuts[case.cid[a["dst"]]]
                    to = run_to(case.old, c["old"], o, d["old"], a["oldHit"], self.budget["pathSteps"]) \
                        if a["oldMoves"] else ([c["old"]], o)
                    tn = run_to(case.new, c["new"], n, d["new"], a["newHit"], self.budget["pathSteps"]) \
                        if a["newMoves"] else ([c["new"]], n)
                    if to is None or tn is None:
                        continue
                    key = (ai, tuple(to[0]), tuple(tn[0]))
                    denv = tagged(to[1], tn[1])
                    if not all(self._holds(f, denv) for f in self.guards(a["dst"])):
                        continue
                    ok = all(self._holds(x, denv) for x in self.atoms[a["dst"]])
                    s = stats.setdefault(key, [0, 0, None])
                    s[0] += 1
                    if not ok:
                        s[1] += 1
                        s[2] = s[2] or env
                    enabled.append(key)
                per_state.append((env, enabled))
            valid = [k for k, s in stats.items() if s[1] == 0]
            combos[cid] = valid
            for env, enabled in per_state:
                if not any(k in valid for k in enabled):
                    issues.append(("hole", cid, env))
                    break
        return issues, combos

    def lits(self, key):
        """Enabling literals of one arc combination, over the source cut variables."""
        case = self.case
        ai, so, sn = key
        a = case.arcs[ai]
        oc, oenv = follow(case.old, list(so), "o")
        nc, nenv = follow(case.new, list(sn), "n")
        out = [(e, p) for e, p in oc + nc]
        env = {("o", r): oenv[r] for r in case.old.regs}
        env.update({("n", r): nenv[r] for r in case.new.regs})
        for f in self.guards(a["dst"]):
            lit = atom_lit(f)
            if lit is not None:
                out.append((subst(lit[0], env), lit[1]))
        uniq = []
        for x in out:
            if x not in uniq:
                uniq.append(x)
        return uniq

    def strengthen(self):
        for it in range(self.budget["iterations"]):
            issues, combos = self.check()
            self.combos = combos
            if not issues:
                self.log("bounded-check", cuts=len(self.case.cuts), iteration=it)
                return True
            progress = False
            for kind, cid, env in issues:
                wit = {show(k): v for k, v in env.items() if not isinstance(v, tuple)}
                if kind == "exit":
                    self.log("exit-need", failure="need-stronger-fact", cut=cid, witness=wit)
                    self.unresolved.append(dict(cut=cid, failure="need-stronger-fact", need="observation"))
                    continue
                valid = combos.get(cid, [])
                if len(valid) != 1:
                    self.log("coverage", failure="need-stronger-fact", cut=cid, witness=wit,
                             valid=len(valid), detail="no unique valid arc combination")
                    self.unresolved.append(dict(cut=cid, failure="need-stronger-fact", need="coverage"))
                    continue
                facts = []
                for e, p in self.lits(valid[0]):
                    a = lit_atom(e, p)
                    if a is None:
                        facts = None
                        break
                    facts.append(a)
                if facts is None:
                    self.log("coverage", failure="need-stronger-fact", cut=cid, witness=wit,
                             detail="the enabling condition is outside the relation syntax")
                    self.unresolved.append(dict(cut=cid, failure="need-stronger-fact", need="syntax"))
                    continue
                new = [f for f in facts if f not in self.facts[cid] and f not in self.atoms[cid]]
                if not new:
                    self.unresolved.append(dict(cut=cid, failure="need-stronger-fact", need="coverage"))
                    continue
                self.facts[cid] += new
                progress = True
                self.log("strengthen", failure="need-stronger-fact", cut=cid, witness=wit,
                         facts=[show(f) for f in new])
            if self.unresolved or not progress:
                return False
        self.log("budget", failure="verifier-limit", limit="iterations", value=self.budget["iterations"])
        self.unresolved.append(dict(cut=None, failure="verifier-limit", need="iterations"))
        return False

    # -- the old-side rank for total_on_admissible_inputs
    def rank(self):
        old = self.case.old
        heads = [b for b in old.order if any(old.order.index(b) <= old.order.index(p) and
                                             b in succs(old, p) for p in old.order)]
        if not heads:
            return dict(header=None, reg=None)
        if len(heads) > 1:
            self.log("rank", failure="needs-expansion", detail="more than one loop header")
            return None
        h = heads[0]
        term = old.summary[h][1]
        if term[0] != "br" or term[1][0] != "eq" or term[1][2] != ("c", 0) or term[1][1][0] != "v":
            self.log("rank", failure="need-stronger-fact", detail="the exit test is not `r == 0`")
            return None
        reg = term[1][1][1]
        # Every sampled iteration lowers toNat(reg).
        for c in self.case.cuts:
            if c["old"] != h:
                continue
            for _, env in self.samples[c["id"]] + self.refute[c["id"]]:
                o, _ = self.split(env)
                if o[reg] == 0:
                    continue
                r = run_to(old, h, o, h, 1, self.budget["pathSteps"])
                if r is not None and not r[1][reg] < o[reg]:
                    self.log("rank", failure="need-stronger-fact", reg=reg, witness=o)
                    return None
        self.log("rank", reg=reg, header=h, source="exit-test+backedge")
        return dict(header=h, reg=reg)

    def counterexample_search(self):
        case = self.case
        for inp in inputs(case, random.Random(7), True, 60) + inputs(case, random.Random(8), False, 60):
            so, sn = case.entry_envs(inp)
            a = run_all(case.old, case.old.order[0], so, self.budget["runSteps"])
            b = run_all(case.new, case.new.order[0], sn, self.budget["runSteps"])
            if a is not None and b is not None and not all(same(x, y) for x, y in zip(a, b)):
                return dict(input=dict(params=list(inp[0]), oldFree=inp[1], newFree=inp[2]),
                            old=list(a), new=list(b))
        return None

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
            self.collect()
            if not self.samples[self.case.entry]:
                self.log("sample", failure="try-other-cut", detail="no input pairs a run along the alignment")
                self.status = "UNKNOWN"
                self.unresolved.append(dict(cut=None, failure="try-other-cut", need="alignment"))
                return self.result()
            self.relations()
            ok = self.strengthen()
            if self.unpaired:
                # A relation that holds only on the paired inputs does not hold at the entry.
                ok = False
                self.log("sample", failure="need-stronger-fact", detail=dict(unpaired=self.unpaired[0]))
                self.unresolved.append(dict(cut=self.case.entry, failure="need-stronger-fact", need="coverage"))
            r = self.rank() if self.total else None
            if self.total and r is None:
                ok = False
                self.unresolved.append(dict(cut=None, failure="need-stronger-fact", need="rank"))
            self.rank_ = r
            if not ok:
                cex = self.counterexample_search()
                if cex is not None:
                    self.counterexample = cex
                    self.status = "REFUTED"
                    self.log("counterexample", detail=cex)
                else:
                    self.status = "UNRESOLVED"
                    if any(u["need"] in ("observation", "coverage") for u in self.unresolved) and self.loopy():
                        self.log("realign", failure="try-other-cut",
                                 detail="no relation closes the loop cut and no input tells the programs apart; "
                                        "ask the aligner for other cuts (another phase or stop rule)")
                        self.unresolved.append(dict(cut=None, failure="try-other-cut", need="alignment"))
            else:
                self.status = "DISCOVERED"
        except Limit as e:
            self.log("budget", failure="verifier-limit", limit=str(e))
            self.unresolved.append(dict(cut=None, failure="verifier-limit", need=str(e)))
            self.status = "UNKNOWN"
        return self.result()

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
                    relations={c["id"]: [enc(x) for x in self.atoms[c["id"]] + self.facts[c["id"]]]
                               for c in case.cuts},
                    facts={c["id"]: [enc(x) for x in self.guards(c["id"])] for c in case.cuts},
                    arcs=arcs, rank=getattr(self, "rank_", None), total=self.total,
                    ranges=[], rangesNote="no ordered comparison in either program, so no Nat range is derived",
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


def discover(old, new, alignment, *, total=False, budget=None, hints=None, name="case", seed=1):
    """Run the discoverer. `hints` may enable the template `slot-read`."""
    return Discovery(Case(old, new, alignment, name), budget, total, hints, seed).run()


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
        prog = self.case.old if side == "o" else self.case.new
        return [s for s, _ in self.slots(prog)].index(r)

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
        if len(atoms) == 1:
            return f"(rel{j}_iff _ _).mpr (by gclose)"
        return f"(rel{j}_iff _ _).mpr ⟨" + ", ".join("by gclose" for _ in atoms) + "⟩"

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
                if r in prog.params:
                    vals.append(f"z.i{prog.params.index(r)}")
                elif r in prog.frees:
                    vals.append(f"z.f{side}_{r}")
                elif r == "mem" and prog.mem:
                    vals.append("z.mem")
                else:
                    zero = "false" if prog.kind(r) == "b" else "0#32"
                    vals.append(f"fun _ => {zero}" if self.lanes else zero)
            self.emit(f"abbrev {name} (z : Inp{self.L}) : {S} := ⟨{', '.join(vals)}⟩")
        self.emit()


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
    path = Path(path or os.environ.get("TMPDIR", "/tmp")) / f"relfind_{os.getpid()}_{abs(hash(text)) % 10**8}.lean"
    path.write_text(text)
    t0 = time.monotonic()
    try:
        p = subprocess.run(["lake", "env", "lean", str(path)], cwd=root, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return False, time.monotonic() - t0, "timeout"
    finally:
        # The file goes away after a time limit too.
        path.unlink(missing_ok=True)
    dt = time.monotonic() - t0
    out = p.stdout + p.stderr
    ok = p.returncode == 0 and "error" not in out and "sorry" not in out
    return ok, dt, out


def lean_check(sol, root, ns="Case", log=None):
    """Lean judges one solution. A rejected proof is a failed candidate."""
    text, n = lean_file([(ns, sol)])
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
