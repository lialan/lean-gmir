"""Random pairs in which BOTH sides have rewrite flags (Phase 2.9, 29C11 to 29C15). The product decides each pair, and an executor that has
no code of the product checks each PROVED and each REFUTED.

    python3 tests/fastmath_random.py [SEED [COUNT [JOBS]]]

A pair starts from one expression: one operation, two linked operations, a chain of four or five operands, or an expression behind twelve
divisions (more rewrites than `float_flags.ALTERNATIVES`). The new side changes a constant, an operand, the order of the operands, the
grouping, the flags, or replaces the expression by a constant. Most pairs have equal ordinary results: only the permissions differ. In
some pairs (`added`) the old side does not have the flags of some operations.

`Adversary` is one environment that the pin permits. It has the rewrites of fastmath_model.py, each grouping and order of a longer chain,
and for each other permission one more number, which depends on the complete expression and on the values of its operands. A claim is about
each environment, so a PROVED and a REFUTED must both be true in this one.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import functools
import hashlib
import itertools
import json
from pathlib import Path
import random
import sys
import tempfile

import region_fixtures  # noqa: F401  (It sets the path of the modules.)
import fastmath_cases as fm
import fastmath_model
import float_model as model
from fastmath_model import CHAINS, every
from float_cases import live
from float_verdicts import illegal, modules
from slots import each
from test_flags import environment, gmir

SNAN, LEAST, NORMAL = 0x7F800001, 1, 0x00800000      # A signaling NaN, the least subnormal and the least normal number.
NUMBERS = (0, fm.MZERO, 0, fm.MZERO, 0x3F800000, 0xBF800000, 0x40000000, 0x40400000, fm.B24, fm.MB24, fm.B24, fm.MB24, fm.HUGE, fm.HUGE | 1 << 31,
           fm.TINY, fm.TINY | 1 << 31, LEAST, NORMAL, fm.PINF, fm.MINF, fm.QNAN, SNAN, fm.WITNESS[0], fm.WITNESS[1])
SETS = (fm.R, fm.A, fm.C, fm.N, fm.R + fm.N, fm.A + fm.N, fm.C + fm.R, fm.A + fm.R, fm.C + fm.A, fm.A + fm.C + fm.N + fm.R, fm.FAST)
SUMS, BINARY = ("G_FADD", "G_FSUB"), ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV")


STATES = 12     # Entry states of a function with an argument.
LIMIT = 4000    # Register states of one execution step. The model has no answer for a pair with more of them.


class Large(Exception):
    """More than `LIMIT` states."""


@functools.cache
def groupings(op, ty, sides, target):
    """The results of each tree over the operands, in each order."""
    made = {1 << k: set(x) for k, x in enumerate(sides)}
    for mask in sorted(range(1, 1 << len(sides)), key=int.bit_count):
        if mask not in made:
            made[mask] = {z for a in range(1, mask) if a & mask == a for z in every(op, ty, [sorted(made[a]), sorted(made[mask ^ a])], target)}
    return sorted(made[(1 << len(sides)) - 1])


class Adversary(fastmath_model.Function):
    def __init__(self, code):
        super().__init__(code)
        # Nothing here has an effect, so an instruction that no result reads changes nothing.
        used, kept = set(), []
        for i in reversed(self.code):
            if i[0].startswith("$") or i[0] in used:
                used.update(i[4])
                kept.append(i)
        self.code = kept[::-1]

    def constant(self, name):
        while name in self.made and self.made[name][3] == "COPY":
            name = self.made[name][4][0]
        return name in self.made and self.made[name][3] == "G_FCONSTANT"

    def tree(self, name, flag, regs):
        """The complete expression with the flag: its operations and the values of its operands."""
        _, _, _, op, args, _ = self.made[name]
        parts = []
        for x in args:
            inner = self.made.get(x)
            linked = inner and flag in inner[2] and inner[3].startswith("G_F") and inner[3] != "G_FCONSTANT"
            parts.append(self.tree(x, flag, regs) if linked else regs[x])
        return (op, *parts)

    def rewrites(self, i, regs, target):
        name, ty, flags, op, args, _ = i
        found = []
        if "reassoc" in flags and op in CHAINS and len(leaves := self.leaves(name)) > 3:
            sides = tuple(tuple(every("G_FNEG", ty, [[regs[x]]], target)) if negative else (regs[x],) for x, negative in leaves)
            found += groupings(CHAINS[op], ty, sides, target)
            i = (name, ty, flags - {"reassoc"}, *i[3:])
        found += super().rewrites(i, regs, target)
        for flag in sorted(flags & {"reassoc", "contract", "arcp", "afn"}):
            tree = self.tree(name, flag, regs)
            names = [x[0] for x in walk(tree)]
            some = dict(afn=True, arcp="G_FDIV" in names, reassoc=len(names) > 1 or len(set(args)) < len(args) or any(map(self.constant, args)),
                        contract=len(names) > 1 and "G_FMUL" in names and any(n in SUMS for n in names))[flag]
            if some and fastmath_model.POISON not in regs.values():
                # The text of an expression also has the flags, the constants and the operands that are one register. A dependence on the
                # values alone is a weaker test, so it can only miss an error.
                text = hashlib.sha256(repr((flag, tree)).encode()).digest()
                found.append(int.from_bytes(text[:4], "big") % 0x7F800000)
        return found

    def outcomes(self, entry, target):
        """As the method of the base class, with each state one time only."""
        states = {(tuple(sorted((r, (v, v)) for r, v in entry.items())), ())}
        for i in self.code:
            then = set()
            for regs, given in states:
                known = dict(regs)
                for v in set(self.results(i, known, target)):
                    then.add((regs, (*given, v[0])) if i[0].startswith("$") else (tuple(sorted({**known, i[0]: v}.items())), given))
            if len(then) > LIMIT:
                raise Large
            states = then
        return {given for _, given in states}


def walk(tree):
    yield tree
    for x in tree[1:]:
        if type(x) is tuple:
            yield from walk(x)


def answers(old, new, entry=None):
    """For each target: each result of the new side is a result of the old one in this environment. None: not examined. `entry` is the entry
    state of a refutation. Without it there are some states."""
    a, b = Adversary(old), Adversary(new)
    states = fastmath_model.entries(old) if entry is None else [entry]
    states = states[::max(1, len(states) // STATES)]
    try:
        return [all(model.permits(a.outcomes(e, t), b.outcomes(e, t)) for e in states) for t in model.TARGETS]
    except Large:
        return None


# An expression: a number, the name of an argument, or (operation, flags, operands).


def tree(rng, leaf, flags):
    some = lambda: flags if rng.random() < 0.85 else rng.choice(("", *SETS))  # noqa: E731
    shape = rng.random()
    if shape < 0.3:
        return (rng.choice((*BINARY, "G_FDIV", "G_FADD")), some(), leaf(), leaf()) if rng.random() < 0.9 else ("G_FSQRT", some(), leaf())
    if shape < 0.8:
        first, second = rng.choice((("G_FADD", "G_FADD"), ("G_FSUB", "G_FSUB"), ("G_FMUL", "G_FMUL"), ("G_FMUL", "G_FADD"), ("G_FMUL", "G_FSUB"),
                                    ("G_FDIV", "G_FMUL"), ("G_FDIV", "G_FDIV"), ("G_FADD", "G_FSUB"), tuple(rng.choices(BINARY, k=2))))
        inner, other = (first, some(), leaf(), leaf()), leaf()
        return (second, some(), *((inner, other) if rng.random() < 0.6 else (other, inner)))
    name, made = rng.choice(("G_FADD", "G_FMUL")), leaf()
    for _ in range(rng.choice((3, 3, 4))):
        made = (name, some(), made, leaf())
    return made


def nodes(t, path=()):
    yield path, t
    if type(t) is tuple:
        for k, x in enumerate(t[2:]):
            yield from nodes(x, (*path, k + 2))


def put(t, path, new):
    return new if not path else (*t[:path[0]], put(t[path[0]], path[1:], new), *t[path[0] + 1:])


def changed(rng, t, leaf):
    """(name of the change, new expression)."""
    leaves = [p for p, x in nodes(t) if type(x) is not tuple]
    inner = [(p, x) for p, x in nodes(t) if type(x) is tuple]
    kind = rng.choice(("constant", "constant", "operand", "order", "grouping", "flags", "same", "single"))
    if kind == "constant":
        for p in rng.sample(leaves, rng.choice((1, 1, 2)) if len(leaves) > 1 else 1):
            t = put(t, p, rng.choice(NUMBERS))
    elif kind == "operand":
        t = put(t, rng.choice(leaves), leaf())
    elif kind == "order":
        path, (*head, a, b) = rng.choice([(p, x) for p, x in inner if len(x) == 4] or [((), (*t[:2], t[2], t[2]))])
        t = put(t, path, (*head, b, a)) if len(t) == 4 else t
    elif kind == "grouping":
        found = [(p, x) for p, x in inner if len(x) == 4 and type(x[2]) is tuple and len(x[2]) == 4]
        if found:
            path, (name, flags, (other, more, a, b), c) = rng.choice(found)
            t = put(t, path, (name, flags, a, (other, more, b, c)))
    elif kind == "flags":
        path, x = rng.choice(inner)
        t = put(t, path, (x[0], rng.choice(("", *SETS)), *x[2:]))
    elif kind == "single":
        path, x = rng.choice(inner)
        t = put(t, path, (rng.choice(BINARY), *x[1:])) if len(x) == 4 else t
    return kind, t


def lines(t, names, many, twice=False):
    code, count = [], itertools.count()

    def value(x):
        if type(x) is str:
            return x
        name = f"v{next(count)}"
        code.append(fm.number(name, x) if type(x) is int else fm.op(name, x[0], *map(value, x[2:]), flags=x[1]))
        return name
    last = value(t)
    if last in names:
        return fm.run(names, out=(last,))
    if twice:
        code += [fm.op("n", "G_FNEG", last), fm.op("p", "G_FNEG", "n")]
        last = "p"
    return fm.run(names, *(fm.LATER[:-3] if many else ()), *code, out=(last,))


def bare(t):
    return (t[0], "", *map(bare, t[2:])) if type(t) is tuple else t


def pair(rng):
    """(name of the change, old lines, new lines)."""
    names = "a" if rng.random() < 0.3 else ""
    leaf = lambda: "a" if names and rng.random() < 0.4 else rng.choice(NUMBERS)  # noqa: E731
    many, start = rng.random() < 0.15, tree(rng, leaf, rng.choice(SETS))
    old = lines(start, names, many)
    plain = lambda t: fastmath_model.Function(lines(bare(t), names, False)).outcomes(dict.fromkeys(("$vgpr0",) * len(names), 0x3F800000), model.TARGETS[0])  # noqa: E731
    want = plain(start)
    if not names and rng.random() < 0.12:
        # One result of the old side, as a constant.
        try:
            results = sorted(x for row in Adversary(old).outcomes({}, model.TARGETS[0]) for x in row if x != fastmath_model.POISON)
        except Large:
            results = []
        if results:
            return "result", *live(old, lines(rng.choice(results), names, False))
    if rng.random() < 0.2:
        # The old side has no flag, or not the flags of one operation. Only here can a flag of the new side give a counterexample.
        path, x = rng.choice([(p, x) for p, x in nodes(start) if type(x) is tuple])
        less = bare(start) if rng.random() < 0.6 else put(start, path, (x[0], "", *x[2:]))
        return "added", *live(lines(less, names, many), old)
    for _ in range(40):
        kind, new = changed(rng, start, leaf)
        # Pairs with equal ordinary results and another expression are the difficult ones.
        if (new != start or kind == "same") and (plain(new) == want or rng.random() < 0.05):
            break
    return kind, *live(old, lines(new, names, many, twice=new == start))


def decided(here, pairs):
    """The row of `gmir diff` for each pair."""
    here.mkdir(parents=True)
    texts = modules({n: ((), *p[1:]) for n, p in pairs.items()})
    for side, text in zip(("before", "after"), texts, strict=True):
        if reason := illegal(text):
            raise AssertionError(f"no legal MIR: {reason}")
        (here / f"{side}.mir").write_text(text)
    done = gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out", env=environment(
        {"GMIR_COMPOSERS": "4", "LEAN_NUM_THREADS": "4"}))
    if done.returncode:
        raise AssertionError(f"exit code {done.returncode}: {(done.stdout + done.stderr)[-2000:]}")
    return json.loads((here / "out/report.json").read_text())["functions"]


def wrong(status, model_says):
    return status == "PROVED" and not all(model_says) or status == "REFUTED" and any(model_says)


def check(seed, count, jobs=8):
    """(numbers of the statuses, wrong verdicts, statuses for each change, number of verdicts that the model did not examine)."""
    rng = random.Random(seed)
    pairs = {f"r{k}": pair(rng) for k in range(count)}
    with tempfile.TemporaryDirectory(prefix="gmir-random-") as tmp:
        parts = each(lambda k: decided(Path(tmp) / str(k), dict(itertools.islice(pairs.items(), k, None, jobs))), range(jobs))
    rows = {n: row for part in parts for n, row in part.items()}
    assert rows.keys() == pairs.keys(), "a function has no answer"
    found = {n: row["status"] for n, row in rows.items()}
    known = [n for n in pairs if found[n] in ("PROVED", "REFUTED")]
    with ProcessPoolExecutor(jobs) as pool:
        given = [(*pairs[n][1:], rows[n]["function"]["inputs"] if found[n] == "REFUTED" else None) for n in known]
        said = dict(zip(known, pool.map(answers, *zip(*given), chunksize=4), strict=True))
    bad = [(n, found[n], pairs[n]) for n, x in said.items() if x is not None and wrong(found[n], x)]
    return Counter(found.values()), bad, Counter((pairs[n][0], s) for n, s in found.items()), sum(x is None for x in said.values())


if __name__ == "__main__":
    seed, count, jobs = (int(x) for x in (*sys.argv[1:], *("1", "400", "8")[len(sys.argv) - 1:]))
    total, bad, kinds, large = check(seed, count, jobs)
    print(f"seed {seed}: {count} pairs, {dict(total)}, {len(bad)} wrong verdicts, {large} verdicts not examined")
    print(*(f"  {kind}: {status} {n}" for (kind, status), n in sorted(kinds.items())), sep="\n")
    for name, status, (kind, old, new) in bad:
        print(name, status, kind, *old, "=>", *new, sep="\n  ")
    sys.exit(bool(bad))
