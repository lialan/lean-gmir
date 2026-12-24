"""Random pairs in which BOTH sides have rewrite flags (Phase 2.9, 29C11 to 29C15). The product decides each pair, strict replay decides
it again, and an executor that has no code of the product checks each PROVED and each REFUTED.

    python3 tests/fastmath_random.py [--long] [--record FILE] [SEED [COUNT [JOBS]]]

A pair starts from one expression: one operation, two linked operations, or a chain of four or five operands. Some functions also have
twelve divisions that no operation of the expression reads. With `--long` the expression is one chain of 13 to 15 operations with the
flags, and each operation reads the result of the one before. So one expression has more rewrites than `float_flags.ALTERNATIVES`. The
new side changes a constant, an operand, the order of the operands, the grouping, the flags, or replaces the expression by a constant.
Most pairs have equal ordinary results: only the permissions differ. In some pairs (`added`) the old side does not have the flags of some
operations, and in some long pairs (`dropped`) the new side has no flag.

Two environments examine each verdict:

- `Exact` has the rewrites of fastmath_model.py and each grouping and order of a longer chain. The pin permits each of these numbers.
- `Adversary` is a stress test of the identity of an expression. For each permission it has one more number, which depends on the
  complete expression and on the values of its operands. The number is arbitrary: LLVM has no rewrite that gives it. A claim is about
  each value of `FPEnv.active`, so it must also be true for this one.

FILE gets one JSON line for each PROVED and each REFUTED: the seed, the function, both texts and each answer.
"""
import argparse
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
import unittest

import region_fixtures  # noqa: F401  (It sets the path of the modules.)
import fastmath_cases as fm
import fastmath_model
import float_model as model
from fastmath_model import CHAINS, every
from float_cases import live
from float_verdicts import evident, modules, run_legal, unanswered
from slots import each

SNAN, LEAST, NORMAL = 0x7F800001, 1, 0x00800000      # A signaling NaN, the least subnormal and the least normal number.
NUMBERS = (0, fm.MZERO, 0, fm.MZERO, 0x3F800000, 0xBF800000, 0x40000000, 0x40400000, fm.B24, fm.MB24, fm.B24, fm.MB24, fm.HUGE, fm.HUGE | 1 << 31,
           fm.TINY, fm.TINY | 1 << 31, LEAST, NORMAL, fm.PINF, fm.MINF, fm.QNAN, SNAN, fm.WITNESS[0], fm.WITNESS[1])
SETS = (fm.R, fm.A, fm.C, fm.N, fm.R + fm.N, fm.A + fm.N, fm.C + fm.R, fm.A + fm.R, fm.C + fm.A, fm.A + fm.C + fm.N + fm.R, fm.FAST)
SUMS, BINARY = ("G_FADD", "G_FSUB"), ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV")
REWRITES = "reassoc", "contract", "arcp", "afn"
LINKS = 13, 14, 15      # Operations of a long chain. test_fastmath.py compares them with `float_flags.ALTERNATIVES`.
STATES = 12             # Entry states of a function with an argument.
LIMIT = 10 ** 6         # Register states of one execution step. More of them give no answer, and that is a failure of the check.


class Large(Exception):
    """More than `LIMIT` states."""


@functools.cache
def number(op, ty, xs, target):
    return fastmath_model.number(op, ty, xs, target)


@functools.cache
def groupings(op, ty, values, target):
    """The results of each tree over the operands, in each order. `values` is sorted, and equal operands are one case."""
    if len(values) == 1:
        return frozenset(values)
    some, found = sorted(Counter(values).items()), set()
    for counts in itertools.product(*(range(n + 1) for _, n in some)):
        left = tuple(x for (x, _), k in zip(some, counts, strict=True) for _ in range(k))
        right = tuple(x for (x, n), k in zip(some, counts, strict=True) for _ in range(n - k))
        if left and right:
            for xs in itertools.product(groupings(op, ty, left, target), groupings(op, ty, right, target)):
                found.update(number(op, ty, xs, target))
    return frozenset(found)


class Exact(fastmath_model.Function):
    """Each rewrite with a formula, for chains of any length."""

    def __init__(self, code):
        super().__init__(code)
        # Nothing here has an effect, so an instruction that no result reads changes nothing.
        used, kept = set(), []
        for i in reversed(self.code):
            if i[0].startswith("$") or i[0] in used:
                used.update(i[4])
                kept.append(i)
        self.code = kept[::-1]
        # The registers that the instructions after this one read. Two states that agree there have the same results.
        self.later = [set()]
        for i in reversed(self.code):
            self.later.append(self.later[-1] - {i[0]} | self.read(i))
        self.later = self.later[-2::-1]

    def linked(self, name, flag):
        """The value is a part of the expression of the operation that reads it."""
        inner = self.made.get(name)
        return bool(inner and flag in inner[2] and inner[3].startswith("G_F") and inner[3] != "G_FCONSTANT")

    def ends(self, i, flag):
        """The operands of the complete expression with the flag."""
        return {y for x in i[4] for y in (self.ends(self.made[x], flag) if self.linked(x, flag) else {x})}

    def read(self, i):
        """Each register that `results` reads for the instruction."""
        name, _, flags, op, args, _ = i
        found = set(args).union(*(self.ends(i, f) for f in flags & set(REWRITES)))
        if "reassoc" in flags and op in CHAINS:
            found |= {x for x, _ in self.leaves(name)}
        for x in args:
            for inner, flag in ("G_FMUL", "contract"), ("G_FDIV", "arcp"):
                found |= set(self.by(x, inner, flag) or ()) if flag in flags else set()
        return found

    def rewrites(self, i, regs, target):
        name, ty, flags, op, args, _ = i
        found = []
        if "reassoc" in flags and op in CHAINS and len(leaves := self.leaves(name)) > 3:
            values = sorted(every("G_FNEG", ty, [[regs[x]]], target)[0] if negative else regs[x] for x, negative in leaves)
            found += groupings(CHAINS[op], ty, tuple(values), target)
            i = (name, ty, flags - {"reassoc"}, *i[3:])
        return found + super().rewrites(i, regs, target)

    def outcomes(self, entry, target):
        """As the method of the base class, with each state one time only."""
        states = {(tuple(sorted((r, (v, v)) for r, v in entry.items())), ())}
        for i, later in zip(self.code, self.later, strict=True):
            then = set()
            for regs, given in states:
                known = dict(regs)
                for v in set(self.results(i, known, target)):
                    new = (*given, v[0]) if i[0].startswith("$") else given
                    then.add((tuple(sorted((r, x) for r, x in {**known, i[0]: v}.items() if r in later)), new))
                if len(then) > LIMIT:
                    raise Large
            states = then
        return {given for _, given in states}


class Adversary(Exact):
    def constant(self, name):
        while name in self.made and self.made[name][3] == "COPY":
            name = self.made[name][4][0]
        return name in self.made and self.made[name][3] == "G_FCONSTANT"

    def tree(self, name, flag, regs):
        """The complete expression with the flag: its operations and the values of its operands."""
        return (self.made[name][3], *(self.tree(x, flag, regs) if self.linked(x, flag) else regs[x] for x in self.made[name][4]))

    def rewrites(self, i, regs, target):
        name, _, flags, _, args, _ = i
        found = super().rewrites(i, regs, target)
        for flag in sorted(flags & set(REWRITES)):
            tree = self.tree(name, flag, regs)
            names = [x[0] for x in walk(tree)]
            some = dict(afn=True, arcp="G_FDIV" in names, reassoc=len(names) > 1 or len(set(args)) < len(args) or any(map(self.constant, args)),
                        contract=len(names) > 1 and "G_FMUL" in names and any(n in SUMS for n in names))[flag]
            if some:
                # The text of an expression also has the flags, the constants and the operands that are one register. A dependence on the
                # values alone is a weaker test, so it can only miss an error.
                text = hashlib.sha256(repr((flag, tree)).encode()).digest()
                found.append(int.from_bytes(text[:4], "big") % 0x7F800000)
        return found


def walk(tree):
    yield tree
    for x in tree[1:]:
        if type(x) is tuple:
            yield from walk(x)


def answers(old, new, entry=None):
    """For each environment and target: each result of the new side is a result of the old one. None: not examined. `entry` is the entry
    state of a refutation. Without it there are some states."""
    states = fastmath_model.entries(old) if entry is None else [entry]
    states = states[::max(1, len(states) // STATES)]
    found = {}
    try:
        for kind in Exact, Adversary:
            a, b = kind(old), kind(new)
            found[kind.__name__] = [all(model.permits(a.outcomes(e, t), b.outcomes(e, t)) for e in states) for t in model.TARGETS]
    except Large:
        return None
    return found


def links(code):
    """The largest number of operations with one rewrite flag, each of which reads the result of the one before."""
    length = {}
    for name, _, flags, _, args, _ in fastmath_model.parse(code):
        for f in flags & set(REWRITES):
            length[name, f] = 1 + max((length.get((x, f), 0) for x in args), default=0)
    return max(length.values(), default=0)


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


def chain(rng, leaf):
    """An expression with more rewrites than the product writes one by one."""
    names, flags = rng.choice(((("G_FADD",), fm.R), (("G_FMUL",), fm.R), (("G_FADD", "G_FSUB"), fm.R), (("G_FDIV",), fm.A),
                               (("G_FDIV", "G_FMUL"), fm.A), (("G_FMUL", "G_FADD"), fm.C), (("G_FMUL", "G_FSUB"), fm.C)))
    flags, made = flags + rng.choice(("", "", fm.N, "nnan ", "nsz ")), leaf()
    for k in range(rng.choice(LINKS)):
        made = (names[k % len(names)], flags, made, leaf())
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


def long_pair(rng):
    """As `pair`, for one chain that is longer than the limit of the product. A chain has few different operands."""
    names = "a" if rng.random() < 0.3 else ""
    pool = [*rng.sample(NUMBERS, 2), 0x3F800000, *names]
    leaf = lambda: rng.choice(pool)  # noqa: E731
    start = chain(rng, leaf)
    old, how = lines(start, names, False), rng.random()
    if how < 0.25:
        # One result of the old side for the entry 1.0, as a constant.
        entry = dict.fromkeys(("$vgpr0",) * len(names), 0x3F800000)
        results = sorted(x for row in Exact(old).outcomes(entry, model.TARGETS[0]) for x in row if x != fastmath_model.POISON)
        if results:
            return "result", *live(old, lines(rng.choice(results), names, False))
    if how < 0.45:
        return "added", *live(lines(bare(start), names, False), old)
    kind, new = changed(rng, start, leaf)
    if how < 0.75:
        return "dropped", *live(old, lines(bare(new if rng.random() < 0.6 else start), names, False))
    return kind, *live(old, lines(new, names, False, twice=new == start))


def decided(here, pairs):
    """The row of `gmir diff` for each pair, with the answer of strict replay. A verdict without the evidence of the function is an error."""
    cases = {n: ((), *p[1:]) for n, p in pairs.items()}
    rows, manifests = run_legal(here, modules(cases))
    again = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in manifests}
    test = unittest.TestCase()
    test.assertEqual(rows.keys(), cases.keys())
    for name, row in rows.items():
        if row["status"] in ("PROVED", "REFUTED"):
            evident(test, name, cases[name], row, again[name], row["status"])
        else:
            unanswered(test, row, again.get(name))
    return {n: dict(row, replay=again[n]["status"] if n in again else None) for n, row in rows.items()}


def wrong(status, said):
    """A proof is true for each target of each environment. A refutation has a result that no one of them permits."""
    found = [x for some in said.values() for x in some]
    return status == "PROVED" and not all(found) or status == "REFUTED" and any(found)


def check(seed, count, jobs=8, make=pair):
    """(numbers of the statuses, statuses for each change, one record for each verdict)."""
    rng = random.Random(seed)
    return compare({f"r{k}": make(rng) for k in range(count)}, jobs, seed=seed, long=make is long_pair)


def compare(pairs, jobs, **note):
    with tempfile.TemporaryDirectory(prefix="gmir-random-") as tmp:
        parts = each(lambda k: decided(Path(tmp) / str(k), dict(itertools.islice(pairs.items(), k, None, jobs))), range(jobs))
    rows = {n: row for part in parts for n, row in part.items()}
    assert rows.keys() == pairs.keys(), "a function has no answer"
    found = {n: row["status"] for n, row in rows.items()}
    known = [n for n in pairs if found[n] in ("PROVED", "REFUTED")]
    given = [(*pairs[n][1:], rows[n]["function"]["inputs"] if found[n] == "REFUTED" else None) for n in known]
    with ProcessPoolExecutor(jobs) as pool:
        said = list(pool.map(answers, *zip(*given, strict=True))) if given else []
    records = [dict(note, function=n, change=pairs[n][0], status=found[n], theorem=rows[n]["function"]["theorem"], replay=rows[n]["replay"],
                    input=entry, model=x, wrong=x is not None and wrong(found[n], x), links=max(links(old), links(new)), old=old, new=new)
               for n, (old, new, entry), x in zip(known, given, said, strict=True)]
    return Counter(found.values()), Counter((pairs[n][0], s) for n, s in found.items()), records


def main():
    parser = argparse.ArgumentParser()
    for name, default in ("seed", 1), ("count", 400), ("jobs", 8):
        parser.add_argument(name, type=int, nargs="?", default=default)
    parser.add_argument("--long", action="store_true")
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    total, kinds, records = check(args.seed, args.count, args.jobs, long_pair if args.long else pair)
    if args.record:
        args.record.write_text("".join(json.dumps(x) + "\n" for x in records))
    bad, missed = [x for x in records if x["wrong"]], [x["function"] for x in records if x["model"] is None]
    print(f"seed {args.seed}{' long' * args.long}: {args.count} pairs, {dict(total)}, {len(records)} verdicts with strict replay, "
          f"{len(bad)} wrong verdicts, {len(missed)} verdicts not examined", *missed)
    print(*(f"  {kind}: {status} {n}" for (kind, status), n in sorted(kinds.items())), sep="\n")
    for x in bad:
        print(x["function"], x["status"], x["change"], *x["old"], "=>", *x["new"], sep="\n  ")
    return bool(bad or missed)


if __name__ == "__main__":
    sys.exit(main())
