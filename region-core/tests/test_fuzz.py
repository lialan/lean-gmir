"""Random programs with one random change. Complete coverage must not lie.

This is a test of the checker, not a proof. It looks for a pair that the
checker calls complete, whose local statements all pass on samples, and that
still behaves differently.
"""
import itertools
import os
import random
import re
import unittest

from support import RegionError, flow, observe, verdict

PLACES = ("$A", "$B", "$C")
MASKS = ("$M", "$N")


def operand(rng, defs):
    """A scalar. The places of PLACES hold one value for each lane."""
    return rng.choice([*defs, *MASKS, str(rng.randrange(16))])


def body(rng, block, defs):
    """A few operations. New definitions join `defs`."""
    rows = []
    for k in range(rng.randrange(1, 5)):
        kind = rng.randrange(5)
        if kind < 2:
            name = f"{block.lower()}{k}"
            rows.append(f"{name} = {rng.choice(('and', 'add', 'xor', 'sub'))} {operand(rng, defs)}, {operand(rng, defs)}")
            defs.append(name)
        elif kind == 2:
            rows.append(f"{rng.choice(MASKS)} := {operand(rng, defs)}")
        else:
            guard = rng.choice(("", " if $M", " if $N", *(f" if {d}" for d in defs)))
            lanes = rng.choice(("", "", " lanes 3", " lanes 5"))
            other = rng.choice(("", "", " else zero")) if guard else ""
            value = rng.choice((operand(rng, defs), rng.choice(PLACES)))
            rows.append(f"{rng.choice(PLACES)} := {value}{guard}{lanes}{other}")
    return rows


def program(rng):
    shape, defs = rng.randrange(4), []
    start = body(rng, "P", defs)
    if shape == 0:
        blocks = dict(P=start + ["ret $A, $B"])
    elif shape == 1:
        one, two = body(rng, "L", list(defs)), body(rng, "R", list(defs))
        blocks = dict(P=start + ["c:i1 = eq $N, 0", "? c L R"], L=one + ["-> J"], R=two + ["-> J"],
                      J=[f"v = phi L:{operand(rng, defs[:1])} R:{operand(rng, defs[:1])}",
                         *body(rng, "J", [*defs, "v"]), "ret $A, v"])
    elif shape == 2:
        blocks = dict(P=start + ["c:i1 = eq $N, 0", "? c J J"],
                      J=[f"v = phi P:{operand(rng, defs)}", *body(rng, "J", [*defs, "v"]), "ret $A, v"])
    else:
        inner = [*defs, "k", "v"]
        work = body(rng, "T", inner)
        blocks = dict(P=start + ["n = and $N, 3", "-> H"],
                      H=["k = phi P:n T:k1", f"v = phi P:{operand(rng, defs)} T:{operand(rng, inner)}",
                         "c:i1 = eq k, 0", "? c X T"],
                      T=work + ["k1 = sub k, 1", "-> H"], X=["ret $A, v"])
    return blocks


def text(blocks):
    return "".join(b + ":\n" + "".join(f"  {s}\n" for s in rows) for b, rows in blocks.items())


def reread(rng, s):
    """Change one scalar that a line reads."""
    places = [m for m in re.finditer(r"\$[MN]\b|(?<!lanes )\b\d+\b", s) if m.start() > s.find("= ") > 0]
    if not places:
        return s
    m = rng.choice(places)
    return s[:m.start()] + rng.choice(("$M", "$N", "3")) + s[m.end():]


def change(rng, blocks):
    """Edit one line: a guard, lanes, an operand, an operation, or the order."""
    blocks = {b: list(rows) for b, rows in blocks.items()}
    b = rng.choice(list(blocks))
    k = rng.randrange(len(blocks[b]))
    row = blocks[b][k]
    edits = [lambda s: re.sub(r" if \S+", "", s).replace(" else zero", ""), lambda s: re.sub(r" lanes \d+", "", s),
             lambda s: re.sub(r" if \S+", " if $N", s), lambda s: s.replace(" else zero", ""),
             lambda s: re.sub(r"\b(and|add|xor|sub)\b", rng.choice(("and", "add", "xor", "sub")), s),
             lambda s: reread(rng, s),
             lambda s: re.sub(r"^\? c (\w) (\w)", r"? c \2 \1", s),
             lambda s: re.sub(r"(= phi \w:)\S+", r"\g<1>" + rng.choice(("$M", "3")), s),
             lambda s: re.sub(r"^ret (\S+), (\S+)", r"ret \2, \1", s)]
    if rng.random() < 0.15 and len(blocks[b]) > 2 and ":=" in row:
        del blocks[b][k]
    else:
        blocks[b][k] = rng.choice(edits)(row)
    return blocks


class Soundness(unittest.TestCase):
    def test_complete_means_equal(self):
        rounds, counts = int(os.environ.get("REGION_FUZZ", "400")), dict(complete=0, caught=0, skipped=0)
        for seed in range(rounds):
            rng = random.Random(seed)
            first = program(rng)
            pair = text(first), text(change(rng, first))
            try:
                old, new = (flow.graph(t, s) for t, s in zip(pair, ("old", "new")))
            except RegionError:
                counts["skipped"] += 1
                continue
            with self.subTest(seed=seed):
                try:
                    done = verdict(old, new)
                except RegionError as exc:
                    # The contract rejects this pair before any extraction.
                    self.assertEqual(str(exc), "observations use different places")
                    counts["caught"] += 1
                    continue
                if done.status != "complete" or done.bad:
                    counts["caught"] += 1
                    continue
                counts["complete"] += 1
                for a, m, n in itertools.product(([1, 2, 3, 4], 9), (0, 1, 15), (0, 2)):
                    entry = {"$A": a, "$B": 5, "$C": [7, 0, 2**32 - 1, 1], "$M": m, "$N": n}
                    self.assertEqual(observe(old, entry), observe(new, entry), "\n--\n".join(pair))
        print(counts) if rounds > 400 else None
        self.assertGreater(min(counts["complete"], counts["caught"]), rounds // 10, counts)


if __name__ == "__main__":
    unittest.main()
