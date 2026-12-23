"""The bounds that keep an operation in the range of LLVM (GMIR/InRange.lean, Phase 2.7, B2 and B3).

`Search` runs random programs. It compares the bounds of integration/region_ranges.py with executions, and the kernel
must accept each certificate (`rangesOK`). `Rules` compares each rule of the search with all operands at small widths.
Both need the built library only. No test here runs `gmir diff`.
"""
import itertools
import json
import os
import random
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import region_fixtures as fx
import fixed_point
import region_partial
import region_program
import region_ranges
import region_replay
from region_core.exec import POISON
from region_semantics import function

BINARY = ("G_AND", "G_OR", "G_XOR", "G_UMIN", "G_UMAX", "G_SMIN", "G_SMAX", "G_ADD", "G_SUB", "G_MUL", "G_SHL", "G_LSHR",
          "G_ASHR", "G_UDIV", "G_UREM")
PREDICATES = ("eq", "ne", "slt", "sgt", "ult", "ugt", "sle", "sge", "ule", "uge")


def inside(span, w, x):
    signed = x - (1 << w) if x >> (w - 1) else x
    return span[0] <= x <= span[1] and span[2] <= signed <= span[3]


def spans(w):
    """The spans of some sets of values: each interval of the unsigned and of the signed integers."""
    top = 1 << w
    found = {region_ranges.of_unsigned(w, lo, hi) for lo in range(top) for hi in range(lo, top)}
    found |= {region_ranges.of_signed(w, lo, hi) for lo in range(-top // 2, top // 2) for hi in range(lo, top // 2)}
    return sorted(found)


class Rules(unittest.TestCase):
    def test_each_rule_contains_each_result(self):
        """All spans and operands at three bits."""
        w = 3
        for op in BINARY:
            run = function(op, (), (f"i{w}",) * 2, (f"i{w}",))
            results = {(a, b): run(a, b)[0] for a, b in itertools.product(range(1 << w), repeat=2)
                       if not (op in ("G_UDIV", "G_UREM") and b == 0)}
            for p, q in itertools.product(spans(w), repeat=2):
                out = region_ranges.RULES[op](w, p, q)
                for (a, b), c in results.items():
                    if c != POISON and inside(p, w, a) and inside(q, w, b) and not inside(out, w, c):
                        self.fail(f"{op} {p} {q}: {a}, {b} gives {c}, outside {out}")

    def test_the_condition_of_a_branch(self):
        w = 3
        for pred in PREDICATES:
            run = function("G_ICMP:" + pred, (), (f"i{w}",) * 2, ("i1",))
            true = [(a, b) for a, b in itertools.product(range(1 << w), repeat=2) if run(a, b) == (1,)]
            for p, q in itertools.product(spans(w), repeat=2):
                left, right = region_ranges.cut(pred, w, p, q)
                for a, b in true:
                    if inside(p, w, a) and inside(q, w, b):
                        self.assertTrue(inside(left, w, a) and inside(right, w, b), (pred, p, q, a, b))

    def test_the_limits_of_a_box_decide(self):
        """`fits` at the corners against each pair of operands, for each operation without saturation at three bits."""
        w = 3
        for name in (n for n in fixed_point.NAMES if not n.endswith("SAT")):
            for scale in range(w + (name[2] == "U")):
                key = f"{name}:{scale}"
                form = fixed_point.parse(key)
                expr = "op", key, w, [("in", 0, w), ("in", 1, w)]
                for p, q in itertools.product(spans(w), repeat=2):
                    facts = region_ranges.Facts({(w, 0): p, (w, 1): q})
                    every = all(region_partial.decided(expr, [a, b]) for a in range(1 << w) for b in range(1 << w)
                                if inside(p, w, a) and inside(q, w, b))
                    if region_ranges.in_range(facts, w, expr):
                        self.assertTrue(every, (key, p, q, form))


def straight(rng):
    """The code of one block. It ends with a field or a product whose operands come from the earlier values."""
    names, code = ["%x", "%y"], []

    def some():
        return rng.choice(names) if rng.random() < .7 else "#" + str(rng.choice((0, 1, 3, 7, 15, 31, 255, 65535, -1)))
    for k in range(rng.randrange(1, 6)):
        code.append(f"%t{k} = {rng.choice(BINARY[:13])} {some()}, {some()}")
        names.append(f"%t{k}")
    a, b = rng.choice(names[2:]), rng.choice(names[2:])
    code += [f"%m = G_AND {a}, #{rng.choice((7, 15, 31, 255, 65535))}", f"%n = G_{rng.choice(('LSHR', 'ASHR'))} {b}, #{rng.choice((16, 24, 28))}",
             "%k = G_AND %n, #7", "%l = G_ADD %k, #1"]
    code.append("%r = " + rng.choice(("G_UBFX %x, %m, %l", "G_SBFX %x, %m, #4", "G_UBFX %x, #3, %l", "G_UMULFIX %m, %n, 0",
                                      "G_SMULFIX %m, %n, 0", f"G_UBFX %x, {a}, %l")))
    return code


LOOP = """bb.0:
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
%z:_(i32) = G_CONSTANT i32 0
%o:_(i32) = G_CONSTANT i32 1
%k:_(i32) = G_CONSTANT i32 {limit}
G_BR %bb.1
bb.1:
%i:_(i32) = G_PHI %z(i32), %bb.0, %j(i32), %bb.2
%s:_(i32) = G_PHI %y(i32), %bb.0, %t(i32), %bb.2
%c:_(i1) = G_ICMP intpred(ult), %i(i32), %k
G_BRCOND %c(i1), %bb.2
G_BR %bb.3
bb.2:
%r:_(i32) = G_UBFX %x, %i(i32), %o
%t:_(i32) = G_ADD %s, %r
%j:_(i32) = G_ADD %i, %o
G_BR %bb.1
bb.3:
$vgpr0 = COPY %s(i32)
S_ENDPGM 0, implicit $vgpr0"""


def program(lines):
    return region_program.program(region_replay.project(fx.module({"f": lines}), "f", "old")[2].doc)


def certificate(p):
    """The Lean arguments, or None if the search has no proof."""
    try:
        return region_partial.range_proof(p, region_program.target)
    except LookupError:
        return None


def accepts(rows):
    """Lean: `rangesOK` of each `(program, T, Γ)`."""
    body = ["import GMIR", "open GMIR", "set_option maxRecDepth 100000"]
    for k, (p, registers, facts) in enumerate(rows):
        blocks = [f"⟨{region_program.lean_list(map(region_program.lean_inst, insts))}, {region_program.lean_term(term)}⟩"
                  for insts, term in p.blocks]
        body += [f"def p{k} : Program := ⟨{region_program.lean_list(blocks)}, by decide +kernel⟩",
                 f"#eval p{k}.withChoices.rangesOK {registers} {facts}"]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Ranges.lean"
        path.write_text("\n".join(body) + "\n")
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT, capture_output=True, text=True,
                             env={"LEAN_NUM_THREADS": "4", **os.environ})
    if run.returncode:
        raise AssertionError(run.stdout[:3000] + run.stderr[:1000])
    return [json.loads(x) for x in run.stdout.split()]


DECIDED = region_partial.decided


def poison_or_inside(expr, values):
    """The condition of `InRange`: an operand of the range is poison, or all operands are in the range."""
    counts = values[1:] if region_partial.is_field(expr) else values[:2]
    return POISON in counts or DECIDED(expr, values)


class Search(unittest.TestCase):
    def test_random_programs(self):
        """The kernel accepts each certificate. Without one, some input leaves the range or the bounds are too weak."""
        rng, rows, proved, left = random.Random(11), [], 0, 0
        values = (0, 1, 7, 28, 31, 32, 255, 65535, 1 << 16, (1 << 31) - 1, 1 << 31, (1 << 32) - 1)
        for _ in range(160):
            p = program(fx.block("\n".join(straight(rng)), "%r"))
            found = certificate(p)
            points = [*itertools.product(values, values), *((rng.getrandbits(32), rng.getrandbits(32)) for _ in range(60))]
            entries = [{(32, region_program.location(f"$vgpr{k}")): v for k, v in enumerate(point)} for point in points]
            with mock.patch.object(region_partial, "decided", poison_or_inside):
                good = all(region_partial.follow(p, e) for e in entries)
            if found:
                rows.append((p, *found))
                proved += 1
                self.assertTrue(good)
            left += not good
        self.assertGreater(min(proved, left), 20)
        self.assertEqual(accepts(rows), [True] * len(rows))

    def test_a_loop_counter(self):
        """The bound of a counter comes from the comparison in the header. The certificate has one fact list for each block."""
        def loop(limit):
            return program(fx.number(LOOP.format(limit=limit).splitlines()))
        good, bad = loop(32), loop(33)
        found = certificate(good)
        self.assertIsNotNone(found)
        self.assertIsNone(certificate(bad))
        weaker = found[1].replace("⟨0, 31, 0, 31⟩", "⟨0, 30, 0, 30⟩")
        # The certificate of one program is no evidence for the other one, and a changed bound is no invariant.
        self.assertEqual(accepts([(good, *found), (bad, *found), (good, found[0], "[]"), (good, "[]", found[1])]),
                         [True, False, False, False])
        if weaker != found[1]:
            self.assertEqual(accepts([(good, found[0], weaker)]), [False])


if __name__ == "__main__":
    unittest.main()
