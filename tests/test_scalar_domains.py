"""Complete small domains and limits of the scalar operations (Phase 2.7, 27B17).

For each operation the test compares three results: the compiled Lean evaluator, the untrusted executor and a
reference on exact integers, fractions or lists of bits. The references are in test_flags.py, test_multi_result.py,
test_scalar_pairs.py, test_bits.py and test_bcore_semantics.py. They come from the text of LangRef.md and GenericOpcode.md, and
they call nothing of the pipeline. `choices` compares the operations with a free result with test_region_choice.Reference.

docs/phase27/scalar-domains.json has the number of samples of each domain. `python3 tests/test_scalar_domains.py
--write` generates the file again. The tests need the built library. Only `Lean` starts Lean.
"""
import itertools
import json
import math
import sys
import unittest

import region_fixtures as fx
import choice_cases
import region_program
import test_bcore_semantics as oracle
import test_bits
import test_fields
import test_fixed_point
import test_flags
import test_multi_result
from generic import operation
from region_choice import behaviors
from region_core.exec import POISON
from region_semantics import Semantics
from test_scalar_forms import FAMILIES, FIXED, OPEN
from test_region_choice import Reference, entries, entry_text, graph, plain, program, registers
from test_scalar_pairs import OPERATIONS, icmp, inreg
from worker import call

RECORD = fx.ROOT / "docs/phase27/scalar-domains.json"
WIDE = (7, 24, 32, 64, 128)
PREDICATES = ("eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle")
UNARY = ("ABS", "BITREVERSE", "BSWAP", "CTPOP", "CTLS", "CTLZ", "CTTZ", "CTLZ_ZERO_POISON", "CTTZ_ZERO_POISON",
         "CONSTANT_FOLD_BARRIER")
AMOUNT = ("SHL", "LSHR", "ASHR", "ROTL", "ROTR", "SSHLSAT", "USHLSAT")
RESIZE = ("TRUNC", "ZEXT", "SEXT", "TRUNC_SSAT_S", "TRUNC_SSAT_U", "TRUNC_USAT_U")
BINARY = ("ADD", "SUB", "MUL", "AND", "OR", "XOR", "ABDS", "ABDU", "SMIN", "SMAX", "UMIN", "UMAX", "SAVGCEIL", "UAVGCEIL",
          "SAVGFLOOR", "UAVGFLOOR", "SDIV", "UDIV", "SREM", "UREM", "SMULH", "UMULH", "SADDSAT", "UADDSAT", "SSUBSAT",
          "USUBSAT", "CLMUL", "CLMULH", "CLMULR")
BITS = ("G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_EXTRACT", "G_INSERT", "G_BITCAST")
FIELDS = ("G_UBFX", "G_SBFX")
ASSERTIONS = ("G_ASSERT_ZEXT", "G_ASSERT_SEXT", "G_ASSERT_ALIGN")
FREE = ("G_IMPLICIT_DEF", "G_FREEZE", "G_ANYEXT")
# The evaluator of single statements has no such operation. Another test compares its Lean text with the reference.
OTHER_LEAN = {
    "G_CONSTANT_FOLD_BARRIER": "The program model renders it as a copy: test_the_barrier_is_a_copy",
    "G_BITCAST": "The program model renders it as a copy: test_bits.py Rendered",
    **dict.fromkeys(ASSERTIONS, "test_the_text_of_an_assertion_agrees"),
    **dict.fromkeys(FREE, "test_the_lean_executions_of_a_free_result_agree"),
    **dict.fromkeys(sorted(op for op in FIXED if "DIV" in op), "test_bcore_semantics.py Lean")}
# The operand widths of the complete domain, if they are not (8,) or (4, 4). LLVM has no 8-bit G_BSWAP.
COMPLETE = {"G_BSWAP": (16,), "G_SELECT": (1, 4, 4), "G_FSHL": (4, 4, 3), "G_FSHR": (4, 4, 3), "G_INSERT": (8, 4),
            **dict.fromkeys(FIELDS, (4, 3, 3)), **dict.fromkeys(FIXED, (4, 4, 1)), **dict.fromkeys(test_multi_result.CARRY, (4, 4, 1))}
DIVISIONS = {"G_SDIV", "G_UDIV", "G_SREM", "G_UREM", "G_SDIVREM", "G_UDIVREM"}


def corners(w):
    """Values next to each limit, a carry in each half, and a value with different bytes."""
    centers = (0, 1 << w - 1, 1 << w // 2, int("5a3c" * 8, 16))
    return sorted({(x + d) % (1 << w) for x in centers for d in (-1, 0, 1)})


def shapes():
    """Yield (operation key, operand widths, result widths, domain name)."""
    for name, small, wide in (("complete", (4,), ()), ("limits", (), WIDE)):
        for op in BINARY:
            for w in small or wide:
                yield f"G_{op}", (w, w), (w,), name
        for op in AMOUNT:
            # The amount has its own width: one that cannot hold the width of the value, and wider ones.
            for w, a in [(4, 2), (4, 4), (4, 6)] if small else [(w, a) for w in wide for a in (5, 8, w)]:
                yield f"G_{op}", (w, a), (w,), name
        for op in ("FSHL", "FSHR"):
            for w, a in [(3, 4), (4, 3)] if small else [(w, a) for w in wide for a in (5, 8)]:
                yield f"G_{op}", (w, w, a), (w,), name
        for op in ("SCMP", "UCMP"):
            for w in small or wide:
                yield f"G_{op}", (w, w), (2,), name
        for p in PREDICATES:
            for w in small or wide:
                yield f"G_ICMP:{p}", (w, w), (1,), name
        for w in small or wide:
            yield "G_SELECT", (1, w, w), (w,), name
        for op in UNARY:
            for w in (8,) if small else wide:
                if op == "BSWAP" and w % 16:
                    continue
                out = 8 if op.startswith("CT") else w
                yield f"G_{op}", (w,), (out,), name
        if small:
            yield "G_BSWAP", (16,), (16,), "complete"
        for op in RESIZE:
            pairs = [(8, 4), (8, 1), (7, 3)] if small else [(24, 7), (32, 16), (64, 32), (128, 24)]
            if small and "EXT" in op:
                pairs += [(16, 8), (9, 8)]
            for big, little in pairs:
                yield f"G_{op}", *(((little,), (big,)) if "EXT" in op else ((big,), (little,))), name
        for w, n in [(8, 1), (8, 3), (8, 7)] if small else [(24, 7), (32, 8), (64, 32), (128, 96)]:
            yield f"G_SEXT_INREG:{n}", (w,), (w,), name
        for op in sorted(test_multi_result.PAIRS):
            div, carry = op in test_multi_result.DIVREM, op in test_multi_result.CARRY
            for w in small or (*(8,) * div, *wide):
                yield op, (w, w, *(1,) * carry), (w, w if div else 1), name
        for part, count in [(4, 2), (2, 4), (1, 8)] if small else [(8, 3), (16, 2), (32, 2), (32, 4), (64, 2)]:
            yield "G_UNMERGE_VALUES", (part * count,), (part,) * count, name
            yield "G_MERGE_VALUES", (part,) * count, (part * count,), name
        for whole, part in [(8, 4), (8, 1), (8, 7)] if small else [(24, 7), (32, 8), (64, 32), (128, 24)]:
            for at in sorted({0, 1, (whole - part) // 2, whole - part}):
                yield f"G_EXTRACT:{at}", (whole,), (part,), name
                if part < 7 or not small:
                    yield f"G_INSERT:{at}", (whole, part), (whole,), name
        for w in (8,) if small else (16, 32, 64, 128):
            yield "G_BITCAST", (w,), (w,), name
            for op in ASSERTIONS:
                # An alignment is a power of two, and its largest value has the exponent 62.
                for n in sorted({1 << min(n, 62) if op == "G_ASSERT_ALIGN" else n for n in (1, w // 2, w - 1)}):
                    yield f"{op}:{n}", (w,), (w,), name
        for w in small or wide:
            for op in FIELDS:
                yield op, (w, *((3, 3) if small else (32, 32))), (w,), name
            for op in FIXED:
                legal = oracle.scales(w, op[2] == "S")
                for scale in legal if small else (legal[0], legal[len(legal) // 2], legal[-1]):
                    for edge in ("", ":edge") if small else ("",):
                        yield f"{op}:{scale}{edge}", (w, w, 1), (w,), name


def reference(key, sizes, outs, args):
    """The results, with None for poison, or TRAP."""
    op, _, extra = key.partition(":")
    w = outs[0]
    if op in test_multi_result.PAIRS:
        found = test_multi_result.expected(op, sizes[0], args)
        return test_flags.TRAP if found == "trap" else tuple(found)
    if op in BITS:
        return test_bits.reference(key, outs, sizes, args)
    if op in ASSERTIONS:
        return (test_fields.REFERENCES[op](w, args, sizes, f", {extra}"),)
    if op in FIELDS:
        return (None if None in args else oracle.field(w, op == "G_SBFX", *args),)
    if op in FIXED:
        form, (scale, _, edge), up = (op[2] == "S", "DIV" in op, op.endswith("SAT")), extra.partition(":"), args[2]
        # A poison direction is no direction that a program can have. Then the operands alone decide about undefined behavior.
        if form[1] and not test_fixed_point.runs(form, w, int(scale), bool(edge), bool(up), *args[:2]):
            return test_flags.TRAP
        return (None if None in args else oracle.value(form, w, int(scale), bool(edge), bool(up), *args[:2]),)
    if op == "G_SELECT":
        c, a, b = args
        return (None if c is None else a if c else b,)
    if op in ("G_SSHLSAT", "G_USHLSAT") and args[1] is not None and args[1] >= w:
        return (None,)
    if op == "G_ICMP":
        found = icmp(w, args, sizes, f"intpred({extra})")
    elif op == "G_SEXT_INREG":
        found = inreg(w, args, sizes, f", {extra}")
    elif op == "G_CONSTANT_FOLD_BARRIER":
        found, = args
    elif op == "G_SEXT":
        found = None if args[0] is None else test_flags.signed(args[0], sizes[0]) % (1 << w)
    elif op in OPERATIONS:
        found = None if None in args else OPERATIONS[op](w, args, sizes)
        found = None if found is None else found % (1 << w)
    else:
        found = test_flags.value(op, [], w, args, sizes)
    return found if found == test_flags.TRAP else (found,)


def points(sizes, domain, op=""):
    if domain == "complete":
        yield from itertools.product(*(range(1 << w) for w in sizes))
    else:
        amounts = {0, 1}
        values = [corners(w) for w in sizes]
        if len(sizes) > 1 and sizes[-1] != 1:
            # The counts 0, w - 1, w and w + 1, if the last operand can hold them.
            amounts |= {n for n in (sizes[0] - 1, sizes[0], sizes[0] + 1) if n < 1 << sizes[-1]}
            values[-1] = sorted({*values[-1], *amounts})
        if op in FIELDS:
            w, top = sizes[0], (1 << sizes[1]) - 1
            values[1] = values[2] = sorted({0, 1, w // 2, w - 1, w, w + 1, top - 1, top})
        yield from itertools.product(*values)
    # The direction of a fixed-point operation is a choice of the program model, so it is never poison.
    for k in range(len(sizes) - (op.partition(":")[0] in FIXED)):
        yield tuple(None if i == k else 1 for i in range(len(sizes)))


def batches(jobs, limit=200000):
    """Indices of jobs whose texts fit in one request of the worker."""
    batch, size = [], 0
    for k, job in enumerate(jobs):
        n = len(json.dumps(job))
        if batch and (size + n > limit or len(batch) == 32):
            yield batch
            batch, size = [], 0
        batch.append(k)
        size += n
    yield batch


def compare():
    """(errors, record) over all shapes."""
    errors, record, jobs, wants = [], {}, [], []
    for key, sizes, outs, domain in shapes():
        execute = Semantics.function(key, (), tuple(f"i{w}" for w in sizes), tuple(f"i{w}" for w in outs))
        types, defined = [f"i{w}" for w in sizes], []
        count = dict(widths=[list(sizes), list(outs)], samples=0, poison=0, undefined=0)
        for args in points(sizes, domain, key):
            want = reference(key, sizes, outs, args)
            given = [POISON if x is None else x for x in args]
            trap = want == test_flags.TRAP
            count["samples"] += 1
            count["undefined"] += trap
            count["poison"] += not trap and None in want
            if Semantics.traps(key, types, given) != trap:
                errors.append(f"{key} {sizes} {args}: undefined behavior {not trap}, reference {trap}")
            elif not trap:
                got = tuple(None if x == POISON else x for x in execute(*given))
                if got != want:
                    errors.append(f"{key} {sizes} {args}: executor {got}, reference {want}")
                defined.append((args, want))
        record.setdefault(key, {}).setdefault(domain, []).append(count)
        if key.partition(":")[0] in OTHER_LEAN:
            continue
        groups = {None: defined}
        if key in DIVISIONS:
            # The evaluator of single statements needs a literal divisor, and no signed divisor -1. `leanDivisions` in
            # the record gives the tests with the other divisors. Undefined divisions are not in `defined`.
            groups = {}
            for args, want in defined:
                if key[2] == "U" or args[1] != (1 << sizes[1]) - 1:
                    groups.setdefault(args[1], []).append((args, want))
        for divisor, rows in groups.items():
            literals = [] if divisor is None else [(sizes[1], divisor)]
            for k in range(0, len(rows), 256):
                part = rows[k:k + 256]
                inputs = list(sizes[:1] if literals else sizes)
                jobs.append(operation(key, inputs, list(outs), [args[:len(inputs)] for args, _ in part], literals))
                wants.append((key, sizes, part))
    for batch in batches(jobs):
        for reply, (key, sizes, part) in zip(call("evalBatch", [jobs[k] for k in batch]), (wants[k] for k in batch), strict=True):
            if "rows" not in reply:
                errors.append(f"{key} {sizes}: {reply}")
                continue
            for (args, want), row in zip(part, reply["rows"], strict=True):
                got = tuple(None if x == "poison" else int(x, 16) for x, _ in row["outputs"])
                if got != want:
                    errors.append(f"{key} {sizes} {args}: Lean {got}, reference {want}")
    return errors, record


def free(op):
    """(operand widths, result width, MIR lines) of the complete domain of an operation with a free result."""
    ins, w = dict(G_IMPLICIT_DEF=((), 8), G_FREEZE=((8,), 8), G_ANYEXT=((8,), 10))[op]
    entry = tuple(f"%x:_(i{v}) = COPY $vgpr0" for v in ins)
    return ins, w, choice_cases.block(f"%r:_(i{w}) = {op}" + " %x(i8)" * bool(ins), ("%r", w), entry=entry)


def permitted(op, w, x):
    """The results that GenericOpcode.md permits. None is poison."""
    if op == "G_IMPLICIT_DEF" or op == "G_FREEZE" and x is None:
        return set(range(1 << w))
    return {x} if op == "G_FREEZE" or x is None else {k << 8 | x for k in range(1 << w - 8)}


def choices():
    """(errors, record) of the operations with a free result: each operand and each choice of the executor."""
    errors, record = [], {}
    for op in FREE:
        ins, w, lines = free(op)
        p, other, count = program(lines), Reference(lines), dict(widths=[list(ins), [w]], samples=0, poison=0, results=0)
        for entry in entries(lines):
            x = next((v for _, v in entry.values()), None)
            want = {("returns", (v,)) for v in permitted(op, w, x)}
            got = plain(behaviors(p, registers(entry)))
            if not got == want == other.results(entry):
                errors.append(f"{op} {entry}: executor {sorted(got)[:4]}, reference {sorted(want, key=str)[:4]}")
            count["samples"] += 1
            count["poison"] += bool(ins) and x is None
            count["results"] += len(want)
        record[op] = count
    return errors, record


def text(record, chosen):
    rows = ",\n".join(f"  {json.dumps(k)}: {json.dumps(v)}" for k, v in sorted(record.items()))
    note = ("Generated by tests/test_scalar_domains.py. `widths` has the operand widths and the result widths. The domain "
            "`complete` has each operand value and one row for each poison operand. `limits` has the values next to each "
            "limit. `poison` and `undefined` count the exceptional samples, and each other sample has a value. `otherLean` names the "
            "comparison with the Lean text if the evaluator of single statements has no such operation. `choices` has the operations "
            "with a free result, with the number of entry states and of all permitted results. G_CONSTANT has no operand.")
    return "{\n" + f' "comment": {json.dumps(note)},\n "leanDivisions": "test_divisions.py and test_multi_result.py Rendered",\n "otherLean": {json.dumps(OTHER_LEAN)},\n "choices": {json.dumps(chosen)},\n "operations": {{\n{rows}\n }}\n}}\n'


class Domains(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.errors, cls.record = compare()
        cls.other_errors, cls.chosen = choices()

    def test_lean_the_executor_and_the_reference_agree(self):
        self.assertEqual(self.errors[:10], [])
        self.assertEqual(self.other_errors[:10], [])

    def test_the_barrier_is_a_copy(self):
        """The function theorem has the same instruction for both. The executor compares its values in `compare`."""
        for w in (1, 7, 32, 128):
            line = f"%x:_(i32) = COPY $vgpr0\n%a:_(i{w}) = G_CONSTANT i{w} 1\n%b:_(i{w}) = "
            end = f"\n%c:_(i{w}) = G_ADD %b, %b\n%t:_(i1) = G_ICMP intpred(eq), %c(i{w}), %b\n%r:_(i32) = G_ZEXT %t(i1)\n$vgpr0 = COPY %r(i32)"
            texts = [list(map(region_program.lean_inst, region_program.program(graph((line + x + end).split("\n"))).blocks[0][0]))
                     for x in (f"COPY %a(i{w})", "G_CONSTANT_FOLD_BARRIER %a")]
            self.assertEqual(*texts)

    def test_the_examples_of_the_assignment(self):
        """The bytes that section 8 of the assignment names, with their results written here as numbers."""
        examples = (("G_ROTL", (0x81, 1), 0x03, 8), ("G_ROTL", (0x81, 9), 0x03, 8), ("G_ROTR", (0x81, 1), 0xc0, 8),
                    ("G_FSHL", (0x12, 0x34, 0), 0x12, 8), ("G_FSHR", (0x12, 0x34, 0), 0x34, 8),
                    ("G_FSHL", (0x12, 0x34, 4), 0x23, 8), ("G_FSHR", (0x12, 0x34, 12), 0x23, 8),
                    ("G_UAVGFLOOR", (254, 255), 254, 8), ("G_UAVGCEIL", (254, 255), 255, 8),
                    ("G_ICMP:slt", (0x80, 0x01), 1, 1), ("G_ICMP:ult", (0x80, 0x01), 0, 1))
        jobs = []
        for key, args, want, w in examples:
            sizes = [8] * len(args)
            with self.subTest(key=key, args=args):
                self.assertEqual(reference(key, sizes, [w], args), (want,))
                self.assertEqual(tuple(Semantics.function(key, (), ("i8",) * len(args), (f"i{w}",))(*args)), (want,))
            jobs.append(operation(key, sizes, [w], [args], []))
        replies = call("evalBatch", jobs)
        self.assertEqual([[int(x, 16) for x, _ in r["rows"][0]["outputs"]] for r in replies], [[want] for _, _, want, _ in examples])

    def test_the_record_is_current(self):
        self.assertEqual(json.loads(RECORD.read_text()), json.loads(text(self.record, self.chosen)))

    def test_each_mandatory_opcode_has_a_domain(self):
        """The widths and the number of samples, and not only the name of the domain. The numbers are calculated here again."""
        ops = {op for family in FAMILIES.values() for op in family} - OPEN.keys() - {"G_UMULL", "G_SMULL"}
        found = {}
        for key, domains in self.record.items():
            for name, counts in domains.items():
                found.setdefault(key.partition(":")[0], {}).setdefault(name, []).extend((key, x) for x in counts)
        self.assertEqual(ops - found.keys(), {"G_CONSTANT", *FREE})
        for op, domains in found.items():
            with self.subTest(op):
                self.assertEqual(domains.keys(), {"complete", "limits"})
                sizes = {tuple(x["widths"][0]) for _, x in domains["complete"]}
                narrow = {(8,), (4, 4)} if op not in COMPLETE else {COMPLETE[op]}
                self.assertTrue(narrow & sizes, sizes)
                for key, x in domains["complete"]:
                    # Each value of each operand, and one sample with poison for each operand that can have it.
                    ins = x["widths"][0]
                    self.assertEqual(x["samples"], math.prod(1 << w for w in ins) + len(ins) - (op in FIXED), key)
                wide = {max(x["widths"][0] + x["widths"][1]) for _, x in domains["limits"]}
                self.assertLessEqual({32, 64, 128}, wide)
                for key, x in domains["limits"]:
                    # At least zero, one, the largest value, the signed limits and their neighbors for each operand.
                    self.assertGreaterEqual(x["samples"], math.prod(min(1 << w, 7) for w in x["widths"][0]), key)
        # The two sizes that the assignment gives, for the operations with one operand and with two equal operands.
        for op in ("G_SEXT", "G_ZEXT", "G_UNMERGE_VALUES", "G_EXTRACT", "G_BITCAST", *ASSERTIONS, "G_TRUNC", "G_ABS", "G_CTLZ"):
            self.assertTrue([x for _, x in found[op]["complete"] if (x["widths"][0], x["samples"]) == ([8], 257)], op)
        for op in ("G_MERGE_VALUES", "G_SDIVREM", "G_UDIVREM", "G_ADD", "G_UADDO", "G_SHL"):
            self.assertTrue([x for _, x in found[op]["complete"] if (x["widths"][0], x["samples"]) == ([4, 4], 258)], op)
        for op in FIXED:    # Each legal scale at 4 bits, with each direction and in both readings of a result at the edge.
            self.assertEqual(len(domains := found[op]["complete"]), 2 * len(oracle.scales(4, op[2] == "S")), op)
            self.assertEqual({x["samples"] for _, x in domains}, {16 * 16 * 2 + 2})
        self.assertEqual({op: (x["samples"], x["results"]) for op, x in self.chosen.items()},
                         dict(G_IMPLICIT_DEF=(1, 256), G_FREEZE=(257, 512), G_ANYEXT=(257, 1025)))

    def test_the_limits_have_each_boundary(self):
        for w in (4, *WIDE):
            top = 1 << w
            self.assertLessEqual({0, 1, top - 1, top // 2 - 1, top // 2, top // 2 + 1, (1 << w // 2) - 1, 1 << w // 2}, set(corners(w)), w)


class Lean(test_flags.Comparison, unittest.TestCase):
    """The operations that the evaluator of single statements does not have. These tests run `lake env lean`."""

    def test_the_text_of_an_assertion_agrees(self):
        body = ["def shown {w : Nat} (x : Expr w) (e : Env) : String :=",
                '  match x.eval e with | .poison => "p" | .val y => toString y.toNat',
                "def values (w : Nat) (xs : List Nat) : List (Value w) := .poison :: xs.map (.val <| BitVec.ofNat w ·)"]
        jobs = [(key, sizes, outs) for key, sizes, outs, _ in shapes() if key.partition(":")[0] in ASSERTIONS]
        rows = []
        for key, sizes, outs in jobs:
            w, = sizes
            values = list(range(1 << w)) if w <= 8 else corners(w)
            expr = region_program.lean_expr(("op", key, w, [("in", 0, w)]))
            body.append(f'run_cmd Lean.logInfo (" ".intercalate ((values {w} {values}).map fun x => '
                        f"shown ({expr} : Expr {w}) (Regs.env (Regs.set (fun _ _ => .poison) {w} 0 x))))")
            rows.append([reference(key, sizes, outs, (x,))[0] for x in (None, *values)])
        self.assertEqual(sum(len(r) == 257 for r in rows), 9)
        seen = [x.partition("info: ")[2] or x for x in self.lean("\n".join(body)) if x.strip()]
        for (key, sizes, _), want, line in zip(jobs, rows, seen, strict=True):
            self.assertEqual(line.split(), ["p" if x is None else str(x) for x in want], (key, sizes))

    def test_the_lean_executions_of_a_free_result_agree(self):
        """One execution for each entry state and each choice."""
        body, wants = ["open Lean"], []
        for op in FREE:
            ins, w, lines = free(op)
            step = 1 << 8 if op == "G_ANYEXT" else 1     # The number of a choice has the free bits at their place.
            body.append(f"def p_{op} : ChoiceProgram := {program(lines).lean()}")
            for entry in entries(lines):
                want = permitted(op, w, next((v for _, v in entry.values()), None))
                body.append(f"#eval IO.println (Json.arr ((List.range {len(want)}).map fun c => "
                            f"p_{op}.traceEnd [List.replicate 4 (c * {step})] {entry_text(entry)}).toArray).compress")
                wants.append((op, entry, want))
        for (op, entry, want), line in zip(wants, self.lean("\n".join(body)), strict=True):
            ends = json.loads(line)
            self.assertEqual({(e[0], *e[2]) for e in ends}, {("returns", v) for v in want}, (op, entry))


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        (found, record), (other, chosen) = compare(), choices()
        if found or other:
            sys.exit("\n".join([*found, *other][:20]))
        RECORD.write_text(text(record, chosen))
    else:
        unittest.main()
