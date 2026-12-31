"""`G_EXTRACT`, `G_INSERT` and the bit fields in the function theorem (Phase 2.7, 27B02 to 27B04).

`Meaning` and `Forms` use the built worker and do not start Lean. `Meaning` compares the compiled Lean
evaluator, the untrusted executor and `reference`, which works on lists of bits. `Production` runs the pairs of
field_cases.py through `gmir diff` and strict replay.
"""
import re
import unittest

import field_cases
import flag_cases
import legal_pairs
import test_flags
from region_core.exec import POISON
from explicit_semantics import Semantics
from test_generic import evaluate
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


# The operands of an operation are outside the range that LLVM gives, in it, or not defined.
OUTSIDE, INSIDE, UNDEFINED = "outside", "inside", "undefined"
# Each shard checks the complete library in the kernel two times, so more shards are not faster.
SHARDS = 5


def split(x, w):
    return [x >> k & 1 for k in range(w)]


def join(bits):
    return sum(b << k for k, b in enumerate(bits))


# Other operations that `run` must know, and the operations with a range. test_fixed_point.py adds its own.
REFERENCES = {}


def field_state(w, args, sizes, code):
    """The state of the offset and the size of a field."""
    return UNDEFINED if None in args[1:] else INSIDE if args[1] < args[1] + args[2] <= w else OUTSIDE


RANGES = dict(G_UBFX=field_state, G_SBFX=field_state)


def reference(op, w, args, widths, at=None):
    """One instruction on lists of bits, from MachineVerifier.cpp and GenericOpcodes.td. None is poison."""
    if None in args:
        return None
    if op == "G_MERGE_VALUES":
        return join([b for x, v in zip(args, widths) for b in split(x, v)])
    bits = split(args[0], widths[0])
    if op == "G_EXTRACT":
        return join(bits[at:at + w])
    if op == "G_INSERT":
        return join(bits[:at] + split(args[1], widths[1]) + bits[at + widths[1]:])
    _, start, size = args
    if not start < start + size <= w:
        return OUTSIDE
    part = bits[start:start + size]
    return join(part + [part[-1] if op == "G_SBFX" else 0] * (w - size))


def run(lines, inputs, outside=None, states=None):
    """Run straight-line MIR text. Return TRAP or `test_flags.seen`. It uses nothing of the pipeline.

    `outside` is the reading of a field outside the range: None is poison, and TRAP is undefined behavior. The set
    `states` gets the state of each operation with a range that runs.
    """
    regs = {"$vgpr3": inputs["$vgpr1"], **inputs}
    widths = {**dict.fromkeys(regs, 32), "$vgpr0_vgpr1": 64}
    for line in lines:
        target, _, code = line.rpartition(" = ")
        if not target:
            continue
        place, _, typ = target.partition(":")
        w = int(re.search(r"i(\d+)\)", typ)[1]) if typ else None
        *flags, op = re.match(r"(?:[a-z]+ )*[A-Z_0-9a-z]+", code)[0].split()
        names = re.findall(r"%\d+|\$\w+", code)
        given, sizes = [regs[x] for x in names], [widths.get(x, 32) for x in names]
        if states is not None and op in RANGES:
            states.add(RANGES[op](w, given, sizes, code))
        if op in REFERENCES:
            value = REFERENCES[op](w, given, sizes, code)
            if value == test_flags.TRAP:
                return value
        elif op == "G_CONSTANT":
            value = int(code.split()[-1]) % (1 << w)
        elif op == "COPY":
            value = given[0]
        elif op in ("G_EXTRACT", "G_INSERT"):
            value = reference(op, w, given, sizes, int(code.rpartition(", ")[2]))
        elif op in ("G_MERGE_VALUES", "G_UBFX", "G_SBFX"):
            value = reference(op, w, given, sizes)
        else:
            value = test_flags.value(op, flags, w, given, sizes)
            if value == test_flags.TRAP:
                return value
        if value == OUTSIDE or op in ("G_UBFX", "G_SBFX") and None in given[1:]:
            if outside == test_flags.TRAP:
                return test_flags.TRAP
            value = None
        regs[place], widths[place] = value, w or sizes[0]
    return test_flags.seen(lines, regs, widths)


def forms(top):
    """Each legal form up to the width `top`: opcode, result width, operand widths and offset."""
    for wide in range(2, top + 1):
        for small in range(1, wide):
            for at in range(wide - small + 1):
                yield "G_EXTRACT", small, [wide], at
                yield "G_INSERT", wide, [wide, small], at


class Meaning(unittest.TestCase):
    def agree(self, op, w, widths, at, rows):
        execute = Semantics.function(f"{op}:{at}", (), tuple(f"i{v}" for v in widths), (f"i{w}",))
        lean = evaluate(f"{op}:{at}", widths, [w], rows)
        for row, (seen,) in zip(rows, lean, strict=True):
            want = reference(op, w, row, widths, at)
            mine, = execute(*(POISON if x is None else x for x in row))
            self.assertEqual(None if mine == POISON else mine, want, (op, w, widths, at, row))
            self.assertEqual(None if seen == "poison" else int(seen, 16), want, (op, w, widths, at, row))

    def test_small_fields_clear_and_replace(self):
        for op, w, widths, at in forms(4):
            rows = [(1 << at,), (None,)] if op == "G_EXTRACT" else [(1 << at, 0), (0, 1), (None, 1), (0, None)]
            self.agree(op, w, widths, at, rows)

    def test_limits_of_larger_widths(self):
        for wide, small in ((8, 7), (24, 7), (32, 1), (32, 8), (64, 32), (96, 32), (128, 64), (128, 24), (256, 1)):
            # An upper field ending exactly at the word boundary.
            at = wide - small
            self.agree("G_EXTRACT", small, [wide], at, [(1 << (wide - 1),), (None,)])
            self.agree("G_INSERT", wide, [wide, small], at, [((1 << wide) - 1, 0), (0, 1), (0, None)])


def in_one_block(lines):
    """`run` has no branch."""
    return not any(x.startswith("G_BR") for x in lines)


def execute(lines, inputs, outside=None, states=None):
    """`run` for a function with one conditional branch (`field_cases.guarded`), and with one join (`field_cases.joined`)."""
    if in_one_block(lines):
        return run(lines, inputs, outside, states)
    at = next(k for k, x in enumerate(lines) if x.startswith("G_BRCOND"))
    compare, = [x for x in lines[:at] if "G_ICMP" in x]
    predicate, a, b = re.search(r"intpred\((\w+)\), (%\d+)\(i32\), (%\d+)", compare).groups()
    copies = {m[1]: inputs[m[2]] for x in lines if (m := re.match(r"(%\d+):_\(i32\) = COPY (\$\w+)", x))}
    copies |= {m[1]: int(m[2]) for x in lines if (m := re.match(r"(%\d+):_\(i32\) = G_CONSTANT i32 (\d+)", x))}
    x, y = copies[a], copies[b]
    if x is None:
        return test_flags.TRAP
    if predicate[0] == "s":
        x, y = (test_flags.signed(v, 32) for v in (x, y))
    taken = dict(ule=x <= y, ult=x < y, ugt=x > y, sle=x <= y, slt=x < y)[predicate]
    first, second = lines.index("bb.1:"), lines.index("bb.2:")
    head = [x for x in lines[:at] if x != compare]
    end = lines.index("bb.3:") if "bb.3:" in lines else len(lines)
    body = head + (lines[second + 1:end] if taken else lines[first + 1:second])
    # Each PHI of the join is a copy of the value from the arm that ran. No PHI reads another PHI here.
    came = "%bb.2" if taken else "%bb.1"
    for x in lines[end + 1:]:
        target, _, code = x.partition(" = G_PHI ")
        body.append(f"{target} = COPY {dict((b, v) for v, b in re.findall(r'(%[0-9]+)[(]i32[)], (%bb[.][0-9]+)', code))[came]}(i32)" if code else x)
    return run(body, inputs, outside, states)


class Cases(unittest.TestCase):
    def test_the_new_side_is_wrong_for_an_overflowing_addition(self):
        cases = field_cases.build()
        for name in field_cases.READS_MORE:
            def wrong(x, y):
                source, target = (run(c, test_flags.registers((x, y))) for c in cases[name][:2])
                return not test_flags.allowed(source, target)
            self.assertTrue(wrong(0x7fffffff, 1), name)
            self.assertFalse(wrong(0x12345678, 1), name)

    def test_the_expectations_agree_with_the_reference(self):
        """A set low bit and a one-bit field. Production checks both readings of each refutation."""
        given = test_flags.registers((1, 1))
        for name, (source, target, expected) in field_cases.build().items():
            if expected in (flag_cases.PROVED, flag_cases.VALID):
                with self.subTest(name):
                    states = set()
                    for reading in (None, test_flags.TRAP):
                        self.assertTrue(test_flags.allowed(*(execute(x, given, reading, states) for x in (source, target))))
                    self.assertNotIn(OUTSIDE, states)


@real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = field_cases
    SHARDS = SHARDS

    def test_the_verdicts_agree_with_langref(self):
        """`Cases` checks the expectations. Here the input of each kernel theorem is a counterexample too."""
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.REFUTED:
                with self.subTest(name):
                    given = test_flags.registers((None, None)) | self.rows[name]["function"]["inputs"]
                    states = set()
                    for reading in (None, test_flags.TRAP):
                        self.assertFalse(test_flags.allowed(*(execute(x, given, reading, states) for x in (source, target))),
                                         given)
                    self.assertLessEqual(states, {INSIDE}, given)

    def test_an_illegal_constant_range_is_invalid_input(self):
        """27B03: the decoder rejects the region, and the function is UNSUPPORTED with the reason of the region. It is no claim."""
        for key in ("ubfx", "sbfx"):
            for name in ("size_zero", "offset_at_width", "past_the_end", "sum_wraps"):
                for pair in (f"{key}_{name}", f"{key}_{name}_back"):
                    self.unsupported(pair, self.rows[pair])

    def test_a_counterexample_can_need_internal_poison(self):
        """F27-045 under gmir-entry-v2. The poison comes from the addition."""
        for name in self.known(*field_cases.READS_MORE):
            row = self.rows[name]
            self.assertEqual((row["status"], row["function"]["inputs"].keys()), ("REFUTED", {"$vgpr0", "$vgpr1"}), name)
            self.assertEqual(row["function"]["inputs"]["$vgpr0"], 0x7fffffff, name)

if __name__ == "__main__":
    unittest.main()
