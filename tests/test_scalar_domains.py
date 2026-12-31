"""Named scalar cases: the Lean worker against the stated results of tests/data/scalar-results.txt.

The table has the sign boundary, a zero shift and a full shift, an unused poison operand, one poison operand at a time and the
limits of each field, for complete small widths and for the widths 7 to 256.
"""
import unittest

import region_fixtures as fx
from generic_cases import operation
from test_worker import check_jobs

DIVISIONS = {"G_SDIV", "G_UDIV", "G_SREM", "G_UREM", "G_SDIVREM", "G_UDIVREM"}


def numbers(text):
    return [None if x == "-" else int(x) for x in text.split()]


def stated():
    """(line, requests of the worker, results) for each line of the table."""
    for line in (fx.ROOT / "tests/data/scalar-results.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        head, _, rows = line.partition(": ")
        key, inputs, _, outputs = head.split()
        inputs, outputs = ([*map(int, x.split(","))] for x in (inputs, outputs))
        rows = [[*map(numbers, x.split(" = "))] for x in rows.split("; ")]
        if key in DIVISIONS:
            # The evaluator of single statements needs a literal divisor.
            jobs = [operation(key, inputs[:1], outputs, [given[:1]], [(inputs[1], given[1])]) for given, _ in rows]
        else:
            jobs = [operation(key, inputs, outputs, [given for given, _ in rows])]
        yield line, jobs, [want for _, want in rows]


class Domains(unittest.TestCase):
    def test_lean_gives_the_stated_results(self):
        table = [*stated()]
        self.assertEqual(len(table), 800)
        jobs = [job for _, part, _ in table for job in part]
        replies = iter([reply for k in range(0, len(jobs), 32) for reply in check_jobs(jobs[k:k + 32])])
        wrong = []
        for line, part, want in table:
            rows = [row for _ in part for row in next(replies).get("rows", ())]
            if [[None if x == "poison" else int(x, 16) for x, _ in row["outputs"]] for row in rows] != want:
                wrong.append(line)
        self.assertEqual(wrong[:10], [])

    def test_the_examples_of_the_assignment(self):
        """The bytes that section 8 of the assignment names, with their results written here as numbers."""
        examples = (("G_ROTL", (0x81, 1), 0x03, 8), ("G_ROTL", (0x81, 9), 0x03, 8), ("G_ROTR", (0x81, 1), 0xc0, 8),
                    ("G_FSHL", (0x12, 0x34, 0), 0x12, 8), ("G_FSHR", (0x12, 0x34, 0), 0x34, 8),
                    ("G_FSHL", (0x12, 0x34, 4), 0x23, 8), ("G_FSHR", (0x12, 0x34, 12), 0x23, 8),
                    ("G_UAVGFLOOR", (254, 255), 254, 8), ("G_UAVGCEIL", (254, 255), 255, 8),
                    ("G_ICMP:slt", (0x80, 0x01), 1, 1), ("G_ICMP:ult", (0x80, 0x01), 0, 1))
        replies = check_jobs([operation(key, [8] * len(args), [w], [args], []) for key, args, _, w in examples])
        self.assertEqual([[int(x, 16) for x, _ in r["rows"][0]["outputs"]] for r in replies], [[want] for _, _, want, _ in examples])


if __name__ == "__main__":
    unittest.main()
