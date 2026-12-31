"""One proof and one refutation in production for each scalar opcode of the function model (Phase 2.7, 27B01, 27B16).

`Inventory` compares the pairs with the opcode list of test_scalar_forms.py. `Production` runs them through
`gmir diff` and strict replay.
"""
import json
from pathlib import Path
import re
import tempfile
import types
import unittest

import flag_cases
import legal_pairs
import region_fixtures as fx
import scalar_cases
import test_flags
from test_fields import SHARDS
from test_region_report import environment
from test_regions import gmir


def changed(source, target):
    """The opcodes of the old side that take part in the change: no instruction of the new side has the same operation on the same values.

    A value is the term of its operations. An addition or a subtraction of zero, G_XOR with zero and a COPY do not change a value, so
    an operation behind such an instruction does not take part. An operation whose result nobody reads does not take part either.
    If an operation has several results, the place that observes each of them is a part of the change.
    """
    def terms(lines):
        found, out, ends = {}, [], []
        for line in lines:
            left, equal, code = line.partition(" = ")
            names = re.findall(r"(%\w+):", left)
            if not equal or not names:
                ends += [found[x] for x in re.findall(r"%\w+", line) if x in found]
                continue
            term = re.sub(r"%\w+(?:\([^()]*\))?", lambda m: str(found.get(re.match(r"%\w+", m[0])[0], m[0])), code)
            parts = re.fullmatch(r"(COPY|G_ADD|G_SUB|G_XOR) (<\d+>)(?:, (<\d+>))?", term)
            zero = next((k for t, k in out if t == "G_CONSTANT i32 0"), None)
            if parts and (parts[1] == "COPY" or parts[3] == zero):
                found[names[0]] = parts[2]
                continue
            key = next((k for t, k in out if t == term), f"<{len(out)}>")
            if key == f"<{len(out)}>":
                out.append((term, key))
            for slot, name in enumerate(names):
                found[name] = key if len(names) == 1 else f"{key}#{slot}"
        # Write each reference with its complete term, so the two sides have one language.
        whole = {}
        for term, key in out:
            whole[key] = re.sub(r"<\d+>", lambda m: "(" + whole[m[0]] + ")", term)
        code, read = {k: t for t, k in out}, set()
        places = {f"{whole[x.partition('#')[0]]} {x.partition('#')[2]} at {k}" for k, x in enumerate(ends) if "#" in x}
        while ends:
            one = ends.pop()
            if one not in read:
                read.add(one)
                ends += re.findall(r"<\d+>(?:#\d+)?", code[one.partition("#")[0]])
        # `#1` after a term is its second result, so a read of the other result is a change too.
        return {whole[k.partition("#")[0]] + k.partition("#")[1] + k.partition("#")[2] for k in read} | places
    old, new = (terms(x.splitlines() if isinstance(x, str) else x) for x in (source, target))
    return {op for term in old - new for op in re.findall(r"^(?:[a-z]+ )*(G_[A-Z0-9_]+)", term)}


# The function pipeline has no statement about the rounding direction of a quotient, so its proofs change an operand of the quotient
# only. The arithmetic itself has the lowering theorems of GMIR/FixedDivision.lean and GMIR/FixedWide.lean, in a standalone rewrite.
STANDALONE = {"G_SDIVFIX": "sdivfix", "G_UDIVFIX": "udivfix-zero", "G_SDIVFIXSAT": "sdivfix16", "G_UDIVFIXSAT": "udivfixsat"}


class Inventory(unittest.TestCase):

    def test_what_takes_part(self):
        """An operation behind an addition of zero does not take part, and an exchange of its operands does."""
        def pair(a, b):
            return changed(*(fx.block(x + "\n%r = G_SDIVFIX %a, %b, 2", "%r") for x in (a, b)))
        same = "%a = COPY %x(i32)\n%b = COPY %y(i32)"
        self.assertEqual(pair("%a = G_ADD %x, #0\n%b = COPY %y(i32)", same), set())
        self.assertEqual(pair("%a = G_MUL %x, %y\n%b = COPY %y(i32)", same), {"G_MUL", "G_SDIVFIX"})
        self.assertEqual(pair("%a = COPY %y(i32)\n%b = COPY %x(i32)", same), {"G_SDIVFIX"})

    @fx.real_library_check
    def test_the_arithmetic_of_a_quotient_has_a_direct_proof(self):
        """Each of the four operations against its lowering to a wider division, through `gmir verify`."""
        with tempfile.TemporaryDirectory() as tmp:
            paths = [fx.ROOT / f"examples/{n}.mir" for n in STANDALONE.values()]
            for op, path in zip(STANDALONE, paths):
                old, _, new = path.read_text().partition("=>")
                self.assertRegex(old, op + r"\b")
                self.assertNotIn("DIVFIX", new)
            run = gmir("verify", *paths, "--output", Path(tmp) / "out")
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            rows = json.loads((Path(tmp) / "out/report.json").read_text())["results"]
            self.assertEqual([x["status"] for x in rows], [flag_cases.PROVED] * 4)


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = scalar_cases
    SHARDS = SHARDS

    def test_implicit_def_needs_all_source_choices(self):
        self.unsupported("implicit_def", self.rows["implicit_def"])

    def test_the_reason_for_a_missing_proof(self):
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.VALID:
                with self.subTest(name):
                    self.assertNotEqual(self.rows[name]["status"], flag_cases.REFUTED)


@fx.real_library_check
class Several(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = types.SimpleNamespace(build=scalar_cases.several)
    SHARDS = 1


@fx.real_library_check
class Pinned(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    """The opcodes whose meaning can depend on the LLVM revision, in a capture that names the pinned revision.

    The record of this capture is synthetic: the test writes it, and no compiler wrote the texts. The class shows that
    the pipeline decides these opcodes with the semantics of the pin. It is no evidence about a compiler.
    """
    CASES = types.SimpleNamespace(build=scalar_cases.pinned)
    SHARDS = SHARDS
    FILES = "*/capture/base.{}.mir"     # `compare` gives the product a saved directory.
    COMPILER = dict(version="synthetic", commit=fx.PIN, sha256="0" * 64, targets=["amdgcn"], build=[])

    @classmethod
    def compare(cls, here, before, after):
        source = fx.offline(here / "capture", dict(base=dict(before=before, after=after)), compiler=cls.COMPILER)
        return gmir("offline", source, "--output", here / "out", env=environment({}))


if __name__ == "__main__":
    unittest.main()
