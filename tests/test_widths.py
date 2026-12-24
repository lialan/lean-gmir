"""Each mandatory access form of Phase 2.8 in each address space and with each width (width_cases.py).

The production classes run the pairs through `gmir diff` and strict replay, and compare each verdict with byte_model.py, which uses
nothing of the pipeline. `Registry` compares the table with the frozen rows of `memory.forms` in docs/phase26/coverage.json. It
starts no product command: the verdicts that it counts are those that the production classes require.
"""
from collections import defaultdict
import json
import re
import unittest
from unittest.mock import patch

# This import gives the path of the product modules.
import byte_model
from byte_model import ModelPairs, select
import object_cases
import pointer_cases
import region_fixtures as fx
import test_stores
import width_cases
from flag_cases import PROVED, REFUTED

CASES = width_cases.build()
FORMS = [f for f in json.loads((fx.ROOT / "docs/phase26/coverage.json").read_text())["memory"]["forms"] if f["classification"] == "mandatory"]
LOAD = re.compile(r"(%\w+):_\(i(\d+)\) = G_(SEXT)?LOAD (.*\(load \(s(\d+)\).*)")
WIDER = re.compile(r"(%\w+):_\(i(\d+)\) = G_ANYEXT (%\w+)\(i(\d+)\)")
INREG = re.compile(r"(%\w+):_\((i\d+)\) = G_SEXT_INREG (%\w+), (\d+)")
interpret = byte_model.run


def simple(lines, ones):
    """The function with one value for all high bits without a rule, in the instructions that byte_model.py knows."""
    out = []
    for x in lines:
        if (m := LOAD.fullmatch(x)) and int(m[2]) > int(m[5]):
            n = m[1] + "n"
            out.append(f"{n}:_(i{m[5]}) = G_LOAD {m[4]}")
            source, small, wide, name, signed = n, int(m[5]), int(m[2]), m[1], m[3]
        elif m := WIDER.fullmatch(x):
            source, small, wide, name, signed = m[3], int(m[4]), int(m[2]), m[1], None
        elif m := INREG.fullmatch(x):
            out.append(f"{m[1]}n:_(i{m[4]}) = G_TRUNC {m[3]}({m[2]})")
            source, small, wide, name, signed = m[1] + "n", int(m[4]), m[2][1:], m[1], True
        else:
            out.append(x)
            continue
        if signed:
            out.append(f"{name}:_(i{wide}) = G_SEXT {source}(i{small})")
        else:
            high = (1 << wide) - (1 << small) if ones else 0
            out += [f"{name}z:_(i{wide}) = G_ZEXT {source}(i{small})", f"{name}k:_(i{wide}) = G_CONSTANT i{wide} {high}",
                    f"{name}:_(i{wide}) = G_OR {name}z, {name}k"]
    return out


class Widths(ModelPairs):
    TABLE, SHARDS = width_cases, 4

    def test_the_verdicts_agree_with_langref(self):
        """One value for the high bits on both sides. For a proof this is a legal choice of the old side for each choice of the new
        side. For a refutation the reader of each free value ignores the high bits, so each choice gives the same difference."""
        for ones in (False, True):
            # The new side of a proof can be a zero extension. Then only the choice 0 of the old side matches it.
            skip = re.compile(r"load_anyext_s(16|32)" if ones else r"(?!)")
            cases = {n: x for n, x in self.cases.items() if not skip.match(n)}
            rows = {n: x for n, x in self.rows.items() if n in cases}
            with patch.object(type(self), "cases", cases), patch.object(type(self), "rows", rows), \
                    patch.object(byte_model, "run", lambda x, s, f=ones: interpret(simple(x, f), s)):
                super().test_the_verdicts_agree_with_langref()


@fx.real_library_check
class Scalar(Widths, unittest.TestCase):
    """load-scalar and load-vector-16."""
    IDS = ("loads.scalar",)


@fx.real_library_check
class AnyExtended(Widths, unittest.TestCase):
    """load-anyext, load-anyext-s16 and load-anyext-s64."""
    IDS = ("loads.any",)


@fx.real_library_check
class ZeroExtended(Widths, unittest.TestCase):
    """extload-s16, extload-s32 and extload-s64 with G_ZEXTLOAD."""
    IDS = ("loads.zero",)


@fx.real_library_check
class SignExtended(Widths, unittest.TestCase):
    """The same rows with G_SEXTLOAD."""
    IDS = ("loads.sign",)


@fx.real_library_check
class Stores(Widths, unittest.TestCase):
    """store-scalar, store-trunc, store-trunc-s16, store-trunc-s64 and store-vector-16."""
    IDS = ("stores",)


@fx.real_library_check
class Copies(Widths, unittest.TestCase):
    """bulk-copy."""
    IDS = ("copies",)


@fx.real_library_check
class Moves(Widths, unittest.TestCase):
    """bulk-move."""
    IDS = ("moves",)


@fx.real_library_check
class Fills(Widths, unittest.TestCase):
    """bulk-set."""
    IDS = ("fills",)


# The number of bits of a pointer in each address space.
POINTERS = {0: 64, 1: 64, 3: 32, 4: 64, 5: 32}


def pointer_rows(lines):
    """Each (form of the registry, space) of the pointer operations of a function. This reads the MIR text only."""
    found = set()
    for x in lines:
        m = re.search(r"%[\w.]+:\w*\((\w+)\) = (.*?)\b(G_\w+)\b", x)
        if not m or "inbounds" in m[2]:
            continue
        result, flags, op = m[1], m[2].split(), m[3]
        spaces = [int(s) for s in re.findall(r"\(p(\d+)\)", x)]
        bits = POINTERS.get(int(result[1:])) if result[0] == "p" else int(result[1:])
        if op == "G_PTR_ADD":
            found.add(("ptradd-wrap-flags" if flags else f"ptradd-{bits}", int(result[1:])))
        elif op == "G_PTRMASK":
            found.add((f"ptrmask-{bits}", int(result[1:])))
        elif op == "G_PTRTOINT":
            found.add(("ptrtoint-same" if bits == POINTERS.get(spaces[-1]) else "ptrint-resize", spaces[-1]))
        elif op == "G_INTTOPTR":
            width = int(re.search(r"\([is](\d+)\)$", x)[1])
            found.add(("inttoptr-same" if bits == width else "ptrint-resize", spaces[0]))
        elif op == "G_ADDRSPACE_CAST":
            pair = {spaces[-1], int(result[1:])}
            if pair == {0, 3} or pair <= {0, 1, 4}:
                found |= {("cast-nonnull" if flags else "cast-local" if 3 in pair else "cast-same-bits", s) for s in pair}
        elif op == "G_FRAME_INDEX":
            found.add(("frame-private", int(result[1:])))
        elif op == "G_GLOBAL_VALUE":
            found.add(("global-lds" if result == "p3" else "global-64", int(result[1:])))
    return found


class Registry(unittest.TestCase):
    """100 % of the frozen mandatory forms have a function-level proof and a refutation."""

    def test_each_access_form_has_each_width_in_each_space(self):
        found = defaultdict(set)
        for old, new, want in CASES.values():
            for form, space, width, natural in width_cases.rows(old) | width_cases.rows(new):
                found[form, space, width].add(want)
                found[form, "natural" if natural else "weak"].add(want)
        forms = [f for f in FORMS if f["origin"] in ("access", "bulk")]
        self.assertEqual(len(forms), 16)
        for f in forms:
            for space in f["addressSpaces"]:
                for width in f["widths"]:
                    with self.subTest((f["id"], space, width)):
                        self.assertEqual(found[f["id"], space, width], {PROVED, REFUTED})
            for kind in ("natural", "weak")[:1 + (len(f["alignment"]) > 1)]:
                self.assertEqual(found[f["id"], kind], {PROVED, REFUTED}, (f["id"], kind))

    def test_each_pointer_form_is_in_each_space(self):
        found = defaultdict(set)
        for table in (pointer_cases, object_cases):
            for old, new, want in table.build().values():
                for row in pointer_rows(old) | pointer_rows(new):
                    found[row].add(want)
        forms = [f for f in FORMS if f["origin"] not in ("access", "bulk")]
        self.assertEqual(len(forms), 14)
        for f in forms:
            for space in f["addressSpaces"]:
                with self.subTest((f["id"], space)):
                    self.assertLessEqual({PROVED, REFUTED}, found[f["id"], space])


class Table(unittest.TestCase):
    def test_each_pair_is_in_one_class(self):
        parts = [set(select(width_cases, (i,))) for i in width_cases.ID]
        self.assertEqual(set().union(*parts), set(CASES))
        self.assertEqual(sum(map(len, parts)), len(CASES))
        classes = (Scalar, AnyExtended, ZeroExtended, SignExtended, Stores, Copies, Moves, Fills)
        self.assertEqual([i for c in classes for i in c.IDS], [*width_cases.ID])


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = width_cases


if __name__ == "__main__":
    unittest.main()
