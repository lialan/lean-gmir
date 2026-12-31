"""Regressions of the Phase 01 audit on abstract graphs."""
import unittest


from support import flow
from region_core.canon import InvalidProgram, RegionError


def write(form, before="", after=""):
    return f"P:\n{before}  $A{form}\n{after}  ret $A\n"


class ConditionalWrites(unittest.TestCase):
    """P0-1. The form of a write is part of its meaning."""

    def test_malformed_ranges(self):
        for form in ("[0:0] := 7", "[30:16] := 7"):
            with self.assertRaisesRegex(RegionError, "bitRange"):
                flow.graph(write(form, "  $A := $X\n"))

    def test_each_write_reads_an_earlier_definition(self):
        """A full write leaves no value of its own, so its reads need their own check."""
        late = "  v = and $X, 255\n"
        for form in (" := v", " := 7 if v", " := v lanes 3", "[0:32] := v"):
            with self.subTest(form):
                flow.graph(write(form, late))
                # A later write can hide the value. The program is still malformed.
                for rest in ("", "  $A := 1\n"):
                    with self.assertRaisesRegex(InvalidProgram, "definition after its use"):
                        flow.graph(write(form, after=late + rest))

    def test_the_entry_block_has_no_phi(self):
        """The function start is no predecessor, so a phi has no value there, also if a loop gives it one later."""
        text = "{}P:\n  v = phi {}\n  c:i1 = eq $x, 0\n  ? c X P\nX:\n  ret {}\n"
        flow.graph(text.format("E:\n  -> P\n", "E:1 P:v", "v"))
        for seen in ("v", "$x"):
            with self.subTest(seen), self.assertRaisesRegex(InvalidProgram, "phi without a value at the function entry"):
                flow.graph(text.format("", "P:v", seen))

JOIN = """
P:
  c:i1 = eq $x, 0
  ? c {} {}
L:
  a = add $y, 1
  -> J
R:
  b = add $y, 2
  -> J
J:
  v = phi {}
  ret v
"""


if __name__ == "__main__":
    unittest.main()
