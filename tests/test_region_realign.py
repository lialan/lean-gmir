"""Review 2.2, RD06: two sides with their instructions in different orders.

The function theorem decides each pair. A region with another partner on the other side can have a local counterexample, and this
is no verdict about the function.
"""
import tempfile
import unittest

import region_fixtures as fx
from gmir_cli import compared

# A shared instruction `s` stands between the two members of the changed fragment on the old side only.
OLD = "%a = G_AND %x, #255\n%s = G_ADD %x, %y\n%b = G_AND %a, #15\n%r = G_XOR %b, %y"
NEW = "%b = G_AND %x, #15\n%r = G_XOR %b, %y\n%s = G_ADD %x, %y"
# The XOR operands exchange places. The two orders need different local statements.
OTHER = ("%a = G_AND %x, #255\n%s = G_ADD %x, %y\n%b = G_AND %a, #15\n%r = G_XOR %b, %s\n%t = G_MUL %s, %r",
         "%b = G_AND %x, #15\n%s = G_ADD %y, %x\n%r = G_XOR %s, %b\n%t = G_MUL %r, %s")
# The changed fragment needs the shared `%a`, and the shared `s` stands between them.
APART = ("%a = G_AND %x, #255\n%s = G_ADD %a, %y\n%b = G_AND %a, #15\n%r = G_XOR %b, %s",
         "%a = G_AND %x, #255\n%s = G_ADD %a, %y\n%b = G_AND %x, #15\n%r = G_XOR %b, %s")
# The same change with the shared instruction in the same place on both sides.
PLAIN = ("%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %y\n%s = G_ADD %r, %x",
         "%b = G_AND %x, #15\n%r = G_XOR %b, %y\n%s = G_ADD %r, %x")


def ended(text, outputs):
    uses = "".join(f", implicit $vgpr{k}" for k, _ in enumerate(outputs.split()))
    return [*fx.block(text, outputs), "S_ENDPGM 0" + uses]


# All four producers are ANDs. The definitions of the masks depend on different entry registers, even across an extra instruction.
EQUAL = ("%a = G_AND %x, #255\n%b = G_AND %a, #15\n%c = G_AND %y, #255\n%d = G_AND %c, #7\n%r = G_XOR %b, %d",
         "%d = G_AND %y, #7\n%b = G_AND %x, #15\n%r = G_XOR %d, %b")
PAIRS = dict(inter=((OLD, NEW), "%r %s"), other=(OTHER, "%r %t"), apart=(APART, "%r %s"), plain=(PLAIN, "%s"), equal=(EQUAL, "%r"))


@fx.real_library_check
class Realign(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        _, cls.rows, cls.again = compared(tmp.name, {n: [ended(x, outputs) for x in pair] for n, (pair, outputs) in PAIRS.items()})

    def test_each_order_is_proved(self):
        for name in PAIRS:
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["basis"]), ("PROVED", "function-theorem"), row.get("reason"))
                self.assertEqual(row["function"]["axioms"], ["Classical.choice", "Quot.sound", "propext"])
                self.assertEqual((self.again[name]["status"], self.again[name]["function"]), ("ACCEPTED", row["function"]))

    def test_a_local_counterexample_does_not_win(self):
        """The regions pair the first AND of one side with the first AND of the other side. These two masks are different."""
        self.assertIn("REGION_REFUTED", {r["status"] for r in self.rows["equal"]["regions"]})
        self.assertEqual(self.rows["equal"]["status"], "PROVED")


if __name__ == "__main__":
    unittest.main()
