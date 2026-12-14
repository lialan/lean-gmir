from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from opcheck import compare


class FoldSamples(unittest.TestCase):
    def test_exact_result(self):
        shift = dict(w=8, ops=["8:0x01","8:0x08"], out=None)
        carry = dict(w=1, res=1, ops=["8:0xff","8:0x1"], out="0x1")
        for name, row in [("G_SHL",shift), ("G_UADDO",carry)]:
            self.assertEqual(compare(name,[row]), 1)
            with self.assertRaisesRegex(ValueError, name):
                compare(name,[dict(row,out="0x0")])

    def test_profile(self):
        row = dict(w=32, ops=["32:0x3fc00000"], out="0x1")
        self.assertEqual(compare("G_FPTOSI",[row,dict(row,w=8)]), 1)
        self.assertEqual(compare("G_STRICT_FPTOSI",[row]), 0)
        with self.assertRaises(ValueError):
            compare("G_FPTOSI",[dict(row,out="0x100000001")])
