"""A function without a function theorem has no verdict, also if its local change is correct."""
import tempfile
import unittest

import region_fixtures as fx
from test_region_report import compared


def isolated_pair():
    before = fx.module(dict(f=[
        "%x:_(i32) = COPY $vgpr0",
        "%y:_(i32) = COPY $vgpr1",
        "%u:_(i32) = G_FREM %y, %y",
        "%z:_(i32) = G_CONSTANT i32 0",
        "%r:_(i32) = G_ADD %x, %z",
        "$vgpr0 = COPY %r(i32)",
        "$vgpr1 = COPY %u(i32)",
        "S_ENDPGM 0",
    ]))
    return before, before.replace("G_ADD %x, %z", "G_OR %x, %z")


class Scope(unittest.TestCase):
    @fx.real_library_check
    def test_an_unsupported_operation_next_to_the_change(self):
        texts = isolated_pair()
        with tempfile.TemporaryDirectory() as tmp:
            _, rows, again = compared(tmp, dict(f=(0, 1)), module=lambda sides: texts[sides["f"]])
            row = rows["f"]
            self.assertEqual((row["status"], row["scope"], row["function"]), ("UNSUPPORTED", None, None))
            self.assertTrue(row["reason"])
            self.assertEqual((again["f"]["status"], again["f"]["function"]), ("ACCEPTED", None))


if __name__ == "__main__":
    unittest.main()
