"""A counterexample that depends on the choices of poison values."""
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_region_report import replay
from test_regions import gmir


def scalar(code):
    return code + """
$vgpr1 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr1"""


class Variants(unittest.TestCase):
    @fx.real_library_check
    def test_inactive_wide_anyext(self):
        # The frozen byte is shared, so the sum is even. Extending poison adds no choices.
        old = scalar("""%one:_(i8) = G_CONSTANT i8 1
%nine:_(i8) = G_CONSTANT i8 9
%q:_(i8) = G_SHL %one, %nine
%u:_(i8) = G_FREEZE %q
%s:_(i8) = G_ADD %u, %u
%base:_(i16) = G_CONSTANT i16 1
%amount:_(i16) = G_CONSTANT i16 40
%p:_(i16) = G_SHL %base, %amount
%g:_(i32) = G_ANYEXT %p(i16)
%r:_(i32) = G_ZEXT %s(i8)""")
        new = scalar("%r:_(i32) = G_CONSTANT i32 1")
        with tempfile.TemporaryDirectory() as tmp:
            paths = [Path(tmp) / name for name in ("old.mir", "new.mir")]
            for path, body in zip(paths, (old, new), strict=True):
                path.write_text(fx.module({"f": body}))
            out = Path(tmp) / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(run)
            row = native_report.functions(out)["f"]
            self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"), row)
            self.assertEqual(row["function"]["inputs"], {})
            again, = native_report.accepted(out, replay(out))
            self.assertEqual((again["status"], again["function"]["status"]), ("ACCEPTED", "REFUTED"))
