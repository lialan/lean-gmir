"""A byte order that the target triple does not have."""
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import bulk_cases
import load_cases
import store_cases
import test_memory_contract
import vector_ops_cases
from test_region_report import replay


def big(text):
    return text.replace('datalayout = "e-', 'datalayout = "E-')


def narrow():
    wide = load_cases.lines("%a = load i32 %p\n%h = lshr i32 %a, 24\n%r = trunc i8 %h", ty="i8")
    short = load_cases.lines("%r = load i8 %p", ty="i8")
    return wide, short


@fx.real_library_check
class EndianReplay(unittest.TestCase):
    def test_a_big_endian_layout_of_a_little_endian_target_has_no_verdict(self):
        # llc replaces the layout of the file with the one of the triple. An
        # answer would be for another byte order than the file states.
        cases = {n: v for n, v in load_cases.build().items() if n.startswith("endian_")}
        cases["high_prefix"] = narrow()
        cases["split_word"] = (load_cases.lines("%r = 19088743\nstore i32 %r, %p, align 1"),
                               load_cases.lines(load_cases.BYTES + "%r = 19088743"))
        bulk = bulk_cases.build()
        cases.update({n: bulk[n][:2] for n in ("copy_itself", "fill_word")})
        stores = store_cases.build()
        cases.update({n: stores[n] for n in ("overlay_any", "overlay_any_wrong")})
        cases.update({n: v for n, v in vector_ops_cases.build().items()
                      if n in ("c16_little_endian", "c16_big_endian", "c15_rotate_is_shuffle")})
        modules = [big(store_cases.module({n: p[k] for n, p in cases.items()})) for k in (0, 1)]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rows = test_memory_contract.diff(root, "big", modules)
            self.assertEqual({n: (r["status"], r["reason"]) for n, r in rows.items()},
                             dict.fromkeys(cases, ("UNSUPPORTED", fx.BIG_ENDIAN)))
            code, answer, error = replay(root / "big")
            self.assertEqual((code, answer and answer["status"]), (0, "ACCEPTED"), error)
