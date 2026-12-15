"""Require the observed ANYEXT to be the one in the proposed rewrite."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from choices import check_outputs, frozen_windows


class ChoiceWindows(unittest.TestCase):
    def test_shared_observation(self):
        rows = frozen_windows()
        for name, depth in [("literal",2), ("bswap",3)]:
            original = [r for r in rows if r["fn"] == "shared_" + name]
            check_outputs(original, name, True, True)
            for mutation in ("noundef", "def", "uses", "register", "missing"):
                with self.subTest(name=name, mutation=mutation):
                    bad = deepcopy(original)
                    root, = [r for r in bad if r["interior"] == depth
                             and r["expr"]["op"] == ("G_XOR" if name == "literal" else "G_TRUNC")]
                    observer, = [r for r in bad if r["expr"]["op"] == "G_ZEXT"
                                 and r["interior"] == 1 and r["inputs"][0]["def"] == "G_ANYEXT"]
                    if mutation == "register":
                        observer["inputs"][0]["reg"] = root["root"]
                    elif mutation == "missing":
                        bad.remove(observer)
                    elif mutation == "uses":
                        ext = root["expr"]["args"][0]
                        if name == "bswap":
                            ext = ext["args"][0]
                        ext["uses"] = 1
                    else:
                        root["inputs"][0][mutation] = False if mutation == "noundef" else "G_TRUNC"
                    with self.assertRaises(ValueError):
                        check_outputs(bad, name, True, True)
