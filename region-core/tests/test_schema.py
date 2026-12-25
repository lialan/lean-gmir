"""Every schema accepts a minimal document and rejects four kinds of error."""
import copy
import json
import unittest

from support import CORE
from region_core import evidence, profiles, schema
from region_core.canon import RegionError, canonical, digest, expand, intervals, loads

KINDS = sorted(json.loads(p.read_text())["schema"] for p in (CORE / "schema").glob("*.json"))
SCALARS = dict(str="x", int=1, bool=True, any=None, num=1)


def fixture(kind, defs):
    """The smallest document that one schema node accepts."""
    if isinstance(kind, str):
        return SCALARS[kind] if kind in SCALARS else fixture(defs[kind], defs)
    if "enum" in kind:
        return kind["enum"][0]
    if "object" in kind:
        return {k: fixture(v, defs) for k, v in kind["object"].items()}
    return [] if "list" in kind else {} if "map" in kind else None


class Schemas(unittest.TestCase):
    def minimal(self, kind):
        path, = (p for p in (CORE / "schema").glob("*.json") if json.loads(p.read_text())["schema"] == kind)
        spec = json.loads(path.read_text())
        doc = dict(fixture(spec["body"], spec.get("defs", {})), schema=kind, revision=spec["revision"])
        if kind in ("ComparisonContract/v2", "ComparisonContract/v3"):
            rep = profiles.representation(dict.fromkeys(profiles.STAGE_FLAGS, False) | {"isSSA": True})
            resolve = profiles.resolve if kind == "ComparisonContract/v3" else profiles.base
            doc.update(resolve([rep, rep], False))
            doc["fragment"]["memory"] = False
        return doc

    def test_four_errors(self):
        self.assertGreaterEqual(len(KINDS), 18)
        for kind in KINDS:
            good = self.minimal(kind)
            with self.subTest(kind=kind):
                schema.check(good, kind)
                field = next(k for k in sorted(good) if k not in ("schema", "revision"))
                for change in (lambda d: d.pop(field), lambda d: d.update(surprise=1), lambda d: d.update(revision=99),
                               lambda d: d.update(schema="Other/v1")):
                    bad = copy.deepcopy(good)
                    change(bad)
                    with self.assertRaises(RegionError):
                        schema.check(bad, kind)
                typed = next(k for k in sorted(good) if k not in ("schema", "revision") and good[k] is not None)
                with self.assertRaises(RegionError):
                    schema.check(dict(good, **{typed: object()}), kind)

    def test_canonical_form(self):
        self.assertEqual(canonical(dict(b=1, a=[True, None])), b'{"a":[true,null],"b":1}')
        for bad in (float("nan"), float("inf"), {1}):
            with self.assertRaises((TypeError, ValueError)):
                canonical(bad)
        with self.assertRaises(RegionError):
            loads(b'{"a":1,"a":2}')
        self.assertEqual(intervals([1, 2, 5]), [[1, 3], [5, 6]])
        self.assertEqual(list(expand([[1, 3], [5, 6]], 9)), [1, 2, 5])
        with self.assertRaises(RegionError):
            list(expand([[1, 30]], 9))
        self.assertNotEqual(digest([1]), digest(["1"]))

    def test_budget_never_exceeds_the_verifier(self):
        self.assertEqual(evidence.budget()["limits"], evidence.LIMITS)
        for k, v in evidence.LIMITS.items():
            with self.assertRaises(RegionError):
                evidence.budget(limits={k: v + 1})


if __name__ == "__main__":
    unittest.main()
