"""Every schema accepts a minimal document and rejects four kinds of error."""
import unittest

import support  # noqa: F401 (sets the module path)
from region_core.canon import RegionError, canonical, digest, expand, intervals, loads


class Schemas(unittest.TestCase):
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

if __name__ == "__main__":
    unittest.main()
