"""CI partition of the complete generated job list."""
import unittest


class Partition(unittest.TestCase):
    def test_all_groups(self):
        import matrix

        rows = [f"{name} {what}" for name, what in matrix.jobs()]
        parts = matrix.partition(rows)
        self.assertEqual(len(parts), 16)
        self.assertTrue(all(parts))
        actual = [line for part in parts for line in part]
        self.assertCountEqual(actual, rows)
        self.assertEqual(len({line.split()[0] for line in actual}), len(rows))
