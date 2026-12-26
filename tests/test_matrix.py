"""CI partition of the complete generated job list."""
import unittest


class Partition(unittest.TestCase):
    def test_all_groups(self):
        import matrix

        rows = [f"{name} {what}" for name, what in matrix.jobs()]
        corpus = "g02-test_phase211-corpus-heavy test_phase211.Corpus.test_historical_pairs"
        legalizer = "g02-test_phase211-legalizer-heavy test_phase211.Legalizer.test_workloads"
        shifted = rows.copy()
        i, j = rows.index(corpus), rows.index(legalizer)
        shifted[i], shifted[j] = shifted[j], shifted[i]

        for jobs in (rows, shifted):
            with self.subTest(corpus_index=jobs.index(corpus)):
                parts = matrix.partition(jobs)
                self.assertEqual(len(parts), 16)
                self.assertTrue(all(parts))
                self.assertEqual(parts[1], [corpus])
                actual = [line for part in parts for line in part]
                self.assertCountEqual(actual, rows)
                self.assertEqual(len({line.split()[0] for line in actual}), len(rows))

        with self.assertRaisesRegex(ValueError, "corpus"):
            matrix.partition(rows[:i] + rows[i + 1:])
        with self.assertRaisesRegex(ValueError, "corpus"):
            matrix.partition(rows + [corpus])
