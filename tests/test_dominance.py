from pathlib import Path
import sys
import unittest
from unittest.mock import Mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
from dominance import Implications, run, synth


SIGN = (("msb", ("Z", 0)),)
LIMIT = (("ltw", 0, 1),)
PROOFS = [dict(vw=[a,b], root_w=a, width_map=[[4,a],[8,b]]) for a,b in [(4,8),(8,16)]]


class Dominance(unittest.TestCase):
    def compare(self, valid, expected, backend=None):
        backend = backend or Implications()
        best = synth.weakest(valid, (4,8), backend, 4)
        self.assertCountEqual([p for p,_ in best], expected)
        ds = [dict(_pred=pred, width_maps=[r["width_map"] for r in proofs],
                   support=dict(instances=1, occurrences=2)) for pred,proofs in valid]
        rule = dict(vw=[4,8], source_json=dict(w=4), disjuncts=ds)
        n = synth.Synthesizer(backend)._drop_dominated(rule)
        self.assertEqual(n, len(ds)-len(expected))
        self.assertEqual([d["_pred"] for d in rule["disjuncts"]], expected)
        for key, scale in (("instances",1), ("occurrences",2)):
            self.assertEqual(sum(d["support"][key] for d in rule["disjuncts"]), scale*len(ds))

    def test_training_tie(self):
        # The sign bit implies x < 8 at width 4, but permits 127 at width 8.
        self.compare([(LIMIT,PROOFS),(SIGN,PROOFS)], [SIGN])

    def test_missing_width(self):
        self.compare([((),PROOFS[:1]),(SIGN,PROOFS)], [(), SIGN])

    def test_stable_tie(self):
        self.compare([(LIMIT,PROOFS[:1]),(SIGN,PROOFS[:1])], [LIMIT])

    def test_unknown_or_incomplete(self):
        valid = [(LIMIT,PROOFS),(SIGN,PROOFS)]
        backend = Mock()
        backend.implies_batch.return_value = [None]*4
        self.compare(valid, [LIMIT,SIGN], backend)
        backend.implies_batch.return_value = [True]*3
        with self.assertRaises(ValueError):
            synth.weakest(valid, (4,8), backend, 4)

    def test_pinned(self):
        backend = Implications()
        retained = run(backend)
        self.assertEqual(sum(map(len,retained.values())), 20)
        self.assertEqual(len(backend.results), 86)
        self.assertEqual({r["status"] for r in backend.results.values()}, {"refuted"})
