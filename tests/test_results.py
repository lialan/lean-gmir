from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from codegen import ARMS, CASES
from results import measurements


class Measurements(unittest.TestCase):
    def test_incomplete_or_mixed(self):
        groups = []
        for case in CASES:
            for pair in range(2):
                runs = {a:dict(arm=a,pair=pair,source="hash",seconds=0.01) for a in ARMS}
                groups.append(dict(case=case,runs=runs))
        with patch("results.check_codegen"), patch("results.file_digest",return_value="hash"):
            measurements(groups,2)
            for bad in [groups[:-1],groups[1:]+groups[1:2]]:
                with self.assertRaisesRegex(ValueError,"missing or duplicate"):
                    measurements(bad,2)
            for k,v in (("seconds",0),("arm","off"),("pair",1),("source","changed")):
                bad = deepcopy(groups)
                bad[0]["runs"]["pilot"][k] = v
                with self.assertRaisesRegex(ValueError,"identity"):
                    measurements(bad,2)
