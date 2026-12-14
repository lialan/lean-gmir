from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"integration"))
from history import run
from worker import call, canonical


class History(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.db = Path(directory.name)/"history.db"
        dag = call("capabilities",[])["checked"][0]
        self.job = dict(dag=dag, samples=[])
        self.registry = {canonical(dag):call("verifyBatch",[self.job])[0]["lemma"]}

    def test_race_and_resume(self):
        def execute(_):
            return run(self.db,[self.job]*2,self.registry,2)
        with ThreadPoolExecutor(max_workers=2) as pool:
            a, b = pool.map(execute,range(2))
        self.assertEqual(a[0],b[0])
        self.assertEqual(execute(0)[1], dict(logical=2,verified=0,replayed=1,hits=1))
        with patch("history.call",side_effect=TimeoutError), self.assertRaises(TimeoutError):
            execute(0)
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE registry_v1 SET payload=?", (b'{"certificate":{}}',))
        db.close()
        with self.assertRaisesRegex(ValueError,"stale"):
            execute(0)

    def test_no_partial_write(self):
        with patch("history.call",return_value=[dict(status="unknown")]), self.assertRaises(ValueError):
            run(self.db,[self.job],self.registry,1)
        with patch("history.call",side_effect=FileNotFoundError), self.assertRaises(FileNotFoundError):
            run(self.db,[self.job],self.registry,1)
        self.assertEqual(run(self.db,[self.job],self.registry,1)[1]["verified"],1)
