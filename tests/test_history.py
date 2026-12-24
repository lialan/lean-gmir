from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"integration"))
from history import run
from worker import call, canonical
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


@real_library_check
class History(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.db = Path(directory.name)/"history.db"
        dag = call("capabilities",[])["checked"][0]
        self.job = dict(dag=dag)
        self.registry = {canonical(dag):call("verifyBatch",[self.job])[0]["lemma"]}

    def test_race_and_resume(self):
        def execute(_):
            return run(self.db,[self.job]*2,self.registry,2)
        with ThreadPoolExecutor(max_workers=2) as pool:
            a, b = pool.map(execute,range(2))
        self.assertEqual(a[0],b[0])
        self.assertEqual(execute(0)[1], dict(logical=2,verified=0,replayed=1,hits=1,attempts=1,timeouts=0))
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

    def test_timeout_on_resume(self):
        expected, _ = run(self.db,[self.job],self.registry,1)
        timeout = subprocess.TimeoutExpired("gmir", 15)
        with patch("history.call",side_effect=timeout), patch("history.exchange",side_effect=timeout) as slow:
            with self.assertRaises(subprocess.TimeoutExpired):
                run(self.db,[self.job],self.registry,1)
            slow.assert_called_once()
        with patch("history.call",side_effect=timeout):
            recovered, counts = run(self.db,[self.job],self.registry,1)
        self.assertEqual(recovered,expected)
        self.assertEqual((counts["attempts"],counts["timeouts"],counts["hits"]),(2,1,1))

    @real_library_check
    def test_slow_verification_requires_replay(self):
        timeout = subprocess.TimeoutExpired("gmir", 15)
        with patch("history.call",side_effect=[timeout,[dict(diagnostic="malformed")]]):
            with self.assertRaisesRegex(ValueError,"invalid cached evidence"):
                run(self.db,[self.job],self.registry,1)
        self.assertEqual(run(self.db,[self.job],self.registry,1)[1]["hits"],0)

    def test_large_batches(self):
        # Cross the worker item limit with distinct, registered statements.
        jobs = [dict(dag=d) for d in call("capabilities",[])["checked"][:128]]
        self.assertEqual(len(jobs),128)
        certs = call("verifyBatch", jobs)
        registry = {canonical(c["dag"]):c["lemma"] for c in certs}
        answers, counts = run(self.db,jobs,registry,2)
        self.assertEqual([a["status"] for a in answers], ["proved"]*len(jobs))
        self.assertEqual(counts["attempts"],4)
        self.assertEqual(counts["timeouts"],0)

    def test_mixed_cache_replays_the_witnesses(self):
        from catalog import obligations
        from history_timing import measure
        from replay import examples

        jobs = [self.job, *examples(list(obligations()))]
        result = measure(self.db.parent, jobs, self.registry, dict(minimumPairs=1, workers=2))
        for pair in result["samples"]:
            self.assertEqual(pair["empty"]["verified"], len(jobs))
            self.assertEqual(pair["verified"]["hits"], len(jobs))

    def test_benchmark_cache_state(self):
        from history_timing import measure
        policy = dict(minimumPairs=1, workers=16)
        jobs = [{"case":n} for n in range(3)]
        replies = [dict(status="refuted")]*3
        empty = dict(logical=3, hits=0, verified=3, replayed=3)
        hit = dict(empty, hits=3, verified=0)
        def fake(path, *_):
            return replies, empty if path.suffix == ".empty" else hit
        with patch("history_timing.run",side_effect=fake):
            samples = measure(self.db.parent,jobs,{},policy)["samples"]
            self.assertEqual(sorted(p["workers"] for p in samples),[1,16])
        with patch("history_timing.run",return_value=(replies,empty)):
            with self.assertRaisesRegex(ValueError,"incorrect cache state"):
                measure(self.db.parent,jobs,{},policy)
        with patch("history_timing.run",side_effect=[(replies,empty),([],hit)]):
            with self.assertRaisesRegex(ValueError,"changed replay"):
                measure(self.db.parent,jobs,{},policy)

    @real_library_check
    def test_benchmark_replay(self):
        from copy import deepcopy
        from history_timing import measure, validate
        policy = dict(minimumPairs=1, workers=16)
        jobs = [{"case":n} for n in range(3)]
        replies = [dict(status="refuted")]*3
        empty = dict(logical=3, hits=0, verified=3, replayed=3, attempts=2, timeouts=0)
        hit = dict(empty, hits=3, verified=0, attempts=1)
        with patch("history_timing.run", side_effect=[(replies,c) for c in
                   (empty,empty,hit,empty,empty,hit)]):
            data = measure(self.db.parent,jobs,{},policy)
        counts = dict(empty=empty, verified=hit)
        def check(result):
            validate(result, replies, counts, policy)
        check(data)
        for k,v in (("certificates","wrong"),("certificateBytes",1),
                    ("samples",data["samples"][1:]),("samples",data["samples"][::-1])):
            with self.assertRaises(ValueError):
                check({**data,k:v})
        for k,v in (("seconds",0),("seconds",True),("seconds",float("inf")),
                    ("attempts",2),("timeouts",1),("hits",2),("verified",False)):
            bad = deepcopy(data)
            bad["samples"][0]["verified"][k] = v
            with self.assertRaises(ValueError):
                check(bad)
        bad = deepcopy(data)
        bad["samples"][0]["order"].reverse()
        with self.assertRaises(ValueError):
            check(bad)

    def test_candidate_resume(self):
        from candidates import checkpoint
        dag = self.job["dag"]
        key = dict(prover="batch1")
        result = [dict(index=0,dag=dag,axioms=[],tier="kernel")]
        def resume():
            return checkpoint(self.db, key, [dag])
        with patch("candidates.prove_chunk", return_value=result) as prove, \
                patch("candidates.proof_identity", return_value=key):
            self.assertEqual(resume(),result)
            self.assertEqual(prove.call_count,2)
            self.assertEqual(resume(),result)
            self.assertEqual(prove.call_count,3)
            prove.side_effect = subprocess.TimeoutExpired("lean",180)
            with self.assertRaises(subprocess.TimeoutExpired):
                resume()
            prove.side_effect = None
            with sqlite3.connect(self.db) as db:
                db.execute("UPDATE candidate_v1 SET payload=?", (b'{}',))
            db.close()
            with self.assertRaisesRegex(ValueError,"changed candidate checkpoint"):
                resume()
            key["prover"] = "batch2"
            prove.reset_mock()
            self.assertEqual(resume(),result)
            self.assertEqual(prove.call_count,2)

    def test_candidate_interruption(self):
        from candidates import checkpoint
        key = dict(prover="batch1")
        first, second = call("capabilities",[])["checked"][:2]
        def result(dag):
            return [dict(index=0,dag=dag,axioms=[],tier="kernel")]
        with patch("candidates.proof_identity", return_value=key), \
                patch("candidates.prove_chunk", side_effect=[
                    result(first), result(first), result(second), FileNotFoundError,
                    result(first), result(second), result(second)]) as prove:
            checkpoint(self.db,key,[first])
            with self.assertRaises(FileNotFoundError):
                checkpoint(self.db,key,[second])
            self.assertEqual(checkpoint(self.db,key,[first]),result(first))
            self.assertEqual(checkpoint(self.db,key,[second]),result(second))
            self.assertEqual(prove.call_count,7)
