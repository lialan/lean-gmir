from copy import deepcopy
from pathlib import Path
import struct
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from worker import BIN, HEADER, call, canonical, digest, exchange, issue, replay


def xor(w=8):
    x, y = ["in", 0, w], ["in", 1, w]
    return dict(dag=dict(inputs=[w,w], guard=["zero",w,1],
                         nodes=[["G_XOR",[w],[x,y]]], outputs=[[["n",0,0],x]]), samples=[])


class Protocol(unittest.TestCase):
    def test_catalog(self):
        dags = call("capabilities", [])["checked"]
        self.assertEqual(len(set(map(digest, dags))), len(dags))
        items = [dict(dag=d, samples=[]) for d in dags]
        certs = []
        for i in range(0, len(items), 64):
            batch = items[i:i+64]
            certs.extend(replay(batch, issue(batch)))
        self.assertTrue(all(c["status"] == "proved" for c in certs))

    def test_weak(self):
        job = xor()
        job["dag"]["guard"] = ["required",8,1,"fe"]
        job["samples"] = [[["00","00","00"],["01","fe","01"]]]
        cert, = replay([job], issue([job]))
        self.assertEqual(cert["status"], "refuted")
        self.assertEqual(cert["observed"]["outputs"], [["01","00"]])
        job["samples"] = []
        self.assertEqual(call("verifyBatch", [job]), [dict(status="unknown")])

    def test_poison_and_masks(self):
        job = xor()
        job["samples"] = [[["ff","00","00"],["poison","ff","00"]]]
        row = call("evalBatch", [job])[0]["rows"][0]
        self.assertEqual(row, dict(outputs=[["poison","ff"]], guard=True, refines=True))
        for bad in [["01","ff","00"],["00","ff","01"],["100","00","00"]]:
            job["samples"][0][1] = bad
            self.assertIn("diagnostic", call("evalBatch", [job])[0])

    def test_malformed(self):
        jobs = [xor() for _ in range(6)]
        jobs[0]["dag"]["nodes"][0][2][0] = ["n",0,0]
        jobs[1]["dag"]["outputs"][0][0][2] = 1
        jobs[2]["dag"]["flags"] = ["nsw"]
        jobs[3]["dag"]["inputs"][0] = 16
        jobs[4]["dag"]["nodes"][0][0] = "G_LOAD"
        jobs[5]["dag"]["outputs"] = []
        self.assertTrue(all("diagnostic" in r for r in call("verifyBatch", jobs)))
        self.assertEqual(call("verifyBatch", [xor(24)])[0]["status"], "unknown")

    def test_shift_amount_and_abs(self):
        a, b = ["in",0,8], ["in",1,16]
        dag = dict(inputs=[8,16],guard=["true"],nodes=[["G_SHL",[8],[a,b]]],
                   outputs=[[["n",0,0],a]])
        samples = [[["01","00","00"],[format(i,"04x"),"0000","0000"]]
                   for i in (0,7,8,256)]
        rows = call("evalBatch",[dict(dag=dag,samples=samples)])[0]["rows"]
        self.assertEqual([x["outputs"][0][0] for x in rows], ["01","80","poison","poison"])
        dag.update(inputs=[8],nodes=[["G_ABS",[8],[a]]])
        obs = call("evalBatch",[dict(dag=dag,samples=[[["80","00","00"]]])])
        self.assertEqual(obs[0]["rows"][0]["outputs"], [["80","80"]])

    def test_tamper(self):
        jobs = [xor()]
        clean = issue(jobs)
        with self.assertRaises(ValueError):
            replay([xor(16)], clean)
        for key in ["checker", "certificates"]:
            manifest = deepcopy(clean)
            body = manifest["body"]
            if key == "checker":
                body[key]["lean"] += "!"
            else:
                body[key][0]["lemma"] = "andSub"
            manifest["sha256"] = digest(body)
            with self.assertRaises(ValueError):
                replay(jobs, manifest)

    def test_frames(self):
        body = b'{"protocol":1,' + canonical(dict(HEADER, method="capabilities", items=[]))[1:]
        raw = subprocess.check_output([BIN], input=struct.pack(">I",len(body)) + body)
        self.assertIn(b"diagnostic", raw)
        self.assertNotEqual(subprocess.run([BIN], input=b'\xff'*4, capture_output=True).returncode, 0)
        with self.assertRaises(ValueError):
            exchange([("verifyBatch", [xor()])], binary="/bin/true")
        with self.assertRaises(subprocess.TimeoutExpired):
            exchange([("verifyBatch", [xor()])], timeout=0)


if __name__ == "__main__":
    unittest.main()
