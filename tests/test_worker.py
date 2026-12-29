from contextlib import contextmanager
from copy import deepcopy
from pathlib import Path
import struct
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import worker
from worker import BIN, HEADER, canonical, digest, issue, replay
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check
if __package__:
    from .complete_domain import complete
else:
    from complete_domain import complete


def xor(w=8):
    x, y = ["in", 0, w], ["in", 1, w]
    return dict(dag=dict(inputs=[w,w], guard=["zero",w,1],
                         nodes=[["G_XOR",[w],[x,y]]], outputs=[[["n",0,0],x]]))


@contextmanager
def explicit(inputs):
    """Isolate one literal semantic fixture from production."""
    if "region_core" not in sys.modules:
        sys.path.insert(0, str(worker.ROOT / "region-core/python"))
    from region_core import exec as execution
    data = canonical(inputs)
    source = worker._source.set(("user-eval", data))
    entry = execution._entry.set(data)
    try:
        yield
    finally:
        execution._entry.reset(entry)
        worker._source.reset(source)


def check_jobs(jobs):
    """Decode generic.operation fixtures as separate protocol 2 assignments."""
    replies = []
    for job in jobs:
        dag, assignments = job["dag"], job["samples"]
        if not assignments:
            replies.extend(call("validate", [dict(dag=dag)]))
            continue
        observations = evaluations(dag, assignments)
        replies.append(next((r for r in observations if "diagnostic" in r), dict(rows=observations)))
    return replies


def exchange(requests, **kwargs):
    """Only semantic tests have batches of independent input fixtures."""
    if all(method != "eval" for method, _ in requests):
        return worker.exchange(requests, **kwargs)
    rows = tuple(canonical(item["inputs"]) for m, items in requests if m == "eval" for item in items)
    source = worker._source.set(("user-eval", canonical([])))
    encoded = worker._encoded.set(rows)
    try:
        return worker.exchange([(m, [dict(x, purpose="user-eval") for x in items] if m == "eval" else items)
                                for m, items in requests], **kwargs)
    finally:
        worker._encoded.reset(encoded)
        worker._source.reset(source)


def call(method, items):
    return exchange([(method, items)])[0]


def evaluate(dag, row):
    return call("eval", [dict(dag=dag, inputs=row)])[0]


def evaluations(dag, assignments):
    return [reply for i in range(0, len(assignments), 128)
            for reply in call("eval", [dict(dag=dag, inputs=row) for row in assignments[i:i+128]])]


class Protocol(unittest.TestCase):
    def test_catalog(self):
        dags = call("capabilities", [])["checked"]
        self.assertEqual(len(set(map(digest, dags))), len(dags))
        items = [dict(dag=d) for d in dags]
        certs = []
        for i in range(0, len(items), 64):
            batch = items[i:i+64]
            certs.extend(replay(batch, issue(batch)))
        self.assertTrue(all(c["status"] == "proved" for c in certs))

    def test_known_bits(self):
        job = xor()
        job["dag"]["guard"] = ["knownbits",8,1,"84","48"]
        bindings = [[["00","00","00"], y] for y in (
            ["5b","84","48"], ["5b","a4","5b"], ["5b","80","48"],
            ["5b","84","40"], ["poison","84","48"])]
        rows = evaluations(job["dag"], bindings)
        self.assertEqual([r["guard"] for r in rows], [True,True,False,False,True])
        for bad in ([8,1,"84","04"], [8,1,"84","4"], [8,2,"84","48"], [7,1,"04","48"]):
            job["dag"]["guard"] = ["knownbits", *bad]
            self.assertIn("diagnostic", call("validate", [job])[0])

    def test_weak(self):
        job = xor()
        job["dag"]["guard"] = ["required",8,1,"fe"]
        job["witness"] = [["00","00","00"],["01","fe","01"]]
        cert, = replay([job], issue([job]))
        self.assertEqual(cert["status"], "refuted")
        self.assertEqual(cert["observed"]["outputs"], [["01","00"]])
        del job["witness"]
        self.assertEqual(call("verifyBatch", [job]), [dict(status="unknown")])

    @real_library_check
    def test_replay_checks_the_recorded_witness(self):
        job = xor()
        job["dag"]["guard"] = ["required",8,1,"fe"]
        first = [["00","00","00"],["01","fe","01"]]
        second = [["02","00","00"],["01","fe","01"]]
        cert, = call("checkWitness", [dict(job, witness=second)])
        self.assertEqual(cert["status"], "refuted")
        accepted = dict(status="replay_accepted", checked=cert)
        self.assertEqual(call("replay", [dict(job, certificate=cert)]), [accepted])
        for extra in ([], [first, second]):
            self.assertIn("diagnostic", call("replay", [dict(job, samples=extra, certificate=cert)])[0])
        invalid = [
            dict(cert, witness=first),
            dict(cert, observed=dict(cert["observed"], refines=True)),
            dict(cert, dag=xor()["dag"]),
            dict(cert, extra=True),
        ]
        for y in (["00","ff","00"], ["01","00","00"], ["poison","ff","00"]):
            row = [first[0],y]
            result, = call("eval", [dict(job, inputs=row)])
            invalid.append(dict(cert, witness=row, observed=result))
        replies = call("replay", [dict(job, certificate=c) for c in invalid])
        self.assertTrue(all("diagnostic" in reply for reply in replies))

    def test_kernel_rejects_false_feedback_even_if_worker_agrees(self):
        from unittest.mock import patch
        job = xor()
        job["dag"]["guard"] = ["required",8,1,"fe"]
        job["dag"]["outputs"].append([["in",0,8],["in",0,8]])
        job["witness"] = [["00","00","00"],["01","fe","01"]]
        good = issue([job])
        replay([job], good)
        for y in (["00","ff","00"], ["01","00","00"], ["01","ff","00"],
                  ["poison","fe","00"], None):
            manifest = deepcopy(good)
            cert, = manifest["body"]["certificates"]
            if y is None:
                cert["observed"]["outputs"].reverse()
            else:
                cert["witness"][1] = y
            manifest["sha256"] = digest(manifest["body"])
            reply = dict(status="replay_accepted", checked=cert)
            with self.subTest(binding=y), patch("worker.call", return_value=[reply]):
                with self.assertRaisesRegex(ValueError, "kernel rejected"):
                    replay([job], manifest)

    def test_kernel_checks_every_reported_output(self):
        from unittest.mock import patch
        job = xor()
        job["dag"]["guard"] = ["required",8,1,"fe"]
        job["dag"]["outputs"].append([["in",0,8],["in",0,8]])
        job["witness"] = [["00","00","00"],["01","fe","01"]]
        good = issue([job])
        for i, pair in [(0,["02","00"]), (1,["01","01"]), (1,["poison","poison"])]:
            manifest = deepcopy(good)
            cert, = manifest["body"]["certificates"]
            cert["observed"]["outputs"][i] = pair
            manifest["sha256"] = digest(manifest["body"])
            reply = dict(status="replay_accepted", checked=cert)
            with self.subTest(pair=pair), patch("worker.call", return_value=[reply]):
                with self.assertRaisesRegex(ValueError, "kernel rejected"):
                    replay([job], manifest)

    def test_poison_and_masks(self):
        job = xor()
        job["inputs"] = [["ff","00","00"],["poison","ff","00"]]
        row = call("eval", [job])[0]
        self.assertEqual(row, dict(outputs=[["poison","ff"]], guard=True, refines=True))
        for bad in [["01","ff","00"],["00","ff","01"],["100","00","00"]]:
            job["inputs"][1] = bad
            self.assertIn("diagnostic", call("eval", [job])[0])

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

    def test_worker_size_limits(self):
        def chain(inputs, count):
            x = ["in", 0, 8]
            nodes = []
            for i in range(count):
                prev = ["n", i - 1, 0] if i else x
                nodes.append(["G_ADD", [8], [prev, x]])
            return dict(dag=dict(inputs=[8] * inputs, nodes=nodes, guard=["true"],
                                 outputs=[[["n", count - 1, 0], x]]))

        valid, wide, long = call("validate", [chain(16, 64), chain(17, 64), chain(16, 65)])
        self.assertEqual(valid, {"status": "valid"})
        for reply in (wide, long):
            self.assertEqual(reply, {"diagnostic": "malformed", "reason": "size"})

    def test_sext_inreg(self):
        a = ["in",0,8]
        def job(k):
            return dict(dag=dict(inputs=[8], guard=["true"],
                                 nodes=[[f"G_SEXT_INREG:{k}",[8],[a]]],
                                 outputs=[[["n",0,0],a]]))
        rows = evaluations(job(4)["dag"], [[[x,"00","00"]] for x in ("07","08","ff","poison")])
        self.assertEqual([r["outputs"][0][0] for r in rows], ["07","f8","ff","poison"])
        bad = call("validate", [job(k) for k in (0,8,9,"04","x")])
        self.assertTrue(all("diagnostic" in r for r in bad))

    def test_shift_amount_and_abs(self):
        a, b = ["in",0,8], ["in",1,16]
        dag = dict(inputs=[8,16],guard=["true"],nodes=[["G_SHL",[8],[a,b]]],
                   outputs=[[["n",0,0],a]])
        bindings = [[["01","00","00"],[format(i,"04x"),"0000","0000"]]
                   for i in (0,7,8,256)]
        rows = evaluations(dag, bindings)
        self.assertEqual([x["outputs"][0][0] for x in rows], ["01","80","poison","poison"])
        dag.update(inputs=[8],nodes=[["G_ABS",[8],[a]]])
        obs = call("eval",[dict(dag=dag,inputs=[["80","00","00"]])])
        self.assertEqual(obs[0]["outputs"], [["80","80"]])

    def test_shift_guards(self):
        x, y = ["in",0,8], ["in",1,16]
        dag = dict(inputs=[8,16], guard=["leadingZeros",8,16],
                   nodes=[[op,[8],[x,y]] for op in ("G_LSHR","G_ASHR")],
                   outputs=[[["n",0,0],["n",1,0]]])
        bindings = [[["80","00","00"],["0000","ffff","0000"]],
                   [["80","00","00"],["0001","fffe","0000"]],
                   [["00","ff","00"],["0100","feff","0000"]]]
        rows = evaluations(dag, bindings)
        self.assertEqual([r["guard"] for r in rows], [True,False,False])
        self.assertEqual([r["refines"] for r in rows], [True,False,True])
        dag["guard"] = ["signZero",16]
        self.assertIn("diagnostic", call("verifyBatch",[dict(dag=dag)])[0])

    def test_unsigned_minmax(self):
        x, y = ["in",0,8], ["in",1,8]
        d = dict(inputs=[8,8],guard=["true"],
                 nodes=[[op,[8],[x,y]] for op in ("G_UMIN","G_UMAX")],
                 outputs=[[["n",0,0],["n",1,0]]])
        rows = [[[a,"00","00"],[b,"00","00"]] for a,b in
                [("ff","01"),("80","7f"),("00","00"),("poison","01")]]
        result = evaluations(d, rows)
        self.assertEqual([r["outputs"][0] for r in result],
                         [["01","ff"],["7f","80"],["00","00"],["poison","poison"]])

    def test_float_conversions(self):
        dags = [d for d in call("capabilities", [])["checked"]
                if d["guard"] == ["true"] and any(n[0] in ("G_SITOFP","G_UITOFP") for n in d["nodes"])]
        self.assertEqual(len(dags), 12)
        for d in dags:
            v, = d["inputs"]
            op, (w,), _ = d["nodes"][-1]
            fmt = {16:">e",32:">f",64:">d"}[w]
            # All i8 operands have an exact representation. For wider
            # operands the sign bit distinguishes the two decoder paths.
            values = [x for x, in complete((8,), poison=False)] if v == 8 else [1 << (v - 1)]
            bindings = [[[format(x, f"0{v//4}x"), "0"*(v//4), "0"*(v//4)]] for x in values]
            rows = evaluations(d, bindings)
            for x, row in zip(values, rows, strict=True):
                if op == "G_SITOFP" and x >= 1 << (v-1):
                    x -= 1 << v
                self.assertEqual(row["outputs"], [[struct.pack(fmt,x).hex()]*2])

    def test_round_trips(self):
        dags = [d for d in call("capabilities", [])["checked"]
                if d["guard"][0] in ("integral32", "fits32")]
        self.assertEqual(len(dags), 4)
        for d in dags:
            fp = d["guard"] == ["integral32"]
            xs = (["00000000","80000000","00000001","bf800000","3fc00000",
                   "4f000000","7f800000","7fa00001","7fc00001"] if fp else
                  ["01000000","01000001","01000002","80000000","00000001"])
            bindings = [[[x,format(int(x,16)^0xffffffff,"08x"),x]] for x in xs]
            bindings.append([["poison","00000000","00000000"]])
            rows = evaluations(d, bindings)
            self.assertTrue(all(r["refines"] or not r["guard"] for r in rows))
            self.assertEqual(rows[-1]["outputs"], [["poison","poison"]])
            self.assertFalse(rows[1]["refines"])
            self.assertFalse(rows[1]["guard"])
            if fp:
                self.assertEqual([r["guard"] for r in rows[:-1]],
                                 [True,False,False,True,False,True,False,False,False])
                signed = d["nodes"][0][0] == "G_FPTOSI"
                self.assertEqual(rows[3]["outputs"][0][0], "bf800000" if signed else "poison")
                self.assertEqual(rows[5]["outputs"][0][0], "poison" if signed else "4f000000")
                for r in rows[6:9]:
                    self.assertEqual(r["outputs"][0][0], "poison")
            else:
                self.assertEqual([r["guard"] for r in rows[:-1]], [True,False,True,True,True])

    def test_rounding(self):
        a = ["in",0,32]
        dag = dict(inputs=[32],guard=["true"],nodes=[["G_SITOFP",[16],[a]]],
                   outputs=[[["n",0,0],["lit",16,"0000"]]])
        xs = [2049,2051,65504,65519,65520,-65520]
        bindings = [[[format(x % (1<<32),"08x"), "00000000","00000000"]] for x in xs]
        rows = evaluations(dag, bindings)
        self.assertEqual([r["outputs"][0][0] for r in rows],
                         ["6800","6802","7bff","7bff","7c00","fc00"])

    @real_library_check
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

    def test_revision(self):
        from unittest.mock import patch
        from worker import toolchain
        version = toolchain()
        for wrong in (version.replace("4.37.0,", "4.37.0-rc1,"), version.replace("commit ", "commit 0")):
            with patch("worker.subprocess.check_output", return_value=wrong):
                with self.assertRaisesRegex(ValueError, "Lean revision"):
                    toolchain()

    def test_evaluation_response(self):
        from unittest.mock import patch
        job = xor(3)
        job["inputs"] = [["1","0","0"],["0","7","0"]]
        row = dict(guard=True, refines=True, outputs=[["1","1"]])

        def evaluate(reply):
            body = canonical([reply])
            frame = struct.pack(">I",len(body)) + body
            with patch("worker.subprocess.run", return_value=subprocess.CompletedProcess([],0,frame)):
                return call("eval",[job])

        self.assertEqual(evaluate(row), [row])
        for bad in (dict(rows=[]), dict(rows=[row,row]), dict(rows=[row], diagnostic="malformed"),
                    dict(row, guard=1), dict(row, refines=1),
                      dict(row, refines=False), dict(row, outputs=[]), dict(row, outputs=["11"]),
                      dict(row, outputs=[["1","poison"]]), dict(row, outputs=[["8","8"]]),
                      dict(row, outputs=[["01","01"]]), dict(row, outputs=[["x","x"]])):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                evaluate(bad)

    def test_frames(self):
        body = b'{"protocol":1,' + canonical(dict(HEADER, method="capabilities", items=[]))[1:]
        raw = subprocess.check_output([BIN], input=struct.pack(">I",len(body)) + body)
        self.assertIn(b"diagnostic", raw)
        self.assertNotEqual(subprocess.run([BIN], input=b'\xff'*4, capture_output=True).returncode, 0)
        with self.assertRaises(ValueError):
            exchange([("verifyBatch", [xor()])], binary="true")
        with self.assertRaises(subprocess.TimeoutExpired):
            exchange([("verifyBatch", [xor()])], timeout=0)


if __name__ == "__main__":
    unittest.main()
