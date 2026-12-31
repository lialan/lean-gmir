"""The protocol and the methods of the Lean worker, and the functions that the other tests use to send a request to it.

The C++ driver uses the methods `eval`, `validate` and `proofChoice`.
"""
import json
from pathlib import Path
import struct
import subprocess
import unittest

if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin/gmir"
HEADER = dict(protocol=2, llvm="37a1706d0eac1774701a0a44d9fb4fa542f56fde", profile="pure-stable-scalar-v1")

# The numbers 0, 1, 127, 128 and 255 (or -128 and -1), and the least number with the sign bit for a wider operand, in the IEEE
# formats: (opcode, bits of the integer, bits of the result), then operand: result.
CONVERSIONS = {
    ("G_SITOFP", 8, 16): {"00": "0000", "01": "3c00", "7f": "57f0", "80": "d800", "ff": "bc00"},
    ("G_SITOFP", 8, 32): {"00": "00000000", "01": "3f800000", "7f": "42fe0000", "80": "c3000000", "ff": "bf800000"},
    ("G_SITOFP", 8, 64): {"00": "0000000000000000", "01": "3ff0000000000000", "7f": "405fc00000000000", "80": "c060000000000000", "ff": "bff0000000000000"},
    ("G_SITOFP", 16, 32): {"8000": "c7000000"},
    ("G_SITOFP", 16, 64): {"8000": "c0e0000000000000"},
    ("G_SITOFP", 32, 64): {"80000000": "c1e0000000000000"},
    ("G_UITOFP", 8, 16): {"00": "0000", "01": "3c00", "7f": "57f0", "80": "5800", "ff": "5bf8"},
    ("G_UITOFP", 8, 32): {"00": "00000000", "01": "3f800000", "7f": "42fe0000", "80": "43000000", "ff": "437f0000"},
    ("G_UITOFP", 8, 64): {"00": "0000000000000000", "01": "3ff0000000000000", "7f": "405fc00000000000", "80": "4060000000000000", "ff": "406fe00000000000"},
    ("G_UITOFP", 16, 32): {"8000": "47000000"},
    ("G_UITOFP", 16, 64): {"8000": "40e0000000000000"},
    ("G_UITOFP", 32, 64): {"80000000": "41e0000000000000"}}


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def xor(w=8):
    x, y = ["in", 0, w], ["in", 1, w]
    return dict(dag=dict(inputs=[w,w], guard=["zero",w,1],
                         nodes=[["G_XOR",[w],[x,y]]], outputs=[[["n",0,0],x]]))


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


def exchange(requests, binary=BIN):
    """Send each (method, items) as one frame, and read one reply for each. The replies are not checked."""
    data = b""
    for method, items in requests:
        if method == "eval":
            items = [dict(x, purpose="user-eval") for x in items]
        body = canonical(dict(HEADER, method=method, items=items))
        data += struct.pack(">I", len(body)) + body
    raw = subprocess.run([binary], input=data, stdout=subprocess.PIPE, timeout=15, check=True).stdout
    results = []
    while raw:
        n, = struct.unpack_from(">I", raw)
        results.append(json.loads(raw[4:4 + n]))
        raw = raw[4 + n:]
    for (method, items), reply in zip(requests, results, strict=True):
        if method != "capabilities" and (type(reply) is not list or len(reply) != len(items)):
            raise ValueError(f"no reply for each item: {reply}")
    return results


def call(method, items):
    return exchange([(method, items)])[0]


def evaluate(dag, row):
    return call("eval", [dict(dag=dag, inputs=row)])[0]


def evaluations(dag, assignments):
    return [reply for i in range(0, len(assignments), 128)
            for reply in call("eval", [dict(dag=dag, inputs=row) for row in assignments[i:i+128]])]


class Protocol(unittest.TestCase):
    @real_library_check
    def test_catalog(self):
        dags = call("capabilities", [])["checked"]
        self.assertEqual(len(set(map(canonical, dags))), len(dags))
        items = [dict(dag=d) for d in dags]
        for i in range(0, len(items), 64):
            batch = items[i:i+64]
            certs = call("verifyBatch", batch)
            self.assertEqual({c["status"] for c in certs}, {"proved"})
            self.assertEqual(call("replay", [dict(x, certificate=c) for x, c in zip(batch, certs, strict=True)]),
                             [dict(status="replay_accepted", checked=c) for c in certs])

    def test_proof_choice(self):
        dags = call("capabilities", [])["checked"]
        for i in range(0, len(dags), 64):
            rules = dags[i:i+64]
            kinds = call("wordSymKind", rules)
            self.assertEqual(call("proofChoice", rules),
                             [kind if kind is not None else i + j for j, kind in enumerate(kinds)])

        miss, invalid = call("proofChoice", [xor(24)["dag"], {}])
        self.assertIsNone(miss)
        self.assertEqual(invalid["diagnostic"], "malformed")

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
        cert, = call("checkWitness", [job])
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
            # The sign bit distinguishes the two decoder paths.
            expected = CONVERSIONS[op, v, w]
            bindings = [[[x, "0"*(v//4), "0"*(v//4)]] for x in expected]
            rows = evaluations(d, bindings)
            self.assertEqual([row["outputs"] for row in rows], [[[y]*2] for y in expected.values()])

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
        cert, = call("verifyBatch", [xor()])
        self.assertEqual(call("replay", [dict(xor(), certificate=cert)]), [dict(status="replay_accepted", checked=cert)])
        replies = call("replay", [dict(xor(16), certificate=cert), dict(xor(), certificate=dict(cert, lemma="andSub"))])
        self.assertTrue(all("diagnostic" in r for r in replies), replies)

    def test_frames(self):
        body = b'{"protocol":1,' + canonical(dict(HEADER, method="capabilities", items=[]))[1:]
        raw = subprocess.check_output([BIN], input=struct.pack(">I",len(body)) + body)
        self.assertIn(b"diagnostic", raw)
        self.assertNotEqual(subprocess.run([BIN], input=b'\xff'*4, capture_output=True).returncode, 0)


if __name__ == "__main__":
    unittest.main()
