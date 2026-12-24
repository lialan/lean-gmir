from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, pinned
from coverage_report import ordinary_rows
from test_worker import check_jobs, evaluate, evaluations


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = pinned(TOOL / "rules.json")["rules"]

    def test_incomplete(self):
        for key in ("disjuncts", "unselected_disjuncts", "dnf"):
            r = deepcopy(next(r for r in self.rules if r["unselected_disjuncts"]))
            proofs = r["semantic_status"]["dnf_proofs"] if key == "dnf" else r[key][0]["proofs"]
            proofs.pop()
            with self.assertRaisesRegex(ValueError, "domain mismatch"):
                list(ordinary_rows(r))

    def test_duplicate(self):
        r = deepcopy(self.rules[0])
        maps = r["disjuncts"][0]["width_maps"]
        maps.append(maps[0])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            list(ordinary_rows(r))

    def test_width_map_identity(self):
        from coverage_report import domain
        m = [[1,1],[32,8]]
        for bad in (True, 1.0):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "domain mismatch"):
                domain([m], [dict(width_map=[[1,bad],[32,8]])])
        duplicate = [m, m[::-1]]
        with self.assertRaisesRegex(ValueError, "duplicate"):
            domain(duplicate, [dict(width_map=w) for w in duplicate])
        maps = [m, [[1,1],[32,16]]]
        self.assertEqual(domain(maps, [dict(width_map=w) for w in reversed(maps)]), maps)

    def test_vacuous_widths(self):
        from coverage_report import impossible_guard, inventory
        rows = [(r,d) for r, dags in inventory() for d in dags
                if r["role"] == "disjuncts" and d and d["guard"][0] == "boundedOnes"]
        self.assertEqual(len(rows), 48)
        self.assertEqual(sum(impossible_guard(d) for _,d in rows), 24)
        jobs = []
        for _, d in rows:
            w, v = d["inputs"]
            z = "0" * (w//4)
            one = format((1 << v) - 1, "x")
            jobs.append(dict(dag=d, samples=[[[z,z,z], [one,"0"*len(one),one]]]))
        for (_,d), result in zip(rows, check_jobs(jobs), strict=True):
            row, = result["rows"]
            self.assertEqual(row["guard"], not impossible_guard(d))
            self.assertTrue(row["refines"] or not row["guard"])

    def test_mixed_dnf(self):
        rows = [x for r in self.rules for x in ordinary_rows(r)]
        self.assertEqual(sum(role == "dnf" and len(indices) > 1 for role, _, indices in rows), 2)

    def test_all_branches_required(self):
        from coverage_report import qualify
        from worker import canonical
        from catalog import carry
        d = carry()
        rows = [({}, [d]), ({}, [d, None]), ({}, [d, dict(d, guard=["defined",32,0])])]
        qualify(rows, {canonical(d): "sumAndCarry"})
        self.assertEqual([r["status"] for r,_ in rows], ["replayed","unverified","unverified"])

    def test_saved_batches(self):
        from coverage_report import qualify
        from worker import canonical, digest
        from catalog import carry
        dag = carry()
        registry = {canonical(dag): "sumAndCarry"}
        rows = [({}, [dag])]
        saved = qualify(rows, registry)
        self.assertEqual(qualify(rows, registry, saved), saved)
        for bad in ([], saved + saved):
            with self.assertRaisesRegex(ValueError, "manifest coverage"):
                qualify(rows, registry, bad)
        saved = deepcopy(saved)
        saved[0]["body"]["requests"][0]["dag"]["outputs"].pop()
        saved[0]["sha256"] = digest(saved[0]["body"])
        with self.assertRaisesRegex(ValueError, "stale or corrupt"):
            qualify(rows, registry, saved)

    def test_unmerge(self):
        from coverage_report import inventory
        from worker import call
        parts = [d for r,ds in inventory() for d in ds
                 if r["role"] == "disjuncts" and r["id"].startswith("synth_unmerge_")]
        self.assertEqual(len(parts), 13)
        certs = call("verifyBatch", [dict(dag=d) for d in parts])
        self.assertTrue(all(c["status"] == "proved" for c in certs))
        d = next(d for d in parts if d["inputs"] == [64,64] and len(d["outputs"]) == 8)
        row = [["fedcba9876543210","0000000000000000","0000000000000000"],
               ["ffffffffffffffff","0000000000000000","00000000000000ff"]]
        def check(d):
            return call("checkWitness", [dict(dag=d, witness=row)])[0]
        values = evaluate(d, row)["outputs"]
        self.assertEqual(values, [[x,x] for x in "10 32 54 76 98 ba dc fe".split()])
        short = dict(d,outputs=d["outputs"][:-1])
        self.assertEqual(check(short)["status"], "unknown")
        bad = deepcopy(d)
        bad["outputs"][7][1][2] = 6
        self.assertEqual(check(bad)["status"], "refuted")
        bad["nodes"][1][1][-1] = 7
        self.assertIn("diagnostic", check(bad))

    def test_conjunction(self):
        from coverage_report import inventory
        from worker import call
        d = next(d for r,ds in inventory() for d in ds
                 if r["id"] == "synth_and_8aedd82f" and d["inputs"][0] == 8)
        def row(*xs):
            return [[f"{x:02x}",f"{255-x:02x}",f"{x:02x}"] for x in xs]
        rows = [row(1,7,3), row(1,1,3), row(4,7,3)]
        self.assertEqual([x["guard"] for x in evaluations(d, rows)],
                         [True,False,False])
        self.assertEqual(call("verifyBatch",[dict(dag=d)])[0]["status"], "proved")
        # x ⊆ z ⊆ y. Each negative control violates only the removed inclusion.
        for g in d["guard"][1:]:
            witness = {(2,1):row(4,7,3), (0,2):row(1,1,3)}[tuple(g[2:4])]
            weaker = dict(dag=dict(d,guard=g), witness=witness)
            result, = call("checkWitness",[weaker])
            self.assertEqual((result["status"], result["witness"]), ("refuted", witness))

    def test_candidate_prover_change(self):
        from tempfile import TemporaryDirectory
        from unittest.mock import patch
        import candidates
        from catalog import carry
        from worker import canonical
        dag = carry()
        with TemporaryDirectory() as tmp, patch.object(candidates, "OUT", Path(tmp)), \
                patch.object(candidates, "checked_registry", return_value={canonical(dag):"sumAndCarry"}), \
                patch.object(candidates, "inventory", return_value=[
                    (dict(role="candidate"),[dag]) for _ in range(318)]), \
                patch.object(candidates, "prove", return_value=[]), \
                patch.object(candidates, "proof_identity", side_effect=[{"prover":"a"},{"prover":"b"}]):
            with self.assertRaisesRegex(ValueError, "changed during candidate replay"):
                candidates.report()
            self.assertFalse((Path(tmp)/"candidate-proofs.json").exists())

    def test_candidate_proofs(self):
        import subprocess
        from candidates import prove, check
        from coverage_report import inventory
        d = next(d for r,ds in inventory() for d in ds if r["id"]=="joint_1076034d2d")
        proof, = prove([d])
        self.assertEqual(proof["tier"], "kernel")
        for changed in (dict(proof, tier="native"), dict(proof, axioms=["sorryAx"]),
                        dict(proof, axioms=["_private.integration.Batch.0._native.bv_decide.ax_1"]),
                        dict(proof, index=1), dict(proof, dag={})):
            with self.assertRaises(ValueError):
                check([d], [changed])
        corrupted = deepcopy(d)
        corrupted["nodes"][2][2][0][2] = "00000000"
        with self.assertRaises(subprocess.CalledProcessError):
            prove([corrupted])
        from archive_replay import select
        self.assertEqual(select([corrupted,d]), [d])
        with self.assertRaises(ValueError):
            check([d], [dict(index=True,diagnostic="inconclusive")], probe=True)

    def test_historical_scalar_identities(self):
        from archive import snapshot
        from archive_replay import select
        from candidates import prove
        from catalog import joint
        rules = {r["id"]: r for r in snapshot()[0]}
        jobs = [joint(rules[name], widths) for name, widths in [
            ("joint_d7594434b5", {32:32}),
            ("joint_869315f15c", {16:16,32:32}),
            ("joint_13b6c85a43", {64:64}),
            ("joint_1ebd94fb92", {1:1,32:32}),
            ("joint_019f6583ba", {16:16,32:32}),
            ("joint_3e25c8df5f", {32:32}),
            ("joint_7e4890a463", {64:64}),
            ("joint_4bd95cebb8", {1:1,32:32}),
            ("joint_273440011a", {1:1,32:32}),
            ("joint_43a48f82e2", {1:1,32:32}),
        ]]
        wrong_mask, wrong_sum = deepcopy(jobs[1:3])
        wrong_mask["nodes"][2][2][1][2] = "8001"
        wrong_sum["nodes"][4][0] = "G_SUB"
        wrong_cmp = deepcopy(jobs[7])
        wrong_cmp["nodes"][-1][0] = "G_ICMP:uge"
        self.assertEqual(select([*jobs, wrong_mask, wrong_sum, wrong_cmp]), jobs)
        self.assertEqual([p["dag"] for p in prove(jobs)], jobs)

    def test_low_bit_rewrites(self):
        from archive import snapshot
        from archive_replay import select
        from candidates import prove
        from catalog import joint
        rules = {r["id"]: r for r in snapshot()[0]}
        jobs = []
        for suffix in ("1b3ed6d57d", "38d62ce141", "4ecbdb23ba", "c1ae5ba3b4",
                       "ff0bd07a85", "427c851d1b", "6b34329c1d", "99c2ef10c5",
                       "25123b4988", "ac2a4b1e2b", "327cdaba77", "64194e8c68",
                       "76cb481cf1", "9eb30683cf", "b45f7ea6b3", "a24732f83d",
                       "e18f32f4d8"):
            rule = rules["joint_" + suffix]
            jobs.extend(joint(rule, dict(m)) for m in rule["plan"]["guards"]["width_maps"])
        self.assertEqual(len(jobs), 23)
        # The low-bit simplifier must leave the existing proofs for masked
        # additions, shifted addends, truncated shifts and wider masks intact.
        jobs.extend(joint(rules[name], widths) for name, widths in [
            ("joint_6ccd2a9ecb", {8:64}),
            ("joint_8f36d5715a", {1:1,32:32}),
            ("joint_0aa830797e", {16:16,64:64}),
            ("joint_52cab6a3cd", {16:16,32:32}),
        ])
        mask, count, addend = deepcopy([jobs[0], jobs[0], jobs[9]])
        # At x = 1 the wrong mask keeps the low bit clear, while the
        # excessive shift makes the target poison. Zero inputs expose ADD 2.
        mask["nodes"][3][2][1][2] = "02"
        count["nodes"][4][2][1][2] = "05"
        addend["nodes"][3][2][0][2] = "00000002"
        self.assertEqual(select([*jobs, mask, count, addend]), jobs)
        self.assertEqual([p["dag"] for p in prove(jobs)], jobs)

    def test_disjoint_operands(self):
        from archive import snapshot
        from archive_replay import select
        from candidates import prove
        from catalog import joint
        rules = {r["id"]: r for r in snapshot()[0]}
        jobs = []
        for suffix in ("3cc10c93a2", "ba39b57777", "b0bfe3bf5e", "92cd3fef6a",
                       "0ee1df9521", "926ca7dc9a", "4d2b5e1806", "62cdd79524",
                       "28e47e0e8c", "6037bd31d3"):
            rule = rules["joint_" + suffix]
            jobs.extend(joint(rule, dict(m)) for m in rule["plan"]["guards"]["width_maps"])
        self.assertEqual(len(jobs), 10)
        overlap, short = deepcopy([jobs[0], jobs[3]])
        # Overlap bit 0 for XOR, and bit 7 for ADD.
        overlap["nodes"][1][2][1][2] = "ffff0001"
        short["nodes"][1][2][1][2] = "00000007"
        self.assertEqual(select([*jobs, overlap, short]), jobs)
        self.assertEqual([p["dag"] for p in prove(jobs)], jobs)

    def test_self_shift_counts(self):
        from archive import snapshot
        from archive_replay import select
        from candidates import prove
        from catalog import joint
        ids = {"joint_" + suffix for suffix in
               ("38836f69da", "dc8167e9b9", "051b07410b", "784395e1aa", "c1731f4b08")}
        jobs = [joint(rule, dict(m)) for rule in snapshot()[0] if rule["id"] in ids
                for m in rule["plan"]["guards"]["width_maps"]]
        self.assertEqual(len(jobs), 17)
        # At x = 1 the source is defined, but sign extending bit 0 makes
        # the target shift count all ones.
        bad = deepcopy(next(d for d in jobs if d["nodes"][-2][0] == "G_SEXT_INREG:8"))
        bad["nodes"][-2][0] = "G_SEXT_INREG:1"
        self.assertEqual(select([*jobs, bad]), jobs)
        self.assertEqual([p["dag"] for p in prove(jobs)], jobs)

    def test_shift_masks(self):
        from archive import snapshot
        from archive_replay import select
        from candidates import prove
        from catalog import joint
        rules = {r["id"]: r for r in snapshot()[0]}
        jobs = [joint(rules["joint_" + suffix], {32:w})
                for suffix in ("7f2ff8588d","ef0b567165","5165954019","b03e2e0d5c","9004b00237")
                for w in (8,16,32,64)]
        wrong_bit, wrong_mask, wrong_count = deepcopy([jobs[8], jobs[12], jobs[16]])
        wrong_bit["nodes"][0][2][0][2] = "02"
        wrong_mask["nodes"][2][2][0][2] = "fe"
        wrong_count["nodes"][2][2][1] = ["in",0,8]
        self.assertEqual(select([*jobs, wrong_bit, wrong_mask, wrong_count]), jobs)
        self.assertEqual([p["dag"] for p in prove(jobs)], jobs)

    def test_candidate_survives_inconclusive_probe(self):
        from archive import snapshot
        from archive_replay import reconstruct
        from catalog import joint
        from worker import canonical
        from unittest.mock import patch
        rule = next(r for r in snapshot()[0] if r["id"] == "joint_d413e46f69")
        dag = joint(rule, {16:16,32:32})
        other = dict(dag, outputs=[list(reversed(dag["outputs"][0]))])
        with patch("archive_replay.select", return_value=[]) as probe:
            proof, = reconstruct([other, dag], {canonical(dag)})
            probe.assert_called_once_with([other])
        self.assertEqual(proof["dag"], dag)
        self.assertEqual(proof["tier"], "kernel")

    def test_archive_resume_retries_unknowns(self):
        import archive_replay
        from tempfile import TemporaryDirectory
        from unittest.mock import patch
        from worker import canonical
        dag = dict(inputs=[8], guard=["true"], nodes=[], outputs=[[["in",0,8],["in",0,8]]])
        other = dict(dag, guard=["zero",8,0])
        proof = dict(index=0, dag=dag, axioms=[], tier="kernel")
        initial = dict(prover="batch")
        with TemporaryDirectory() as tmp, patch.object(archive_replay, "OUT", Path(tmp)), \
                patch("candidates.proof_identity", return_value=initial), \
                patch("candidates.prove_chunk", return_value=[proof]) as prove, \
                patch("archive_replay.select", return_value=[]) as probe:
            for calls in (2, 3):
                self.assertEqual(archive_replay.reconstruct(
                    [dag, other], {canonical(dag)}, initial), [proof])
                self.assertEqual(prove.call_count, calls)
                probe.assert_called_with([other])
            self.assertEqual(probe.call_count, 2)
            prove.side_effect = FileNotFoundError
            with self.assertRaises(FileNotFoundError):
                archive_replay.reconstruct([dag, other], {canonical(dag)}, initial)

    def test_recheck_reconstructs_previous_successes(self):
        import archive_replay
        from tempfile import TemporaryDirectory
        from unittest.mock import patch
        from worker import canonical
        dag = dict(inputs=[8], guard=["true"], nodes=[], outputs=[[["in",0,8],["in",0,8]]])
        with TemporaryDirectory() as tmp, patch.object(archive_replay, "OUT", Path(tmp)), \
                patch.object(archive_replay, "checked_registry", return_value={}), \
                patch.object(archive_replay, "inventory", return_value=[]), \
                patch("archive.joint", return_value=dag), \
                patch.object(archive_replay, "joint", return_value=dag), \
                patch.object(archive_replay, "select", side_effect=[[dag], []]) as probe:
            saved = archive_replay.run()
            self.assertEqual(saved["proofs"][0]["dag"], dag)
            self.assertEqual(saved["counts"], {"kernel": 2366})
            self.assertEqual(archive_replay.run(recheck=True), saved)
            probe.assert_called_once_with([dag])
            saved["proofs"][0]["axioms"] = ["sorryAx"]
            (Path(tmp)/"archive-proofs.json").write_bytes(canonical(saved))
            with self.assertRaisesRegex(ValueError, "changed historical evidence"):
                archive_replay.run(recheck=True)

            # Even on a fresh run, published successes bypass the probe.
            # Only their statements are reused, never their axiom reports.
            baseline = Path(tmp)/"baseline.json"
            baseline.write_bytes(canonical(saved))
            with patch.object(archive_replay, "BASELINE", baseline):
                fresh = archive_replay.run()
            probe.assert_called_once_with([dag])
            self.assertEqual(fresh["counts"], {"kernel": 2366})
            self.assertNotIn("sorryAx", fresh["proofs"][0]["axioms"])

    def test_archive_recheck(self):
        from tempfile import TemporaryDirectory
        from unittest.mock import patch
        import archive_replay
        from worker import load, canonical
        # Exercise the real pinned mapping and missing-file inventory while
        # leaving all scalar proofs inconclusive.
        with TemporaryDirectory() as tmp, patch.object(archive_replay, "OUT", Path(tmp)), \
                patch.object(archive_replay, "checked_registry", return_value={}), \
                patch.object(archive_replay, "reconstruct", return_value=[]):
            path = Path(tmp)/"archive-proofs.json"
            archive_replay.run()
            archive_replay.run(recheck=True)
            report = load(path)
            retained = [r for r in report["obligations"] if "retainedOutput" in r]
            self.assertEqual([r["retainedOutput"] for r in retained], [0, 0])
            self.assertEqual(retained[0]["statement"], retained[1]["statement"])
            self.assertEqual(report["counts"], {"unproved": 2366})
            report["obligations"][0]["coverage"] = "kernel"
            changed = canonical(report)
            path.write_bytes(changed)
            with self.assertRaisesRegex(ValueError, "changed historical evidence"):
                archive_replay.run(recheck=True)
            self.assertEqual(path.read_bytes(), changed)

    def test_joint_defined_inputs(self):
        from archive import snapshot
        from catalog import joint
        rules, _ = snapshot()
        r = next(r for r in rules if r["id"] == "joint_4fad9a340e")
        widths = dict(r["proofs"][0]["width_map"])
        self.assertEqual(joint(r, widths)["guard"],
                         ["and", ["defined",1,0], ["and", ["defined",1,1], ["defined",1,2]]])
        guards = r["candidate"]["required_guards"]
        guards["defined"].extend(guards["distinct"])
        guards["distinct"] = []
        self.assertEqual(joint(r, widths)["guard"],
                         ["and", ["defined",1,0], ["and", ["defined",1,1],
                          ["and", ["defined",1,2], ["defined",1,3]]]])

    def test_source_flags(self):
        from archive import snapshot
        from catalog import joint
        rules, _ = snapshot()
        r = next(r for r in rules if r["id"] == "joint_0ee1df9521")
        widths = dict(r["proofs"][0]["width_map"])
        plain = deepcopy(r)
        plain["source"]["instrs"][1]["flags"] = []
        dag = joint(r, widths)
        self.assertIsNotNone(dag)
        self.assertEqual(dag, joint(plain, widths))
        for action in ("keep", "relax"):
            bad = deepcopy(r)
            bad["plan"]["matched_instructions"][1]["action"] = action
            self.assertIsNone(joint(bad, widths))
        bad = deepcopy(r)
        bad["source"]["instrs"][1]["flags"] = ["nsw"]
        self.assertIsNone(joint(bad, widths))
        bad = deepcopy(r)
        bad["candidate"]["new_instruction_dag"][0]["flags"] = ["disjoint"]
        self.assertIsNone(joint(bad, widths))
        for field in ("relax_flags", "reused_source_instructions"):
            bad = deepcopy(r)
            bad["candidate"][field].append(1)
            self.assertIsNone(joint(bad, widths))
        # The target could read a flagged result even with empty reuse lists.
        bad = deepcopy(r)
        bad["candidate"]["new_instruction_dag"][0]["args"][0] = ["n",1,0]
        self.assertIsNone(joint(bad, widths))
        # Or it could return an unflagged user of that result.
        bad = deepcopy(r)
        bad["source"]["instrs"].append(dict(op="G_NOT", args=[["n",1,0]], ws=[32]))
        bad["plan"]["matched_instructions"].append(dict(node=2,action="erase"))
        bad["plan"]["erase_candidates"].append(2)
        bad["candidate"]["output_mapping"][0]["value"] = ["n",2,0]
        self.assertIsNone(joint(bad, widths))

    def test_retained_freeze(self):
        from archive import snapshot, shared_statement
        from candidates import prove
        from worker import call
        rules, _ = snapshot()
        frozen = [r for r in rules if any(n["op"] == "G_FREEZE" for n in r["source"]["instrs"])]
        self.assertEqual(len(frozen), 2)
        for r in frozen:
            d = shared_statement(r, {1:1})
            self.assertEqual(d["outputs"][0], [["in",0,1], ["in",0,1]])
            self.assertEqual(d["nodes"][0], ["G_OR",[1],[["in",1,1],["in",0,1]]])
            proof, = prove([d])
            self.assertEqual(proof["tier"], "kernel")
            bad = deepcopy(r)
            bad["candidate"]["output_mapping"][0]["value"] = ["in",0]
            with self.assertRaises(ValueError):
                shared_statement(bad, {1:1})
            bad = deepcopy(r)
            bad["source"]["instrs"][0]["flags"] = ["disjoint"]
            self.assertIsNone(shared_statement(bad, {1:1}))
            # Give the second observation a different choice at the same site.
            d["inputs"].append(1)
            d["nodes"].insert(2, ["G_OR",[1],[["in",1,1],["in",2,1]]])
            d["nodes"][3][2][1] = ["n",2,0]
            d["outputs"][1][1] = ["n",3,0]
            job = dict(dag=d, witness=[["0","0","0"],["0","0","0"],["1","0","0"]])
            self.assertEqual(call("checkWitness",[job])[0]["status"], "refuted")

    def test_historical_dags(self):
        from archive import snapshot
        from catalog import joint
        from worker import call
        rules, _ = snapshot()
        jobs = []
        for r in rules:
            for m in r["plan"]["guards"]["width_maps"]:
                d = joint(r, dict(m))
                if any(n["op"] == "G_FREEZE" for n in r["source"]["instrs"]):
                    self.assertIsNone(d)
                if d:
                    jobs.append(dict(dag=d))
        self.assertEqual(len(jobs), 2364)
        self.assertTrue(any(j["dag"]["guard"][0] == "and" for j in jobs))
        for i in range(0,len(jobs),64):
            batch = jobs[i:i+64]
            self.assertEqual(call("validate",batch), [dict(status="valid")] * len(batch))

    def test_witness_miss(self):
        from coverage_report import qualify
        from catalog import carry
        d = carry()
        g = ["and",["ones",32,0],["ones",32,1]]
        # Missing a registered theorem says nothing about feasibility.
        item = {}
        qualify([(item, [dict(d,guard=g)])], {})
        self.assertEqual(item, {"status":"unverified"})
