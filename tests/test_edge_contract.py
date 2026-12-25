"""Phase 2.10.4. Only the raw function entry supplies defined physical live-ins."""
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import region_fixtures as fx
import legal_mir
import memory_cases
import proof
import region_edges
import region_memory
import region_program
import test_memory
import region_replay
import regions
import test_region_chunks as chunks
from region_core.canon import RegionError, digest, sha256
from region_core.store import ProofCache
from test_region_compose import diamonds, spin
from test_region_lean_binding import joined
from test_region_replay import edit, reseal
from test_regions import RETURN, gmir


def cut(flag):
    return ["bb.0:", "%0:_(i32) = COPY $vgpr0", "%3:_(i32) = G_CONSTANT i32 1", "%4:_(i32) = G_CONSTANT i32 255",
            f"%1:_(i32) = {flag}G_ADD %0, %3", "G_BR %bb.1", "bb.1:", "%2:_(i32) = G_AND %1, %4",
            "$vgpr0 = COPY %2(i32)", RETURN]


def unreachable(new):
    # bb.1 would distinguish the masks, but its guard requires x != x.
    return [s.replace("%0(i32), %2", "%0(i32), %0").replace("i32 15", "i32 14" if new else "i32 15")
            for s in diamonds(1, new)]


def inverted(pred):
    return ["bb.0:", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 0",
            f"%2:_(i1) = G_ICMP intpred({pred}), %0(i32), %1", "G_BRCOND %2(i1), %bb.1", "G_BR %bb.1",
            "bb.1:", "$vgpr0 = COPY %0(i32)", RETURN]


def examples():
    common = cut("nsw ")[:-2]
    suffix = ["$vgpr0 = COPY %5(i32)", RETURN]
    return dict(
        single=([*fx.block("%r = G_ADD %x, %x", "%r", entry=1), RETURN],
                [*fx.block("%r = G_SHL %x, #1", "%r", entry=1), RETURN], "PROVED"),
        inverted=(inverted("eq"), inverted("ne"), "PROVED"),
        diamond=(diamonds(1, False), diamonds(1, True), "PROVED"),
        loop=(spin(False, True), spin(True, True), "PROVED"),
        stores=memory_cases.build()["loop"],
        swapped=(joined(False), joined(True, swapped=True), "REFUTED"),
        overflow=(cut(""), cut("nsw "), "REFUTED"),
        boundary=([*common, "%5:_(i32) = G_CONSTANT i32 0", *suffix],
                  [*common, "%5:_(i32) = G_XOR %2, %2", *suffix], "REFUTED"),
        dead_arm=(unreachable(False), unreachable(True), "PROVED"))


class Edge(unittest.TestCase):
    def test_same_destination_with_inverted_guard(self):
        from types import SimpleNamespace

        def branch(guard):
            return SimpleNamespace(blocks=[([], ("brcond", guard, 1, [], 1, [])), ([], ("ret", "", []))])

        doc = dict(blocks=[dict(steps=[])], gamma=[0], relations=[dict(flips=[[3, 4]])])
        rows = region_edges.obligations(branch(3), branch(4), doc)
        self.assertEqual([x["targetSlot"] for x in rows[0]], [1, 0])

    @fx.real_library_check
    def test_real_cuts_and_unconnected_region_certificate(self):
        from test_region_repairs import case_of, Evidence
        from test_regions import chain

        texts = [fx.module({"f": [*lines, RETURN]}) for lines in chain(2, lambda _: 15)]
        for text in texts:
            self.assertIsNone(legal_mir.errors(fx.LLC, text))
        sizes = []
        for wide in (False, True):
            case = case_of(texts)
            if wide:
                shared = tuple(next(k for k, x in enumerate(g.instrs) if x["opKey"] == "G_XOR")
                               for g in (case.old, case.new))
                case.planner.retry([shared], case.planner.plan)
                case.assemble()
            with tempfile.TemporaryDirectory() as tmp:
                path = Evidence().save(case, Path(tmp))
                answer, = region_replay.strict(path)["manifests"]
                self.assertEqual(answer["function"]["status"], "PROVED")
                self.assertEqual(answer["function"]["theorem"], region_program.RESTRICTED)
                sizes.append(len(json.loads((path / "regions.json").read_bytes())["regions"]))
                instances = json.loads((path / "instances.json").read_bytes())["instances"]
                self.assertTrue(any(r["status"] == "PROVED" for r in instances))
                edit(path, "composition.json", lambda d: d["blocks"][0]["steps"].clear())
                reseal(path)
                with self.assertRaises(proof.Rejected):
                    region_replay.strict(path)
        self.assertGreater(sizes[0], sizes[1])

    @fx.real_library_check
    def test_same_statement_at_every_cut(self):
        """Use one shared step per block, then cut after each instruction, including the flagged add."""
        from test_symbolic import pair

        texts = [fx.module({"f": cut("nsw ")}) for _ in range(2)]
        for text in texts:
            self.assertIsNone(legal_mir.errors(fx.LLC, text))
        graphs, contract = pair(texts)
        sides = region_program.programs(graphs)
        old, new = sides["old"], sides["new"]
        doc = dict(conclusion=contract["conclusion"], graphs={s: digest(g) for s, g in graphs.items()},
                   edgeProofs=region_edges.obligations(old, new), names=dict(new=new.names), kill=[],
                   relations=[dict(pairs=[], oldConst=[], newConst=[])], gamma=[0] * len(old.blocks))

        def same(n):
            return dict(kind="same", old=n, new=n, to=0)

        whole = [dict(steps=[same(len(body))]) for body, _ in old.blocks]
        divided = [dict(steps=[same(1) for _ in body]) for body, _ in old.blocks]
        first, second = [region_program.check(dict(doc, blocks=blocks), graphs, {}, contract=contract)
                         for blocks in (whole, divided)]
        self.assertNotEqual(first["lean"], second["lean"])
        self.assertEqual(first["theorem"], region_program.RESTRICTED)
        self.assertEqual(second["theorem"], first["theorem"])
        self.assertEqual(second["programs"], first["programs"])

    @fx.real_library_check
    def test_functions(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = [root / name for name in ("old.mir", "new.mir")]
            pairs = examples()
            for k, path in enumerate(paths):
                text = fx.module({name: pair[k] for name, pair in pairs.items()}, legalized=False)
                self.assertIsNone(legal_mir.errors(fx.LLC, text))
                path.write_text(text)
            out = root / "out"
            env = dict(os.environ, GMIR_CACHE=str(root / "cache"), GMIR_CHUNK_CACHE=str(root / "chunks"),
                       GMIR_CHUNK_BYTES=chunks.SIZE)
            run = gmir("diff", *paths, "--forward", "--output", out, env=env)
            self.assertEqual(run.returncode, 0, run.stderr + run.stdout)
            rows = json.loads((out / "report.json").read_bytes())["functions"]
            self.assertEqual(region_replay.strict(out)["status"], "ACCEPTED")
            for name, (_, _, want) in pairs.items():
                with self.subTest(name=name):
                    row = rows[name]
                    folder, = out.glob(f"evidence/*-{name}")
                    self.assertEqual((row["status"], row["scope"]), (want, "Function"), row.get("function"))
                    fun = row["function"]
                    self.assertIn("GMIR.EntryContract.Holds", fun["theorem"])
                    if want == "REFUTED":
                        if name in ("overflow", "boundary"):
                            self.assertEqual(fun["inputs"], {"$vgpr0": 0x7fffffff})
                        continue
                    file = "memory.json" if name == "stores" else "composition.json"
                    edges = json.loads((folder / file).read_bytes())["edgeProofs"]
                    if name == "single":
                        self.assertEqual(edges, [[]])
                    if name == "inverted":
                        self.assertEqual([e["targetSlot"] for e in edges[0]], [1, 0])
                        self.reject(folder, lambda d: d["edgeProofs"][0][0].update(targetSlot=0))
                    if name == "diamond":
                        self.assertNotEqual(edges[1][0]["oldPhi"], edges[2][0]["oldPhi"])
                        self.reject(folder, lambda d: d["edgeProofs"][1][0].update(oldPhi=edges[2][0]["oldPhi"]))
                    if name in ("loop", "stores"):
                        latch, exit_block = (2, 3) if name == "loop" else (1, 2)
                        duties = {(e["predecessor"], e["successor"], role, header)
                                  for block in edges for e in block for role, header in e["duties"]}
                        self.assertEqual(duties, {(0, 1, "init", 1), (latch, 1, "backedge", 1), (1, exit_block, "exit", 1)})
                        self.assertEqual([e["guard"][-1] for e in edges[1]], [True, False])
                    if name == "stores":
                        forged = shutil.copytree(folder, folder.with_name("forged-memory"))
                        edit(forged, file, lambda d: d["edgeProofs"][1].pop())
                        test_memory.Forged.seal(forged)
                        with self.assertRaisesRegex(proof.Rejected, "edgeProofs"):
                            region_replay.strict(forged)
                        graphs = {s: json.loads((folder / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
                        doc, contract, records = (json.loads((folder / f).read_bytes())
                                                  for f in (file, "contract.json", "instances.json"))
                        jobs = {x["certificate"]: ((folder / x["certificate"]).read_bytes(),
                                                   (folder / x["rewrite"]).read_bytes())
                                for x in records["instances"] if x["certificate"]}
                        source, *_ = region_memory.render(doc, graphs, contract, jobs)
                        removed = next(line for line in source.splitlines() if line.startswith("theorem edge_blk_"))
                        result, _ = region_program.run_lean(source.replace(removed, ""), None)
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn(removed.split()[1], result.stdout)
                    if name == "loop":
                        self.assertEqual(fun["transport"]["scheme"], "olean-chunks")
                        self.assertEqual(fun["theorem"], region_program.RESTRICTED)
                        self.reject(folder, lambda d: d["edgeProofs"][2].pop())
                        doc, graphs, jobs, contract = chunks.ChunkRun().load(folder)
                        source, _, theorem = region_program.render(doc, graphs, jobs, contract=contract)
                        self.assertEqual(theorem, fun["theorem"])
                        missing = [line for line in source.splitlines() if not line.startswith("theorem edge_2_0 ")]
                        result, _ = region_program.run_lean("\n".join(missing), None)
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn("edge_2_0", result.stdout)
            records = list((root / "cache").rglob("*.cert"))
            self.assertTrue(records)
            for path in records:
                record = json.loads(path.read_bytes())
                self.assertEqual(record["key"], path.stem)
                premise = record["premises"]
                self.assertTrue(premise["domains"])
                self.assertEqual(premise["entryPolicy"], "gmir-entry-v2")
                self.assertEqual(premise["rewriteSHA256"], sha256(record["certificate"]["body"]["rewrite"].encode()))

    def reject(self, folder, change):
        forged = shutil.copytree(folder, Path(tempfile.mkdtemp(dir=folder.parent)) / folder.name)
        edit(forged, "composition.json", change)
        reseal(forged)
        with self.assertRaisesRegex((RegionError, proof.Rejected), "edgeProofs"):
            region_replay.strict(forged)

    def test_premises(self):
        text = "given 1\ninputs %x:_(i32)\nret %x, %x\n=>\nret %x, %x\n"
        premises = regions.local_premises(text, "gmir-entry-v2", {"domain"})
        self.assertEqual(premises["givenOutputs"], 1)
        with tempfile.TemporaryDirectory() as tmp:
            cache = ProofCache(tmp, "checker")
            self.assertIsNone(cache.get("key", {}, premises=premises))
            cache.put("key", {}, "PROVED", {}, premises=premises)
            cache.release()
            self.assertIsNotNone(cache.get("key", {}, premises=premises))
            self.assertIsNone(cache.get("key", {}, premises=dict(premises, givenOutputs=0)))
            self.assertIsNone(cache.get("key", {}, premises=dict(premises, domains=["other"])))
            self.assertIsNone(cache.get("key", {}, premises=dict(premises, entryPolicy="gmir-entry-v1")))
