"""Phase 2.11 E. Reuse a theorem only with the checked application of its model."""
from copy import copy, deepcopy
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
import proof
import region_chunks
import region_replay
import regions
from region_core import check, contract, evidence, instances, profiles
from region_core.canon import digest
from test_region_repairs import case_of
from test_selected import capture, read
from test_regions import RETURN, gmir
from test_smin3 import TARGET


def pair(target, generic=False):
    """The generic donor and the expansion have the same two minimum operations."""
    functions = {}
    for name, last in (("minimum", "%z"), ("wrong", "%x")):
        if not target:
            code = "%t = G_SMIN %y, %x\n%r = G_SMIN %t, %z"
        elif generic:
            code = f"%t = G_SMIN %x, %y\n%r = G_SMIN %t, {last}"
        else:
            code = f"%r = G_AMDGPU_SMIN3 %x, %y, {last}"
        functions[name] = [*fx.block(code, "%r", entry=3), RETURN]
    return fx.module(functions)


def directory(out, name):
    path, = out.glob(f"evidence/*-{name}")
    return path


def run(root, name, old, new, env, *options):
    out = root / name
    result = gmir("diff", old, new, "--forward", *options, "--output", out, env=env)
    native_report.completed(result)
    return read(out / "report.json")


def mir(path, text, *flags):
    path.write_text(text)
    subprocess.run([fx.LLC, *flags, "-run-pass=none", "-verify-machineinstrs", path, "-o", os.devnull], check=True)
    return path


CLAIMS = {"minimum": "PROVED", "wrong": "REFUTED"}
MODELS = {"E-T01": ("id", "other-gmir-v1"), "E-T02": ("version", 2),
          "E-T03": ("modelDigest", "0" * 64), "E-T04": ("operations", ["G_AMDGPU_SMED3"])}
PROFILES = {"E-T05": ("targetId", "amdgcn-amd-amdhsa/gfx1100"), "E-T06": ("waveSize", 64),
            "E-T07": ("features", ["+wavefrontsize32", "+xnack"])}


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = cls.root = Path(tmp.name)
        before = mir(root / "before.mir", pair(False), *TARGET)
        after = mir(root / "after.mir", pair(True), *TARGET)
        donor = mir(root / "generic.mir", pair(True, True), *TARGET)
        clean = {k: v for k, v in os.environ.items() if k not in ("GMIR_CACHE", "GMIR_CHUNK_CACHE")}
        env = dict(clean, GMIR_CACHE=str(root / "proofs"), GMIR_CHUNK_CACHE=str(root / "chunks"))
        cls.runs = {"off": run(root, "off", before, after, clean, "--no-cache")}
        for mode in ("cold", "warm"):
            cls.runs[mode] = run(root, mode, before, after, env)
        cls.runs["donor"] = run(root, "donor", before, donor, env)
        # Preserve the entries for the key checks, out of reach of strict replay.
        for name in ("proofs", "chunks"):
            (root / name).rename(root / ("saved-" + name))
        cls.absent = {k: env[k] for k in ("GMIR_CACHE", "GMIR_CHUNK_CACHE")}

    def test_cache_modes(self):
        """E01, E03, E04. Require actual hits in both caches and identical checked claims."""
        cold, warm, off = (self.runs[k] for k in ("cold", "warm", "off"))
        self.assertEqual((off["cache"]["hits"], cold["cache"]["hits"]), (0, 0))
        self.assertEqual(cold["cache"]["misses"], 2)
        self.assertEqual((warm["cache"]["hits"], warm["cache"]["misses"]), (2, 0))
        self.assertEqual(self.runs["donor"]["cache"]["hits"], 0)
        self.assertEqual(cold["functions"]["minimum"]["function"]["transport"]["reused"], 0)
        transport = warm["functions"]["minimum"]["function"]["transport"]
        self.assertGreater(transport["reused"], 0)
        self.assertEqual(transport["invalidated"], [dict(module="FnTop", reason="always")])
        self.assertNotIn("transport", off["functions"]["minimum"]["function"])
        for name, status in CLAIMS.items():
            claims = []
            for mode in ("off", "cold", "warm"):
                row = self.runs[mode]["functions"][name]
                self.assertEqual((row["status"], row["scope"]), (status, "Function"))
                path = directory(self.root / mode, name)
                record = read(path / ("function.json" if status == "PROVED" else "refutation.json"))
                claims.append(([row[k] for k in ("status", "basis", "direction", "conclusion", "contractHash",
                                                  "semanticKey", "semanticExtensions", "regions")], record))
            self.assertEqual(claims[0], claims[1])
            self.assertEqual(claims[1], claims[2])

    def test_strict(self):
        """E05. Start at run.json without the local proof or chunk cache."""
        with patch.dict(os.environ, self.absent):
            for mode, report in self.runs.items():
                with self.subTest(mode=mode):
                    replay = region_replay.strict(self.root / mode)
                    self.assertEqual((replay["status"], replay["libraryChecks"]), ("ACCEPTED", 1))
                    checked = {x["name"]: x for x in replay["manifests"]}
                    self.assertEqual(checked.keys(), CLAIMS.keys())
                    for name, status in CLAIMS.items():
                        row, again = report["functions"][name], checked[name]
                        self.assertEqual((row["status"], again["claim"]["status"], again["function"]["status"]),
                                         (status, status, status))
                        self.assertEqual(again["function"]["theorem"], row["function"]["theorem"])
                        for k in ("conclusion", "contractHash", "semanticExtensions"):
                            self.assertEqual(again[k], row[k])
                        self.assertEqual("semanticExtensions" in again["rechecked"], mode != "donor")
        for path in self.absent.values():
            self.assertFalse(Path(path).exists())

    def test_selected_isolation(self):
        """E06. Warm the GMIR caches with the addition used by the selected block."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            text = capture("legalizer")
            old = mir(root / "sum.mir", text, "-mcpu=gfx1250")
            swapped = mir(root / "swap.mir", text.replace("G_ADD %0, %1", "G_ADD %1, %0"), "-mcpu=gfx1250")
            selected = mir(root / "selected.mir", capture("instruction-select"), "-mcpu=gfx1250")
            env = dict(os.environ, GMIR_CACHE=str(root / "local"), GMIR_CHUNK_CACHE=str(root / "modules"))
            first = run(root, "generic", old, swapped, env)
            second = run(root, "machine", old, selected, env, "--semantic-profile", "gmir-to-machine")
            self.assertGreater(first["cache"]["misses"], 0)
            self.assertTrue(any((root / "modules").glob("*.olean")))
            self.assertEqual((second["cache"]["hits"], second["cache"]["misses"]), (0, 0))
            self.assertNotIn("transport", second["functions"]["sum"]["function"])
            left, right = (r["functions"]["sum"] for r in (first, second))
            self.assertEqual((left["status"], right["status"]), ("PROVED", "PROVED"))
            self.assertEqual(right["entry"]["inputs"][-1]["origin"], "incomingFrame")
            for key in ("semanticKey", "contractHash", "registerMapping", "observationPolicy", "entryPolicy"):
                self.assertNotEqual(left[key], right[key])
            for mode in ("machine", "generic"):
                row, = region_replay.strict(root / mode)["manifests"]
                self.assertEqual(row["function"]["status"], "PROVED")

    def test_dependency_keys(self):
        """E02. Hold the DAG and module bytes fixed while changing one semantic dependency."""
        import region_program

        path = directory(self.root / "cold", "minimum")
        files, manifest = check.load(path)
        request = files["contract.json"]
        record, = files["instances.json"]["instances"]
        region, = files["regions.json"]["regions"]
        graphs = {s: files[f"graph.{s}.json"] for s in ("old", "new")}
        cert = record["certificate"]
        jobs = {cert: ((path / cert).read_bytes(), (path / record["rewrite"]).read_bytes())}
        source, _, _ = region_program.render(files["composition.json"], graphs, jobs, contract=request)
        modules = region_chunks.split(source, region_chunks.plan(source, region_chunks.SIZE))
        keys, _, _ = region_chunks.module_keys(modules, profiles.cache_domain(request))
        for module, (_, key) in keys.items():
            if module != region_chunks.TOP:
                self.assertTrue((self.root / "saved-chunks" / (key + ".olean")).is_file())
        case = case_of([pair(False), pair(True)], "minimum")
        self.assertEqual(case.contract, request)
        (rid, text), = case.goals()
        self.assertEqual(case.key(rid), record["statementKey"])
        candidates = []
        for label, changed, new, checker in variants(files):
            with self.subTest(field=label), patch.object(proof, "checker_digest", return_value=checker):
                other = copy(case)
                other.contract = changed
                self.assertNotEqual(regions.profile_key(changed),
                                    (request["entryPolicy"], profiles.cache_domain(request), manifest["checkerDeps"]))
                self.assertNotEqual(region_replay.function_key(changed, dict(graphs, new=new)),
                                    self.runs["cold"]["functions"]["minimum"]["semanticKey"])
                different, _, _ = region_chunks.module_keys(modules, profiles.cache_domain(changed))
                for name in modules:
                    self.assertNotEqual(different[name][1], keys[name][1])
                bound = dict(region, contractHash=digest(changed))
                if label != "checker":
                    self.assertNotEqual(evidence.region_hash(bound), record["regionHash"])
                    candidates.append(other)
                item = instances.record(bound, record["dag"], changed, checker_deps=checker,
                                        search_deps=manifest["searchDeps"], raw=record["raw"],
                                        rewrite=record["rewrite"], status=record["status"],
                                        certificate=cert, certificate_sha=record["certificateSha256"])
                self.assertNotEqual(item["instanceKey"], record["instanceKey"])
                if label not in ("direction", "conclusion", "checker"):
                    self.assertEqual(item["statementKey"], record["statementKey"])
                else:
                    self.assertNotEqual(item["statementKey"], record["statementKey"])

        # Stop at the search boundary. Inspect what the real persistent cache supplies to the checker.
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, GMIR_CACHE=str(self.root / "saved-proofs")):
            batch = regions.Batch(Path(tmp), "diff")
            requests = [(c, rid, text) for c in (case, *candidates, case)]

            def observe(directory, texts, cache, *, directories, known, **kw):
                self.assertEqual(len(set(directories)), len(texts))
                for folder in directories:
                    self.assertEqual((folder, text) in known, folder == batch.proof_dir(case))
                return [dict(status="UNKNOWN") for _ in texts]

            with patch("verify.verify_batch", side_effect=observe):
                batch.prove_requests(requests[:1])
                fresh, _ = batch.prove_requests(requests)
                self.assertEqual(fresh, {(regions.profile_key(c.contract), text) for c in candidates})
                self.assertNotIn((regions.profile_key(case.contract), text), fresh)
                self.assertEqual((batch.store.hits, batch.store.misses), (1, len(candidates)))
                self.assertEqual(len(batch.answers), 1 + len(candidates))
                batch.prove_texts([(c, text) for c in candidates], "context")
                self.assertEqual((batch.store.hits, batch.store.misses), (1, len(candidates)))
            with patch.object(proof, "checker_digest", return_value="0" * 64):
                changed = regions.Batch(Path(tmp), "diff")
                self.assertNotEqual(changed.store.root, batch.store.root)
                with patch("verify.verify_batch", return_value=[dict(status="UNKNOWN")]):
                    changed.prove_requests([(case, rid, text)])
                self.assertEqual((changed.store.hits, changed.store.misses), (0, 1))

    def test_directed_directories(self):
        from verify import verify_batch

        rewrite = ("inputs %x:_(i32), %y:_(i32)\n%r:_(i32) = G_ADD %x, %y\nret %r\n=>\n"
                   "%r:_(i32) = G_ADD %y, %x\nret %r\n")
        for option in ("equiv", "reverse_diagnostics"):
            with self.subTest(option=option), tempfile.TemporaryDirectory() as tmp:
                folders = [Path(tmp) / name for name in ("left", "right")]
                for folder in folders:
                    folder.mkdir()
                rows = verify_batch(Path(tmp), [rewrite, rewrite], {}, directories=folders, **{option: True})
                for folder, row in zip(folders, rows, strict=True):
                    self.assertEqual(row["status"], "PROVED")
                    self.assertEqual((folder / row["rewrite"]).read_text(), rewrite)
                    self.assertTrue((folder / row["certificate"]).is_file())


def variants(files):
    """The frozen dependency categories, including both policy names and concrete bindings."""
    request, graph = files["contract.json"], files["graph.new.json"]
    checker = proof.checker_digest()
    for label, value in (("semanticProfile", "other"), ("entryPolicy", "other"), ("memoryModel", "other"),
                         ("observationPolicy", "other"), ("registerMapping", "other"), ("executionScope", "other"),
                         ("direction", "old_refines_new"), ("conclusion", contract.TOTAL),
                         ("entry", {"inputs": []}), ("observations", []), ("admissible", {"and": []})):
        yield label, dict(request, **{label: value}), graph, checker
    changed = deepcopy(request)
    changed["target"]["semantics"]["version"] = "gmir-v2"
    yield "base version", changed, graph, checker
    for field, value in MODELS.values():
        changed = deepcopy(request)
        for owner in (changed["target"]["semanticExtensions"], changed["semanticExtensions"], changed["availableExtensions"]):
            owner[0][field] = value
        yield field, changed, graph, checker
    for field, value in (*PROFILES.values(), ("captureCompiler", {"commit": "0" * 40}),
                         ("modelPin", "0" * 40), ("provenance", {"machine": {"mode": "other"}})):
        profile = dict(files["profile.new.json"], **{field: value})
        yield field, dict(request, profiles=dict(request["profiles"], new=digest(profile))), graph, checker
    changed = deepcopy(graph)
    first = next(i for i in changed["instrs"] if "semanticOrigin" in i)
    first["opKey"] = "G_UMIN"
    yield "lowering", dict(request, graphs=dict(request["graphs"], new=digest(changed))), changed, checker
    yield "checker", request, graph, "0" * 64
