"""Phase 2.11 E. Reuse a theorem only with the checked application of its model."""
from copy import copy, deepcopy
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
import proof
import region_capture
import region_chunks
import region_graph
import region_replay
import regions
from region_core import check, contract, evidence, instances, profiles
from region_core.canon import canonical, digest, sha256
from region_core.graph.model import Graph
from test_region_repairs import case_of
from test_region_replay import rebuild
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
POLICIES = {"E-T11": ("entryPolicy", "shared-defined-physical-v1"),
            "E-T12": ("observationPolicy", "return-and-frame-v1")}


def mutate(case, files, out):
    """Change one semantic input. Return the diagnostic required after resealing."""
    request, profile, graph = (files[k + ".json"] for k in ("contract", "profile.new", "graph.new"))
    target = request["target"]
    if case in MODELS:
        field, value = MODELS[case]
        for owner in (target["semanticExtensions"], request["semanticExtensions"], request["availableExtensions"]):
            owner[0][field] = value
        return r"contract.target.semanticExtensions.*missing semantic dependency"
    if case in PROFILES or case == "E-T08":
        if case == "E-T08":
            profile["representation"]["stage"]["legalized"] = True
            target["representation"] = profile["representation"]
        else:
            field, value = PROFILES[case]
            profile[field] = value
            if field in request["machines"]["new"]:
                request["machines"]["new"][field] = value
        request["targetCompatibility"] = contract.target([files["profile.old.json"], profile], request)
        return "profile.new.json"
    if case == "E-T09":
        entry = files["capture.json"]["snapshots"]["base.after"]
        text = region_capture.fetch(out, entry["sha256"])
        changed = text.replace("G_AMDGPU_SMIN3", "G_AMDGPU_SMED3")
        assert changed != text
        entry["sha256"] = region_capture.store(out, changed.encode())
        return "graph.new.json"
    if case == "E-T10":
        first, last = (i for i in graph["instrs"] if "semanticOrigin" in i)
        assert first["opKey"] == last["opKey"] == "G_SMIN"
        first["opKey"] = "G_UMIN"
        return "graph.new.json"
    if case in POLICIES:
        field, value = POLICIES[case]
        request[field] = value
        return "contract." + field
    if case == "E08":
        target["semanticExtensions"].clear()
        request["semanticExtensions"].clear()
        request["targetCompatibility"]["statements"] = "target-independent"
        return r"contract.target.semanticExtensions.*missing semantic dependency"
    raise AssertionError(case)


def seal(out, path, files):
    """Rebind the original bytes, profile, graph, regions, theorem or witness and run index."""
    request, graph = files["contract.json"], files["graph.new.json"]
    capture_doc = files["capture.json"]
    graph["profileRef"] = request["profiles"]["new"] = digest(files["profile.new.json"])
    graph["rawDigest"] = capture_doc["snapshots"]["base.after"]["sha256"]
    request["graphs"]["new"] = digest(graph)
    for name in ("alignment", "coverage", "composition", "function", "refutation"):
        doc = files.get(name + ".json")
        if doc:
            doc["graphs"] = request["graphs"]
            if "contractHash" in doc:
                doc["contractHash"] = digest(request)
    original = region_graph.read_functions(region_capture.fetch(out, graph["rawDigest"]))[capture_doc["pairing"]["function"]]
    raw = region_replay.raw_record(original, Graph(graph))
    for region in files["regions.json"]["regions"]:
        region["control"]["graphs"] = request["graphs"]
        region["target"].update(graph=digest(graph), profile=graph["profileRef"], raw=graph["rawDigest"],
                                semanticExtensions=request["target"]["semanticExtensions"])
    for record in files["instances.json"]["instances"]:
        record["raw"]["new"] = raw(record["coveredIds"]["new"])
    for name, doc in files.items():
        (path / name).write_bytes(canonical(doc) + b"\n")
    # Reconstruct alignment IDs, coverage, relations, instances, plan, composition hash and manifest.
    rebuild(path)
    manifest = read(path / "manifest.json")
    sealed = {name: read(path / name) for name in files}
    records = sealed["instances.json"]["instances"]
    contexts = sealed.get("composition.json", {}).get("contexts", [])
    certs = {r["certificateSha256"] for r in [*records, *contexts] if r["certificateSha256"]}
    planned = evidence.planned(sealed.get("composition.json") or sealed.get("memory.json"))
    certs.update(sha256((path / name).read_bytes()) for name in planned)
    check.check_manifest(sealed, manifest, certs)
    index = read(out / "run.json")
    claim, = (x for x in index["manifests"] if x["function"] == manifest["identity"]["function"])
    claim.update(sha256=digest(manifest), semanticKey=region_replay.function_key(
        request, {side: files[f"graph.{side}.json"] for side in ("old", "new")}))
    index["manifests"] = [claim]
    (out / "run.json").write_bytes(canonical(index) + b"\n")
    region_replay.check_index(out)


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

    @native_report.retired(native_report.DOCUMENTS)
    def test_tampering(self):
        cases = read(fx.ROOT / "docs/phase211/cases.json")["cases"]
        mutations = {x["id"]: x["evidence"] for x in cases if x["id"].startswith("E-T")}
        self.assertEqual(set(mutations), {f"E-T{i:02}" for i in range(1, 13)})
        for case, statuses in mutations.items():
            self.assertEqual(set(statuses), set(CLAIMS.values()))
            self.reject(case)

    @native_report.retired(native_report.DOCUMENTS)
    def test_omission(self):
        self.reject("E08")

    @native_report.retired(native_report.DOCUMENTS)
    def test_generic_substitution(self):
        self.reject("E09")

    def reject(self, case):
        for name, status in CLAIMS.items():
            with self.subTest(case=case, status=status), tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp)
                source = self.root / ("donor" if case == "E09" else "warm")
                path = directory(source, name)
                shutil.copytree(path, out / "evidence" / path.name)
                path = out / "evidence" / path.name
                shutil.copyfile(source / "run.json", out / "run.json")
                shutil.copytree(self.root / "warm/snapshots", out / "snapshots")
                files, _ = check.load(path)
                claim = "function.json" if status == "PROVED" else "refutation.json"
                self.assertIn(claim, files)
                if case == "E09":
                    # Use an entire valid generic proof or refutation for the same normalized computation.
                    target = directory(self.root / "warm", name)
                    self.assertEqual(files["contract.json"]["semanticExtensions"], [])
                    files["capture.json"] = read(target / "capture.json")
                    reason = "graph.new.json"
                else:
                    reason = mutate(case, files, out)
                seal(out, path, files)
                with self.assertRaisesRegex(proof.Rejected, reason):
                    region_replay.strict(out)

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

    @native_report.retired(native_report.DOCUMENTS)
    def test_binding(self):
        """E07. Trace the generic statement through each independently bound application."""
        for name, status in CLAIMS.items():
            path = directory(self.root / "warm", name)
            files, manifest = check.load(path)
            request = files["contract.json"]
            model, = request["semanticExtensions"]
            self.assertEqual(model["operations"], ["G_AMDGPU_SMIN3"])
            region, = files["regions.json"]["regions"]
            record, = files["instances.json"]["instances"]
            self.assertEqual(record["semanticExtensions"], [model])
            self.assertEqual(manifest["checkerDeps"], proof.checker_digest())
            self.assertEqual(record["instanceKey"], instances.instance_key(record))
            self.assertEqual(manifest["regionHashes"], [evidence.region_hash(region)])
            self.assertEqual(record["regionHash"], manifest["regionHashes"][0])
            self.assertEqual(files["relations.json"]["alignmentHash"], digest(files["alignment.json"]))
            self.assertEqual(files["relations.json"]["regionIds"], [record["regionId"]])
            claim = files["function.json" if status == "PROVED" else "refutation.json"]
            for doc in (record, region, files["alignment.json"], files["proof-plan.json"], claim, manifest):
                self.assertEqual(doc["contractHash"], digest(request))
            for node in files["proof-plan.json"]["nodes"]:
                if node["kind"] == "local":
                    self.assertEqual(node["statementKey"], record["statementKey"])
                    self.assertEqual(node["semanticExtensions"], [])
                if node["kind"] == "apply":
                    self.assertEqual(node["instanceKey"], record["instanceKey"])
                    self.assertEqual(node["semanticExtensions"], [model])
            donor = directory(self.root / "donor", name)
            self.assertNotEqual(read(donor / "manifest.json")["contractHash"], digest(request))
            self.assertNotEqual(self.runs["warm"]["functions"][name]["semanticKey"],
                                self.runs["donor"]["functions"][name]["semanticKey"])

            def arithmetic(graph):
                slots = {i["id"] + "#0": k for k, i in enumerate(graph["instrs"])}
                return [(i["opKey"], [slots[r["def"]] for r in i["reads"]])
                        for i in graph["instrs"] if i["opKey"] == "G_SMIN"]
            lowered = arithmetic(files["graph.new.json"])
            self.assertEqual(len(lowered), 2)
            self.assertEqual(lowered, arithmetic(read(donor / "graph.new.json")))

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
