"""Strict replay rejects each injected fault, even with fresh manifest digests."""
from slots import each
import ast
import graphlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import region_fixtures as fx
import proof
import region_replay
from region_core import evidence, instances, proofplan, schema
from region_core.canon import canonical, digest, loads, local_id, sha256
from region_core.check import FUNCTION, KINDS
from region_core.discovery import discover
from region_core.graph.model import Graph
from region_core.relations import duties_of
from test_regions import gmir


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


def version_two(doc):
    doc.update(schema="ComparisonContract/v2", revision=schema.load("ComparisonContract/v2")[0])
    del doc["availableExtensions"], doc["semanticExtensions"]
    for side in ("source", "target"):
        del doc[side]["semanticExtensions"]
    schema.check(doc, "ComparisonContract/v2")


def edit(directory, name, change):
    """Apply one change to a JSON file and keep its canonical form."""
    path = directory / name
    doc = loads(path.read_bytes())
    change(doc)
    path.write_bytes(canonical(doc) + b"\n")


def rebuilt_plan(directory, files):
    def read(name):
        path = directory / name
        return loads(path.read_bytes()) if path.is_file() else None

    function = read("function.json")
    return proofplan.build(files["alignment.json"], files["contract.json"], files["coverage.json"],
                           files["regions.json"]["regions"], files["relations.json"],
                           files["instances.json"]["instances"], theorem=function and function["theorem"],
                           composition=read("composition.json") or read("memory.json"))


def reseal(directory, **changes):
    """Compute every digest again, in the manifest and between the files.

    A changed composition also gets its digest in the theorem record and its own proof plan. So strict replay
    compares no digest before Lean checks the composition.
    """
    old = loads((directory / "manifest.json").read_bytes())
    if (directory / "function.json").is_file() and (directory / "composition.json").is_file():
        composition, theorem = (loads((directory / n).read_bytes()) for n in ("composition.json", "function.json"))
        if theorem["composition"] != digest(composition):
            edit(directory, "function.json", lambda d: d.update(composition=digest(composition)))
            files = {n: loads((directory / n).read_bytes()) for n in KINDS}
            plan = rebuilt_plan(directory, files)
            (directory / "proof-plan.json").write_bytes(canonical(plan) + b"\n")
    if all((directory / n).is_file() for n in KINDS):
        coverage = loads((directory / "coverage.json").read_bytes())
        edit(directory, "regions.json", lambda d: [r.update(coverageRef=digest(coverage)) for r in d["regions"]])
        files = {n: loads((directory / n).read_bytes()) for n in KINDS}
        if old["coverageHash"] != digest(coverage):
            plan = rebuilt_plan(directory, files)
            (directory / "proof-plan.json").write_bytes(canonical(plan) + b"\n")
    files = {n: loads((directory / n).read_bytes()) for n in (*KINDS, *FUNCTION) if (directory / n).is_file()}
    certificates = {x["certificateSha256"] for x in [*files["instances.json"]["instances"], *files.get(
        "composition.json", {}).get("contexts", [])] if x["certificateSha256"]}
    # The steps `planned` name certificates that no record has. A forged name can have no file.
    certificates |= {sha256((directory / n).read_bytes()) for k in ("composition.json", "memory.json") for n in evidence.planned(files.get(k))
                     if (directory / n).is_file()}
    identity = dict(old["identity"], **changes.get("identity", {}))
    new = evidence.manifest(files, files["regions.json"]["regions"], certificates, search_deps=old["searchDeps"],
                            checker_deps=changes.get("checker", old["checkerDeps"]), used_budget=old["budget"],
                            trust=changes.get("trust", old["trust"]), identity=identity)
    (directory / "manifest.json").write_bytes(canonical(new) + b"\n")


STRICT = """
import sys
sys.path[:0] = [sys.argv[1], sys.argv[2]]
import region_replay
from region_core.canon import RegionError
try:
    print(region_replay.strict(sys.argv[3])["status"])
except (RegionError, region_replay.proof.Rejected) as exc:
    print("REJECTED", exc)
"""


def answers(directories, jobs=6):
    """The answer of strict replay for each directory, `ACCEPTED` or `REJECTED` with the reason. They run at the same time.

    Each replay is one process with one check of the library, so `jobs` is at most 8.
    """
    def one(directory):
        run = subprocess.run([sys.executable, "-B", "-c", STRICT, str(fx.ROOT / "integration"),
                              str(fx.ROOT / "region-core/python"), str(directory)], capture_output=True, text=True)
        if run.returncode:
            raise AssertionError(run.stderr)
        return run.stdout.strip()
    paths = list(directories)
    return [answer for i in range(0, len(paths), jobs) for answer in each(one, paths[i:i+jobs])]


def forged(path, changes):
    """Copies of the evidence of one function, each with one change of the composition and new digests in each file."""
    out = []
    for name, change in changes.items():
        # The raw snapshots stay two directories above.
        out.append(path.parent / f"forged-{name}")
        shutil.copytree(path, out[-1])
        edit(out[-1], "composition.json", change)
        reseal(out[-1])  # Also the digest in the theorem record, and a new proof plan.
    return out


def rebuild(directory, profile=None, conclusion=None, plan_change=None):
    """Change the contract or the alignment and derive every other document from it again."""
    files = {n: loads((directory / n).read_bytes()) for n in KINDS}
    made, plan, coverage = files["contract.json"], files["alignment.json"], files["coverage.json"]
    regions, old = files["regions.json"]["regions"], loads((directory / "manifest.json").read_bytes())
    made.update(semanticProfile=profile or made["semanticProfile"], conclusion=conclusion or made["conclusion"])
    if plan_change:
        plan_change(plan)
    plan["contractHash"] = digest(made)
    plan["id"] = local_id({k: v for k, v in plan.items() if k != "id"})
    names = {}
    for r in regions:
        r.update(contractHash=digest(made), alignmentHash=digest(plan), profile=made["semanticProfile"])
        names[r["id"]] = local_id({k: v for k, v in r.items() if k not in ("id", "coverageRef", "obligationIds")})
        r["id"] = names[r["id"]]
    for x in coverage["regions"]:
        x["id"] = names[x["id"]]
    for r in regions:
        r["coverageRef"] = digest(coverage)
    graphs = [Graph(files[f"graph.{s}.json"]) for s in ("old", "new")]
    nodes = type("Plan", (), dict(doc=plan, context=coverage["contextBlocks"]))
    files["relations.json"], _ = discover(nodes, regions, *graphs, made, old["budget"])
    duties = duties_of(files["relations.json"])
    for r in regions:
        r["obligationIds"] = duties.get(r["id"], [])
    rows = files["instances.json"]["instances"]
    table = {r["id"]: r for r in regions}
    rows[:] = [instances.record(table[names[x["regionId"]]], x["dag"], made, checker_deps=old["checkerDeps"],
                                search_deps=old["searchDeps"], raw=x["raw"], rewrite=x["rewrite"], status=x["status"],
                                certificate=x["certificate"], certificate_sha=x["certificateSha256"]) for x in rows]
    # The function theorem, if the directory has one, resolves the duties and the plan.
    proved = directory / "function.json"
    function = loads(proved.read_bytes()) if proved.exists() else None
    if function:
        for duty in files["relations.json"]["obligations"]:
            duty["status"] = "checked"
        function.update(contractHash=digest(made))
        proved.write_bytes(canonical(function) + b"\n")
    files["proof-plan.json"] = rebuilt_plan(directory, files)
    for n, doc in files.items():
        (directory / n).write_bytes(canonical(doc) + b"\n")
    reseal(directory)


class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.outputs = {}
        commands = []
        for name in ("chain-n10", "count-mask"):
            source = fx.offline(cls.root / ("in-" + name), dict(base=fx.saved(name)), head="1" * 40)
            cls.outputs[name] = cls.root / name
            commands.append(("offline", source, "--output", cls.root / name))
        old = """%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %x
            %d = G_AND %y, #255\n%e = G_AND %d, #15\n%s = G_XOR %e, %y"""
        new = "%b = G_AND %x, #15\n%r = G_XOR %b, %x\n%e = G_AND %y, #14\n%s = G_XOR %e, %y"
        for name, pair in (("two", fx.pairs()["two_consumers_wrong"]), ("mixed", [fx.block(x, "%r %s") for x in (old, new)])):
            paths = [cls.root / f"{name}-{which}.mir" for which in ("before", "after")]
            for path, body in zip(paths, pair):
                path.write_text(fx.module(dict(f=body)))
            cls.outputs[name] = cls.root / name
            commands.append(("diff", *paths, "--forward", "--output", cls.root / name))
        # Each command rechecks the library in the kernel more than once. The commands are independent.
        for run in each(lambda command: gmir(*command), commands):
            if run.returncode:
                raise AssertionError(run.stdout + run.stderr)

    def copy(self, name):
        target = Path(tempfile.mkdtemp(dir=self.root)) / "run"
        shutil.copytree(self.outputs[name], target)
        path, = target.glob("evidence/*")
        return path

    def rejected(self, path, field):
        """No certificate may even reach Lean when the binding is wrong."""
        def reached(*_):
            raise AssertionError("the fault passed every binding check")
        with mock.patch.object(region_replay.Adapter, "replay", reached):
            with self.assertRaises(proof.Rejected) as caught:
                region_replay.strict(path)
        self.assertIn(field, str(caught.exception))

    def test_accepts_the_untouched_directory(self):
        path = self.copy("chain-n10")
        run = gmir("replay", "--evidence", path, "--strict")
        self.assertEqual(run.returncode, 0, run.stderr)
        answer, = json.loads(run.stdout)["manifests"]
        self.assertEqual((answer["status"], answer["bindingChecks"], answer["proved"]), ("ACCEPTED", 1, 1))
        self.assertIn("MIR text parser", answer["trusted"])
        self.assertIn("graphs", answer["rechecked"])
        self.assertFalse(answer["searchDepsChanged"])

    def fault(self, base, name, change, field):
        with self.subTest(file=name, field=field):
            path = self.copy(base)
            before = (path / name).read_bytes()
            edit(path, name, change)
            self.assertNotEqual((path / name).read_bytes(), before, "the fault changed nothing")
            reseal(path)
            self.rejected(path, field)

    def test_offline_log_binding(self):
        import region_capture

        saved = fx.saved("chain-n10")
        log = saved["log"]
        truncated = log + log.splitlines(keepends=True)[0] + "# Machine code for function long_chain"
        source = fx.offline(self.root / "truncated", dict(base=dict(saved, log=truncated)))
        out = self.root / "unpaired"
        run = gmir("offline", source, "--output", out, "--no-cache")
        self.assertEqual(run.returncode, 0, run.stderr)
        row = loads((out / "report.json").read_bytes())["runs"][0]
        self.assertEqual(row.get("status"), "PAIR_UNVERIFIED")
        self.assertEqual((row["reason"], row["functions"]), ("incomplete dump frame", {}))

        # Rebind both log digests while keeping the original complete pair.
        path = self.copy("chain-n10")
        sha = region_capture.store(path.parents[1], truncated.encode())

        def rebind(doc):
            doc["pairing"]["log"] = sha
            doc["pairing"]["logFiles"]["base"]["sha256"] = sha

        edit(path, "capture.json", rebind)
        reseal(path)
        self.rejected(path, "capture.pairCheck")

        for side, supplied in (("base", True), ("base", False), ("patched", True)):
            with self.subTest(side=side, supplied=supplied):
                path = self.copy("chain-n10")
                root = path.parents[1]
                other = region_capture.store(root, fx.saved("chain-n100")["log"].encode())

                def change(doc):
                    doc["pairing"]["logFiles"] = {side: dict(file=side + ".log", sha256=other)}
                    if supplied:
                        doc["source"] = "supplied"
                        doc["pairing"]["log"] = None
                        doc["pairCheck"] = dict(status="not-run", checks={})

                edit(path, "capture.json", change)
                reseal(path)
                manifest = digest(loads((path / "manifest.json").read_bytes()))
                edit(root, "run.json", lambda d: d["manifests"][0].update(sha256=manifest))
                if side == "base":
                    self.rejected(root, "capture.pairCheck")
                else:
                    self.assertEqual(region_replay.strict(root)["status"], "ACCEPTED")

    def test_borrowed_certificate(self):
        """One certificate file may not serve two different statements."""
        path = self.copy("mixed")

        def borrow(doc):
            rows = sorted(doc["instances"], key=lambda x: x["status"])
            self.assertEqual([x["status"] for x in rows], ["PROVED", "REFUTED"])
            good, bad = rows
            bad.update({k: good[k] for k in ("certificate", "certificateSha256", "status")})
            doc["instances"] = [bad, good]
        edit(path, "instances.json", borrow)
        rebuild(path)
        self.rejected(path, "instances[].certificate")


class Dependencies(unittest.TestCase):
    """E33: which files make an old certificate stale."""

    def test_integration_import_order(self):
        """Top-level imports between standalone integration modules must form a DAG."""
        modules = {p.stem: p for p in (fx.ROOT / "integration").glob("*.py")}
        order = graphlib.TopologicalSorter()
        for name, path in modules.items():
            imports = set()
            for node in ast.parse(path.read_bytes(), filename=str(path)).body:
                if isinstance(node, ast.Import):
                    imports.update(a.name for a in node.names)
                elif isinstance(node, ast.ImportFrom):
                    imports.add(node.module)
            order.add(name, *(imports & modules.keys()))
        order.prepare()

    def test_replay_imports_no_search(self):
        # Use a fresh interpreter: the test runner has already loaded discovery.
        script = r"""
import sys
sys.path.insert(0, "integration")
import analysis, dependencies, ir, region_replay
analysis.snapshot_frames("---\nname: f\n# Machine code for function f:\nbody: |\n  bb.0:\n")
ir.check_p0_layout("e-p:64:64")
search = set(dependencies.expand(dependencies.SEARCH))
for name, module in sys.modules.copy().items():
    path = getattr(module, "__file__", None)
    if path and dependencies.Path(path).resolve() in search:
        raise SystemExit("replay loaded search module " + name)
"""
        subprocess.run([sys.executable, "-I", "-S", "-c", script], cwd=fx.ROOT, check=True)


if __name__ == "__main__":
    unittest.main()
