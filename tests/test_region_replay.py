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

import native_report
import region_fixtures as fx
import dependencies
import proof
import region_memory
import region_program
import region_replay
from region_core import evidence, instances, proofplan, schema
from region_core.canon import RegionError, canonical, digest, loads, local_id, sha256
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

    @native_report.retired(native_report.DOCUMENTS)
    def test_replay_never_searches(self):
        # A fresh process may not load any of the search modules.
        code = ("import sys; sys.path[:0]=sys.argv[2:]; import region_replay; region_replay.core.prepare("
                "sys.argv[1], region_replay.Adapter()); print([m for m in sys.modules if m.startswith(("
                "'region_core.alignment','region_core.discovery','region_core.planner','region_core.closure',"
                "'region_core.keys'))])")
        run = subprocess.run([sys.executable, "-S", "-c", code, str(self.copy("chain-n10")), str(fx.ROOT / "integration"),
                              str(fx.ROOT / "region-core/python")], capture_output=True, text=True)
        self.assertEqual((run.returncode, run.stdout.strip()), (0, "[]"), run.stderr)

    @native_report.retired(native_report.DOCUMENTS)
    def test_cli_names_the_field(self):
        path = self.copy("chain-n10")
        edit(path, "contract.json", lambda d: d.update(conclusion="total_on_admissible_inputs", admissible={"and": []}))
        reseal(path)
        run = gmir("replay", "--evidence", path, "--strict")
        self.assertEqual(run.returncode, 1)
        self.assertIn("REPLAY_REJECTED", run.stderr)

    def fault(self, base, name, change, field):
        with self.subTest(file=name, field=field):
            path = self.copy(base)
            before = (path / name).read_bytes()
            edit(path, name, change)
            self.assertNotEqual((path / name).read_bytes(), before, "the fault changed nothing")
            reseal(path)
            self.rejected(path, field)

    @native_report.retired(native_report.DOCUMENTS)
    def test_instance_bindings(self):
        def rebind(doc):
            doc["instances"][0]["inputs"][0]["old"] = doc["instances"][0]["inputs"][0]["old"].replace("$vgpr0", "$vgpr1") \
                if "entry/" in doc["instances"][0]["inputs"][0]["old"] else "bb.0:0#0"
        self.fault("two", "instances.json", rebind, "instances[]")

        def swap_inputs(doc):
            row = doc["instances"][0]["dag"]
            node = next(n for n in row["nodes"] if len(n[3]) == 2)
            node[3].reverse()
        self.fault("two", "instances.json", swap_inputs, "instances[].dag")
        self.fault("two", "instances.json", lambda d: d["instances"][0]["dag"]["outputs"].reverse(), "instances[].dag")

        def swap_uses(doc):
            rows = doc["instances"][0]["outputs"]
            rows[0]["uses"], rows[1]["uses"] = rows[1]["uses"], rows[0]["uses"]
        self.fault("two", "instances.json", swap_uses, "instances[].outputs")

        def cover(doc):
            doc["instances"][0]["coveredIds"]["old"][0][1] += 1
        self.fault("two", "instances.json", cover, "instances[].coveredIds")
        self.fault("two", "instances.json", lambda d: d["instances"][0]["raw"]["old"].update(sha256="0" * 64),
                   "instances[].raw")
        self.fault("two", "instances.json", lambda d: d["instances"][0].update(status="PROVED", regionId="0" * 16), "instances[]")
        self.fault("two", "instances.json", lambda d: d.update(instances=[]), "instances[] coverage")

    @native_report.retired(native_report.DOCUMENTS)
    def test_identity(self):
        path = self.copy("chain-n10")
        reseal(path, identity=dict(head="2" * 40))
        self.rejected(path, "capture.pairing.head")
        path = self.copy("chain-n10")
        edit(path, "capture.json", lambda d: d["pairing"].update(head="2" * 40))
        reseal(path)
        self.rejected(path, "capture.pairing.head")
        # Both records agree here, so only the dump frames can tell.
        path = self.copy("chain-n10")
        edit(path, "capture.json", lambda d: d["pairing"].update(occurrence=1))
        reseal(path, identity=dict(occurrence=1))
        self.rejected(path, "capture.pairCheck")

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

    @native_report.retired(native_report.DOCUMENTS)
    def test_snapshots(self):
        path = self.copy("chain-n10")
        capture = loads((path / "capture.json").read_bytes())
        sha = capture["snapshots"]["base.after"]["sha256"]
        (path.parents[1] / "snapshots" / sha).unlink()
        self.rejected(path, "capture.snapshots")
        path = self.copy("chain-n10")
        edit(path, "capture.json", lambda d: d["snapshots"].update({"base.after": dict(missing="gone")}))
        reseal(path)
        self.rejected(path, "capture.snapshots.base.after")
        # The after snapshot of another input, with and without a pass log.
        for log in (True, False):
            path = self.copy("chain-n10")
            import region_capture
            other = region_capture.store(path.parents[1], fx.saved("chain-n100")["after"].encode())

            def swap(doc):
                doc["snapshots"]["base.after"]["sha256"] = other
                if not log:
                    doc["source"] = "supplied"
                    doc["pairing"].update(log=None, logFiles={})
                    doc["pairCheck"] = dict(status="not-run", checks={})
            edit(path, "capture.json", swap)
            reseal(path)
            self.rejected(path, "capture.pairCheck" if log else "graph.new.json")

    @native_report.retired(native_report.DOCUMENTS)
    def test_contract_and_coverage(self):
        # Neither conclusion lets the certificate remove the physical input premises.
        self.fault("chain-n10", "contract.json", lambda d: d.update(conclusion="total_on_admissible_inputs", admissible={"and": []}),
                   "contract.admissible")
        self.fault("chain-n10", "contract.json", lambda d: d.update(conclusion="always"), "conclusion: unexpected value")

        def swap_pair(doc):
            a, b = doc["contextBlocks"][:2]
            a["newNodes"], b["newNodes"] = b["newNodes"], a["newNodes"]
        self.fault("chain-n10", "coverage.json", swap_pair, "contextBlocks[].map")
        self.fault("count-mask", "coverage.json", lambda d: d.update(status="complete"), "coverage.status")
        self.fault("count-mask", "coverage.json", lambda d: d.update(gaps=[]), "coverage")

    @native_report.retired(native_report.DOCUMENTS)
    def test_complete_reseal(self):
        """An attacker who derives every file again still cannot widen a claim."""
        path = self.copy("chain-n10")
        rebuild(path)
        with mock.patch.object(region_replay.Adapter, "replay", lambda self, jobs: [
                dict(status="PROVED", axioms=[]) for _ in jobs]):
            region_replay.strict(path)
        edit(path, "contract.json", lambda d: d.update(admissible={"and": []}))
        rebuild(path, conclusion="total_on_admissible_inputs")
        self.rejected(path, "contract.admissible")
        path = self.copy("count-mask")
        rebuild(path, profile="gmir-pure-int-v1")
        self.rejected(path, "contract.semanticProfile")

    @native_report.retired(native_report.DOCUMENTS)
    def test_progress_commitment(self):
        """S11: an arc says how many steps each side takes. A forger may not let one side stand still."""
        for side in ("oldRoute", "newRoute"):
            with self.subTest(side):
                path = self.copy("count-mask")

                def stay(plan):
                    arc = next(a for a in plan["arcs"] if a[side]["steps"] and a[side]["steps"][0] > 0)
                    arc[side]["steps"] = [0] * len(arc[side]["steps"])
                # The forger changes the plan, gives it a new id and seals every digest again.
                def forge(plan):
                    stay(plan)
                    plan["id"] = local_id({k: v for k, v in plan.items() if k != "id"})
                edit(path, "alignment.json", forge)
                reseal(path)
                self.rejected(path, f"arcs[].{side}.steps")
                # Deriving every document again from the changed plan fails in the same check.
                with self.assertRaises(RegionError) as caught:
                    rebuild(self.copy("count-mask"), plan_change=stay)
                self.assertIn(f"arcs[].{side}.steps", str(caught.exception))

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

    @native_report.retired(native_report.DOCUMENTS)
    def test_run_index(self):
        path = self.copy("count-mask").parents[1]
        edit(path, "run.json", lambda d: d["manifests"][0].update(sha256="0" * 64))
        self.rejected(path, "run.json manifests[0].sha256")
        path = self.copy("mixed").parents[1]
        edit(path, "run.json", lambda d: d["manifests"][0].update(status="REGIONS_PROVED"))
        self.rejected(path, "run.json manifests[0].status")

    @native_report.retired(native_report.DOCUMENTS)
    def test_loop_records(self):
        def drop(doc):
            for r in doc["regions"]:
                for x in r["control"]["loops"]:
                    del x["exitMap"][0]
        self.fault("count-mask", "regions.json", drop, "control.loops[0].exitMap")
        self.fault("count-mask", "relations.json", lambda d: d["obligations"].pop(), "relations.obligations")
        self.fault("count-mask", "relations.json", lambda d: d["obligations"][0].update(status="unresolved"), "relations.obligations")

    @native_report.retired(native_report.DOCUMENTS)
    def test_every_bound_file(self):
        """Change one leaf of each file in turn."""
        def touch(doc):
            """Change the last scalar leaf that a schema does not enumerate."""
            rows = []

            def walk(x):
                for k, v in (x.items() if isinstance(x, dict) else enumerate(x)):
                    if isinstance(v, (dict, list)):
                        walk(v)
                    elif type(v) is int and k not in ("revision", "version") or isinstance(v, str) and len(v) == 64:
                        rows.append((x, k))
            walk(doc)
            x, k = rows[-1]
            x[k] = x[k] + 1 if type(x[k]) is int else "f" * 64
        for name in KINDS:
            if name == "capture.json":
                # Process limits and argv are notes. The pin is bound.
                self.fault("chain-n10", name, lambda d: d.update(modelPin="f" * 40), "capture.modelPin")
            else:
                self.fault("chain-n10", name, touch, ".")
            with self.subTest(missing=name):
                path = self.copy("chain-n10")
                (path / name).unlink()
                self.rejected(path, name)
        path = self.copy("chain-n10")
        edit(path, "alignment.json", lambda d: d.update(truncated=True))
        self.rejected(path, "manifest.alignmentHash")

    @native_report.retired(native_report.DOCUMENTS)
    def test_checker_change_rejects(self):
        path = self.copy("two")
        reseal(path, checker="0" * 64)
        self.rejected(path, "checkerDeps")

    @native_report.retired(native_report.DOCUMENTS)
    def test_certificates(self):
        path = self.copy("chain-n10")
        x = loads((path / "instances.json").read_bytes())["instances"][0]
        data = json.loads((path / x["certificate"]).read_bytes())
        data["body"]["rewrite"] += "\n"
        (path / x["certificate"]).write_text(json.dumps(data))
        self.rejected(path, "instances[].certificateSha256")


class KernelReport(unittest.TestCase):
    def setUp(self):
        self.echo = {"old": [0], "new": [1]}
        self.sides = {s: mock.Mock() for s in self.echo}
        for s, side in self.sides.items():
            side.echo.return_value = self.echo[s]
            side.stated.return_value = []
        self.audit = {"composed": ["propext"]}

    def accept(self, *rows):
        output = "\n".join(map(json.dumps, rows))
        return region_program.accepted(output, "source", self.sides, "claim", 7)

    def test_proof_chains_preserve_order_and_application(self):
        self.assertEqual(region_program.append_chain([], 1), "(.nil _)")
        self.assertEqual(region_program.append_chain(["a", "b"], 2), "(a.append (b.append (.nil _ _)))")
        self.assertEqual(region_program.append_chain(["a env"], 4, applied=True), "((a env).append (.nil _ _ _ _))")
        self.assertEqual(region_program.block_spine(2), "(.cons blk_0 (.cons blk_1 (.nil _)))")
        self.assertEqual(region_program.block_spine(1, ""), "(.cons (blk_0) (.nil _))")
        self.assertEqual(region_program.block_spine(1, " env"), "(.cons (blk_0 env) (.nil _))")

    def test_program_digests_use_the_checked_echo(self):
        result = self.accept(self.echo, self.audit)
        self.assertEqual(result, dict(theorem="claim", axioms=["propext"], lean=digest("source"), leanMs=7,
                                      programs={s: digest(v) for s, v in self.echo.items()}))
        for side in self.sides.values():
            side.echo.assert_called_once_with()

    def test_kernel_report_rejections(self):
        for rows in ((self.echo,), (self.audit,), (self.echo, self.echo, self.audit),
                     (self.echo, self.audit, self.audit), (self.echo, {"compiled": []}),
                     (self.echo, {"composed": ["sorryAx"]}), (self.echo, {"composed": {}}),
                     (dict(self.echo, new=[True]), self.audit)):
            with self.subTest(report=rows), self.assertRaises(region_program.Rejected):
                self.accept(*rows)

    def test_memory_evidence_is_required(self):
        echo = dict(self.echo, contract=[], stated={"old": [], "new": []})
        summary = {"summary": [3]}

        def check(*rows):
            run = mock.Mock(returncode=0, stdout="\n".join(map(json.dumps, (*rows, self.audit))))
            with mock.patch.object(region_memory, "run_lean", return_value=(run, 7)):
                return region_memory.checked(("source", self.sides, {"frames": []}, "claim"), "failure", 60)

        self.assertEqual(check(echo, summary)["summary"], [3])
        self.assertNotIn("summary", check(echo))  # Refutations have no summary.
        for rows in ((self.echo,), (dict(echo, contract=[False]),),
                     (dict(echo, stated={"old": [], "new": [[]]}),), (echo, summary, summary)):
            with self.subTest(report=rows), self.assertRaises(region_program.Rejected):
                check(*rows)


class Dependencies(unittest.TestCase):
    """E33: which files make an old certificate stale."""

    def test_every_file_has_one_class(self):
        files = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard", "GMIR", "integration",
                                "region-core"], cwd=fx.ROOT, capture_output=True, text=True, check=True).stdout.split()
        tables = [{str(p.relative_to(dependencies.ROOT)) for p in dependencies.expand(t)}
                  for t in (dependencies.CHECKER, dependencies.SEARCH, dependencies.OTHER)]
        for f in files:
            if (fx.ROOT / f).is_file():
                self.assertEqual(sum(f in t for t in tables), 1, f + " needs one entry in integration/dependencies.py")

    def test_search_change_keeps_a_certificate(self):
        # Hash fresh reads, not the process cache. A parser edit must also
        # invalidate a certificate when a search-only edit would preserve it.
        before = digest(proof.dependencies())
        read = Path.read_bytes
        for name, invalidates in (("gisel", False), ("slices", False), ("symbolic", False),
                                  ("mir_documents", True), ("ir_layout", True), ("lean_bridge", True)):
            path = fx.ROOT / "integration" / (name + ".py")
            with self.subTest(name=name), mock.patch.object(
                    Path, "read_bytes", lambda p: read(p) + (b"# edit" if p == path else b"")):
                self.assertEqual(digest(proof.dependencies()) != before, invalidates)
        for name in ("Driver.cpp", "Driver.h", "RunOptions.cpp", "Translation.cpp",
                     "TextMIR.cpp", "TextMIR.h", "TextCFG.cpp", "TextFrames.cpp", "TextDocuments.cpp",
                     "TextPrinter.cpp", "TextVScale.cpp"):
            path = fx.ROOT / "mir-infra/gmir" / name
            with self.subTest(name=name), mock.patch.object(
                    Path, "read_bytes", lambda p: read(p) + (b"// edit" if p == path else b"")):
                self.assertNotEqual(digest(proof.dependencies()), before)
        search = set(dependencies.digests(dependencies.SEARCH))
        self.assertFalse(search & set(dependencies.checker_files()))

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
