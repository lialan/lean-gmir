"""Strict replay of region evidence. It runs no alignment, search or compiler."""
import hashlib
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

import proof
from mir import Unsupported
from region_graph import Syntax, build_graph, build_profile, embedded_target, flags_of, opcode_table, read_functions
from region_core import check as core
from region_core.binding import BindingError, demand
from region_core.canon import RegionError, digest, expand, sha256
from region_core.contract import RETURNS
from region_core.graph.model import Graph
from worker import HEADER

SIDES = dict(old="before", new="after")
# These pairing fields come from the request. The manifest repeats them.
IDENTITY = ("build", "input", "pipeline", "pass", "passName", "occurrence", "function", "head")


def identity(comparison, pairing):
    return dict({k: pairing.get(k) for k in IDENTITY}, comparison=comparison)


def snapshot_name(ident, side):
    new, old = ident["comparison"].split("_refines_")
    return old if side == "old" else new


def raw_record(function, graph):
    """Describe the original text of the operations that one region covers."""
    def describe(ranges):
        rows = [graph.instrs[i]["origin"] for i in expand(ranges, len(graph.instrs))]
        text = "".join(function["body"][o["line"]]["text"] + "\n" for o in rows)
        return dict(sha256=hashlib.sha256(text.encode()).hexdigest(), types=[o["types"] for o in rows])
    return describe


def project(text, name, side, compiler=None):
    """Parse one snapshot and build the profile and the graph of one function."""
    functions = read_functions(text)
    if name not in functions:
        raise Unsupported("function missing from snapshot: " + name)
    function = functions[name]
    profile = build_profile(function, text, name, compiler)
    return function, profile, Graph(
        build_graph(function, side, sha256(text.encode()), digest(profile),
                    (embedded_target(text)[0]["triple"] or "").partition("-")[0]))


def semantic_profile(old, new):
    if old.loops or new.loops or old.irreducible or new.irreducible:
        return "gmir-loop-u32-v1"
    return "gmir-acyclic-cfg-v1" if len(old.blocks) > 1 or len(new.blocks) > 1 else "gmir-pure-int-v1"


def statement_failure(dag, text, capture, budget):
    """Reproducible pre-solver decisions for the projected GMIR statement."""
    if (capture["captureCompiler"] or {}).get("commit") != HEADER["llvm"]:
        stable = set(opcode_table()["stable"])
        for op, *_ in dag["nodes"]:
            if re.fullmatch(r"G_SEXT_INREG:[1-9][0-9]{0,2}", op) and "G_SEXT_INREG" in stable:
                continue
            if op not in stable:
                return dict(status="UNSUPPORTED", reason="opcode-not-revision-stable", detail=op)
    size, limit = len(text.encode()), budget["limits"]["bytes"]
    if size > limit:
        return dict(status="UNKNOWN", reason="verifier-limit", detail="bytes", actual=size, limit=limit)
    return None


class Adapter:
    """What the strict checker needs to know about GMIR."""
    syntax = Syntax
    statement_failure = staticmethod(statement_failure)
    checker_digest = staticmethod(proof.checker_digest)
    semantic_profile = staticmethod(semantic_profile)

    @staticmethod
    def search_digest():
        from dependencies import search_digest
        return search_digest()

    def check_capture(self, directory, capture, ident):
        from region_capture import pair_check
        for k in IDENTITY:
            demand(capture["pairing"].get(k) == ident.get(k), "capture.pairing." + k)
        demand(capture["modelPin"] == HEADER["llvm"], "capture.modelPin")
        demand(capture["pairCheck"]["status"] != "fail", "capture.pairCheck")
        log = capture["pairing"].get("log")
        if capture["pairCheck"]["status"] == "pass":
            demand(log is not None, "capture.pairing.log")
            passes = capture["pairing"]["pass"].split(",")
            before, after = (self.text(directory, capture, ident, s) for s in ("old", "new"))
            again = pair_check(before, after, self.fetch(directory, log), ident["function"],
                               passes=passes, occurrence=ident["occurrence"])
            demand(again == capture["pairCheck"], "capture.pairCheck")

    def fetch(self, directory, sha):
        from region_capture import fetch
        try:
            return fetch(directory, sha)
        except ValueError as exc:
            raise BindingError("capture.snapshots: " + str(exc)) from exc

    def text(self, directory, capture, ident, side):
        entry = capture["snapshots"].get(snapshot_name(ident, side), {})
        demand("sha256" in entry, "capture.snapshots." + snapshot_name(ident, side), entry.get("missing", ""))
        return self.fetch(directory, entry["sha256"])

    def rebuild(self, directory, capture, ident, side):
        text = self.text(directory, capture, ident, side)
        try:
            function, profile, graph = project(text, ident["function"], side)
        except ValueError as exc:
            raise BindingError(f"graph.{side}.json: {exc}") from exc
        return profile, graph, raw_record(function, graph)

    def function_check(self, composition, graphs, jobs, contract):
        """Render the function-level theorem again and let Lean check it."""
        import region_program
        try:
            return region_program.check(composition, graphs, jobs, contract=contract)
        except (region_program.Rejected, region_program.Unsupported, RegionError) as exc:
            raise BindingError("function.json: " + str(exc)[:600]) from exc

    def refutation_check(self, graphs, inputs, fuel, contract=None):
        """Let the kernel run both functions on the recorded entry state again."""
        import region_program
        try:
            return region_program.check_refutation(graphs, inputs, fuel=fuel, contract=contract)
        except (region_program.Rejected, region_program.Unsupported, RegionError) as exc:
            raise BindingError("refutation.json: " + str(exc)[:600]) from exc

    def replay(self, jobs):
        """Replay every certificate in one fresh process."""
        with tempfile.TemporaryDirectory() as tmp:
            paths = []
            for k, (_, text) in enumerate(jobs):
                paths.append(Path(tmp) / f"{k}.mir")
                paths[-1].write_bytes(text)
            run = subprocess.run([sys.executable, "-E", "-s", "-S", proof.__file__, *paths], timeout=300,
                                 input=b"".join(data for data, _ in jobs), capture_output=True)
        if run.returncode:
            demand(b"Rejected" not in run.stderr, "certificates",
                   run.stderr.decode(errors="replace").strip().splitlines()[-1])
            raise RuntimeError("certificate replay failed: " + run.stderr.decode(errors="replace")[-1200:])
        reply = json.loads(run.stdout)
        for k, v in reply["stats"].items():
            proof.STATS[k] += v
        return reply["results"]


def find(directory):
    """List the evidence directories below one report directory."""
    directory = Path(directory)
    if (directory / "manifest.json").is_file():
        return [directory]
    return sorted(p.parent for p in directory.glob("evidence/*/manifest.json"))


DECISIVE = re.compile(r"(?:CFG_|SLICE_)?(?:PROVED|REFUTED)")


def check_index(directory):
    """The run index may not claim more than its manifests show.

    Return the claim of each evidence path. A decisive status needs a basis:
    the function theorem, the function refutation, or the certificate of the
    older whole-function path. The older path proves the default conclusion only.
    """
    claims = {}
    if not (directory / "run.json").is_file():
        return claims
    for k, x in enumerate(json.loads((directory / "run.json").read_bytes())["manifests"]):
        path = directory / x["path"]
        where = f"{path}: run.json manifests[{k}]"
        if not (path / "manifest.json").is_file():
            raise proof.Rejected(where + ".path")
        data = (path / "manifest.json").read_bytes()
        manifest = json.loads(data)
        if digest(manifest) != x["sha256"]:
            raise proof.Rejected(where + ".sha256")
        bound = manifest.get("contractHash") is not None
        if x["status"] == "REGIONS_PROVED":
            states = [] if not bound else [
                r["status"] for r in json.loads((path / "instances.json").read_bytes())["instances"]]
            if not states or set(states) != {"PROVED"}:
                raise proof.Rejected(where + ".status")
        basis, decisive = x["basis"], bool(DECISIVE.fullmatch(x["status"]))
        if basis not in (None, "regions", "legacy-rewrite", "function-theorem", "function-refutation"):
            raise proof.Rejected(where + ".basis")
        if decisive != (basis in ("legacy-rewrite", "function-theorem", "function-refutation")):
            # A decisive status without a proof, or a proof under a weaker status.
            if decisive or x["status"] != "UNKNOWN":
                raise proof.Rejected(where + ".basis")
        if bound:
            wanted = json.loads((path / "contract.json").read_bytes())["conclusion"]
            if x["conclusion"] != wanted:
                raise proof.Rejected(where + ".conclusion")
        if decisive:
            for name, key, status in (("function-theorem", "functionHash", "PROVED"),
                                      ("function-refutation", "refutationHash", "REFUTED")):
                if basis == name and (x["status"] != status or manifest.get(key) is None):
                    raise proof.Rejected(where + ".status")
            if basis == "legacy-rewrite":
                item = x["legacy"]
                if x["conclusion"] != RETURNS or not item or not x["status"].endswith(item["status"]):
                    raise proof.Rejected(where + ".legacy")
                for name in (item["rewrite"], item["certificate"]):
                    if Path(name).name != name or not (directory / name).is_file():
                        raise proof.Rejected(where + ".legacy")
        claims[str(path)] = x
    return claims


def legacy_jobs(directory, claims, rows, adapter):
    """The certificate of the older path for each row that it decides, with the rewrite built again."""
    from gisel import legacy_obligation
    jobs = {}
    for row in rows:
        x = claims.get(row["evidence"])
        if x is None or x["basis"] != "legacy-rewrite":
            continue
        item, path = x["legacy"], Path(row["evidence"])
        text = (directory / item["rewrite"]).read_bytes()
        # The recorded rewrite must be the one that the snapshots of this function give.
        capture = json.loads((path / "capture.json").read_bytes())
        ident = json.loads((path / "manifest.json").read_bytes())["identity"]
        try:
            again = legacy_obligation(*(adapter.text(path, capture, ident, side) for side in ("old", "new")),
                                      ident["function"])
        except Exception as exc:  # A snapshot that the older path cannot read gives no rewrite.
            raise proof.Rejected(f"{row['evidence']}: run.json legacy.rewrite: {exc}") from exc
        if again is None or again.encode() != text:
            raise proof.Rejected(f"{row['evidence']}: run.json legacy.rewrite is not the rewrite of this function")
        jobs[row["evidence"]] = (item, ((directory / item["certificate"]).read_bytes(), text))
    return jobs


def check_claims(claims, rows, legacy, answers):
    """Compare each claim of the run index with the replayed result of its function."""
    for row in rows:
        x = claims.get(row["evidence"])
        if x is None:
            continue
        function = row.get("function")
        row["claim"] = dict(status=x["status"], basis=x["basis"], conclusion=x["conclusion"])
        for name, status in (("function-theorem", "PROVED"), ("function-refutation", "REFUTED")):
            if x["basis"] == name and DECISIVE.fullmatch(x["status"]) and not (
                    function and function["status"] == status and function["conclusion"] == x["conclusion"]):
                raise proof.Rejected(f"{row['evidence']}: run.json status is not the replayed function result")
        if row["evidence"] in legacy:
            item, job = legacy[row["evidence"]]
            answer = answers[job]
            if answer["status"] != item["status"]:
                raise proof.Rejected(f"{row['evidence']}: run.json legacy.status")
            row["legacy"] = dict(status=item["status"], conclusion=RETURNS, replayed=True, axioms=answer["axioms"])


def check(directory):
    return core.check(directory, Adapter())


def strict(directory):
    """Check each manifest below a directory and list what stays trusted."""
    adapter = Adapter()
    rows, work = [], []
    for path in find(directory):
        try:
            manifest = json.loads((path / "manifest.json").read_bytes())
            if manifest.get("contractHash") is None:
                rows.append(dict(evidence=str(path), status="NO_EVIDENCE", reason="no region evidence was produced"))
                continue
            rows.append(dict(evidence=str(path)))
            work.append((rows[-1], *core.prepare(path, adapter)))
        except (BindingError, ValueError) as exc:
            raise proof.Rejected(f"{path}: {exc}") from exc
    claims = check_index(Path(directory))
    if not rows:
        raise proof.Rejected("no evidence manifest below " + str(directory))
    if not work:
        raise proof.Rejected("no region evidence below " + str(directory))
    # All certificates of the directory share one library check.
    legacy = legacy_jobs(Path(directory), claims, rows, adapter)
    jobs = list(dict.fromkeys([*(job for _, part, _ in work for job in part), *(job for _, job in legacy.values())]))
    try:
        answers = dict(zip(jobs, adapter.replay(jobs) if jobs else [], strict=True))
        for row, part, last in work:
            row.update(last([answers[job] for job in part]))
        check_claims(claims, rows, legacy, answers)
    except BindingError as exc:
        raise proof.Rejected(str(exc)) from exc
    return dict(status="ACCEPTED", manifests=rows, checkerDeps=proof.checker_digest(),
                libraryChecks=proof.STATS["library_check_count"])


__all__ = ["Adapter", "check", "flags_of", "identity", "project", "raw_record", "semantic_profile", "strict"]
