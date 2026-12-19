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

    def refutation_check(self, graphs, inputs, fuel):
        """Let the kernel run both functions on the recorded entry state again."""
        import region_program
        try:
            return region_program.check_refutation(graphs, inputs, fuel=fuel)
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


def check_index(directory):
    """The run index may not claim more than its manifests show."""
    if not (directory / "run.json").is_file():
        return
    for k, x in enumerate(json.loads((directory / "run.json").read_bytes())["manifests"]):
        path = directory / x["path"]
        if not (path / "manifest.json").is_file():
            raise proof.Rejected(f"{path}: run.json manifests[{k}].path")
        data = (path / "manifest.json").read_bytes()
        if digest(json.loads(data)) != x["sha256"]:
            raise proof.Rejected(f"{path}: run.json manifests[{k}].sha256")
        if x["status"] == "REGIONS_PROVED":
            states = [] if json.loads(data).get("contractHash") is None else [
                r["status"] for r in json.loads((path / "instances.json").read_bytes())["instances"]]
            if not states or set(states) != {"PROVED"}:
                raise proof.Rejected(f"{path}: run.json manifests[{k}].status")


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
    check_index(Path(directory))
    if not rows:
        raise proof.Rejected("no evidence manifest below " + str(directory))
    if not work:
        raise proof.Rejected("no region evidence below " + str(directory))
    # All certificates of the directory share one library check.
    jobs = list(dict.fromkeys(job for _, part, _ in work for job in part))
    try:
        answers = dict(zip(jobs, adapter.replay(jobs) if jobs else [], strict=True))
        for row, part, last in work:
            row.update(last([answers[job] for job in part]))
    except BindingError as exc:
        raise proof.Rejected(str(exc)) from exc
    return dict(status="ACCEPTED", manifests=rows, checkerDeps=proof.checker_digest(),
                libraryChecks=proof.STATS["library_check_count"])


__all__ = ["Adapter", "check", "flags_of", "identity", "project", "raw_record", "semantic_profile", "strict"]
