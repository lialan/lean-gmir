"""Strict replay of region evidence. It runs no alignment, search or compiler."""
import hashlib
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

import families
import float_env
import proof
import region_pointer
import verdict
from families import _selected, vectors
from family import Source
from mir import Invalid, Unsupported, partial_text, read_rewrite, require_formats
from region_graph import Syntax, architecture, build_graph, build_profile, derived, flags_of, opcodes, read_functions, resolve_extensions
import region_memory
import region_program
from region_core import check as core
from region_core.binding import BindingError, demand
from region_core.canon import RegionError, digest, expand, sha256
from region_core import contract, evidence, profiles, schema, storage
from region_core.contract import observes_memory
from region_core.graph.model import Graph, content_digest
from worker import HEADER, evaluate_for, run_tree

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


# SIRegisterInfo::getReservedRegs at the model pin. Do not assume that any
# numbered SGPR or VGPR is reserved from its spelling alone. Constant null
# and status-derived sources cannot be treated as arbitrary register bits.
RESERVED = re.compile(
    r"\$(?:sp_reg|fp_reg|mode|m0|(?:exec|flat_scr|xnack_mask|tba|tma)(?:_lo|_hi)?|"
    r"src_(?:(?:shared|private)_(?:base|limit)|flat_scratch_base)(?:_lo|_hi)?|"
    r"ttmp(?:[0-9]|1[0-5])(?:_ttmp(?:[0-9]|1[0-5]))*)"
)


def entry_origins(function, graph, arch):
    """Check physical reads against the entry block, including tuples split across declarations."""
    entry = function["blocks"][0]
    live = {re.sub(r":0x[0-9a-fA-F]+$", "", name) for name in entry.get("liveins", ())}
    properties = function["properties"]
    tracked = ("TracksLiveness" in properties if isinstance(properties, list)
               else properties.get("tracksRegLiveness") == "true")
    # Older untracked dumps omit live-in lists. Their read-before-write set defines the interface.
    check = "liveins" in entry or tracked
    declared = {unit for reg in live for unit in storage.units(reg) or ()}
    result = {}
    for loc in graph.locations:
        result[loc] = contract.origin(loc)
        # Only a checked target expansion can introduce these read-only locations.
        if loc.startswith("$context."):
            continue
        if check and result[loc] == "physicalLiveIn" and (arch or "").startswith(("amdgcn", "amdgpu", "r600")):
            reg, _ = storage.view(loc)
            units = storage.units(reg)
            if reg not in live and not (units and units <= declared) and not RESERVED.fullmatch(reg):
                result[loc] = None
    return result


def target_compiler(pin, compiler, revision, capture):
    """Validate the original target input before any generic step replaces it."""
    build = None
    if capture is not None:
        expected = "pass" if capture["source"] == "paired-replay" else "not-run"
        if (capture["modelPin"] != pin or contract.capture_gaps(capture) or capture["pairCheck"]["status"] != expected
                or capture["source"] not in ("supplied", "same-run", "paired-replay")):
            raise Unsupported("untrusted target capture")
        if compiler is not None and compiler != capture["captureCompiler"]:
            raise Unsupported("inconsistent target compiler identity")
        compiler = capture["captureCompiler"]
        build = capture["pairing"].get("build")
        if compiler is None and (capture["source"] != "supplied" or build is not None):
            raise Unsupported("missing target compiler identity")
    if revision not in (None, pin):
        raise Unsupported("unsupported target compiler revision")
    if compiler is None:
        # A supplied MIR statement has no compiler provenance. The existing
        # SMIN3 model interprets such text at the model pin.
        return None
    commit, header = compiler.get("commit"), compiler.get("vcsRevision")
    if pin not in (commit, header) or commit not in (None, pin) or header not in (None, pin):
        raise Unsupported("unsupported target compiler revision")
    if (not re.fullmatch("[0-9a-f]{64}", compiler.get("sha256") or "")
            or build is not None and build != compiler["sha256"]
            or header and not re.fullmatch("[0-9a-f]{64}", compiler.get("vcsHeaderSHA256") or "")):
        raise Unsupported("inconsistent target compiler identity")
    return compiler


def project(text, name, side, compiler=None, other=None, revision=None, capture=None):
    """Parse one snapshot and build the profile and the graph of one function.

    Generation and strict replay start here, so both read a floating-point bit operation in one way.
    `other()` gives the snapshot of the other side. It decides which objects the two sides share. `revision` is in `family.Source`.
    """
    functions = read_functions(text)
    if name not in functions:
        raise Unsupported("function missing from snapshot: " + name)
    function = functions[name]
    profile = build_profile(function, text, name, compiler)
    blocked = {}
    required = resolve_extensions(function, profile, blocked=blocked)
    extensions = []
    if required or blocked:
        compiler = target_compiler(profile["modelPin"], compiler, revision, capture)
        profile["captureCompiler"] = compiler
        # Signature-only declarations undergo the same target checks. Their
        # opaque instructions cannot participate in a checked expansion.
        for model in required:
            enabled = [op for op in model["operations"] if families.target_operation(op).lean]
            if compiler is None and any(not families.target_operation(op).supplied for op in enabled):
                raise Unsupported("missing target compiler identity")
            if enabled:
                extensions.append(dict(model, operations=enabled))
    source = Source(text, name, side, other, revision)
    graph = build_graph(function, side, sha256(text.encode()), digest(profile), architecture(text), source)
    if blocked:
        for ins in graph["instrs"]:
            op = ins["opKey"].split(" ")[0]
            if op in blocked:
                ins["effects"]["unknowns"].insert(0, f"target-model: {op}: {blocked[op]}")
    keys = opcodes(graph)       # A hook can change the graph in place.
    for family in families.FAMILIES:
        if family.project:
            graph = family.project(graph, source)
    if extensions:
        graph, axioms = families.checked_expansion(graph, function, extensions, compiler or revision, source)
    projected = Graph(derived(graph, keys))
    projected.available_extensions = families.available_extensions()
    projected.extensions = extensions
    projected.expansion_axioms = axioms if extensions else set()
    projected.entry_origins = entry_origins(function, projected, architecture(text))
    return function, profile, projected


def semantic_profile(old, new):
    """The name of the semantics of a pair. With a memory effect it also names the memory model."""
    for family in families.FAMILIES:
        if family.pair:
            family.pair(old, new)
    memory = any(region_memory.has_effect(g.doc) or region_memory.has_pointer(g.doc) for g in (old, new))
    return profiles.profile_name(memory, region_memory.PROFILE)


def revision(capture):
    """The LLVM commit of the compiler that the capture names, or None."""
    return (capture["captureCompiler"] or {}).get("commit")


def statement_failure(dag, text, capture, budget):
    """Reproducible pre-solver decisions for the projected GMIR statement."""
    if revision(capture) != HEADER["llvm"]:
        for op, *_ in dag["nodes"]:
            if op == "not":
                op = "G_XOR"
            if not families.exact(op) or not families.split(op)[0].stable:
                return dict(status="UNSUPPORTED", reason="opcode-not-revision-stable", detail=op)
    size, limit = len(text.encode()), budget["limits"]["bytes"]
    if size > limit:
        return dict(status="UNKNOWN", reason="verifier-limit", detail="bytes", actual=size, limit=limit)
    return None


def context_failure(text, capture, budget):
    """`statement_failure` for a contextual statement (region_facts.py). Its definitions can add operations to the region."""
    names = re.findall(r"^%\S+ = (?:[a-z]+ )*([A-Z][A-Z0-9_]*)", text, re.M)
    return statement_failure(dict(nodes=[]), text, capture, budget) or (
        next((dict(status="UNSUPPORTED", reason="opcode-not-revision-stable", detail=x) for x in names
              if x not in families.OPERATIONS or not families.OPERATIONS[x].stable), None)
        if revision(capture) != HEADER["llvm"] else None)


class Adapter:
    """What the strict checker needs to know about GMIR. One instance serves one replay run.

    Certificates, function claims and target expansions share one library
    audit. A replay with only target expansions also needs that audit.
    """
    syntax = Syntax
    statement_failure = staticmethod(statement_failure)
    context_failure = staticmethod(context_failure)
    checker_digest = staticmethod(proof.checker_digest)
    semantic_profile = staticmethod(semantic_profile)

    @staticmethod
    def memory(old, new, profiles):
        try:
            return region_memory.contract(old.doc, new.doc, profiles)
        except region_program.Unsupported as exc:
            raise BindingError("contract.memory: " + str(exc)) from exc

    placement = staticmethod(region_pointer.placement)

    def __init__(self):
        self.audited = False
        self.expanded = False

    def audit(self):
        if not self.audited:
            try:
                proof.check_library("", replaying=True)
            except proof.Rejected as exc:
                raise BindingError(str(exc)) from exc
            self.audited = True

    @staticmethod
    def search_digest():
        from dependencies import search_digest
        return search_digest()

    def check_capture(self, directory, capture, ident):
        from region_capture import pair_check, valid_pair_status
        for k in IDENTITY:
            demand(capture["pairing"].get(k) == ident.get(k), "capture.pairing." + k)
        demand(capture["modelPin"] == HEADER["llvm"], "capture.modelPin")
        demand(valid_pair_status(capture, ident["comparison"]), "capture.pairCheck")
        if capture["source"] == "paired-replay":
            log = capture["pairing"]["log"]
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
            function, profile, graph = project(
                text, ident["function"], side,
                other=lambda: self.text(directory, capture, ident, "new" if side == "old" else "old"),
                revision=revision(capture), capture=capture)
        except (ValueError, region_program.Unsupported) as exc:
            raise BindingError(f"graph.{side}.json: {exc}") from exc
        if graph.extensions:
            self.expanded = True
        return profile, graph, raw_record(function, graph)

    def function_check(self, composition, graphs, jobs, contract, capture):
        """Render the function-level theorem again and let Lean check it."""
        self.audit()
        try:
            if observes_memory(contract):
                demand("summary" in composition, "memory.json: no summary of the memory effects")
                return region_memory.check(composition, graphs, contract, jobs)
            if vectors.joint.applies(composition):
                unstable = vectors.joint.unstable(graphs, revision(capture))
                demand(not unstable, "composition.jointReturn", f"opcode-not-revision-stable: {unstable}")
            return region_program.check(composition, graphs, jobs, contract=contract)
        except (region_program.Rejected, region_program.Unsupported, RegionError) as exc:
            raise BindingError("function.json: " + str(exc)[:600]) from exc

    @staticmethod
    def context_check(composition, graphs, regions):
        """Each contextual step belongs to the region that it names."""
        import region_context
        import region_program
        try:
            region_context.owned(composition, graphs, regions)
        except (region_program.Unsupported, RegionError) as exc:
            raise BindingError("composition.contexts[].region: " + str(exc)[:600]) from exc

    def recorded_refutation(self, graphs, record, contract, manifest):
        """Bind the replay entry to the manifest verified by region_core.check.prepare."""
        demand(digest(record) == manifest["refutationHash"], "manifest.refutationHash")
        inputs = record["inputs"]
        return evaluate_for("replay-witness", inputs, lambda: self.refutation_check(
            graphs, inputs, record["ends"], contract, record.get("memory")))

    def refutation_check(self, graphs, inputs, ends, contract, memory=None):
        """Let the kernel check the recorded ending of both functions again."""
        self.audit()
        try:
            if observes_memory(contract):
                return region_memory.check_refutation(graphs, inputs, ends, memory, contract)
            return region_program.check_refutation(graphs, inputs, ends, contract)
        except (region_program.Rejected, region_program.Unsupported, RegionError) as exc:
            raise BindingError("refutation.json: " + str(exc)[:600]) from exc

    def replay(self, jobs):
        """Replay every certificate in one fresh process. That process checks the library first."""
        with tempfile.TemporaryDirectory() as tmp:
            paths = []
            for k, (_, text) in enumerate(jobs):
                paths.append(Path(tmp) / f"{k}.mir")
                paths[-1].write_bytes(text)
            run = run_tree([sys.executable, "-E", "-s", "-S", proof.__file__, *paths],
                           timeout=proof.replay_limit(len(jobs)), input=b"".join(data for data, _ in jobs),
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if run.returncode:
            demand(b"Rejected" not in run.stderr, "certificates",
                   run.stderr.decode(errors="replace").strip().splitlines()[-1])
            raise RuntimeError("certificate replay failed: " + run.stderr.decode(errors="replace")[-1200:])
        reply = json.loads(run.stdout)
        for k, v in reply["stats"].items():
            proof.STATS[k] += v
        self.audited = True
        return reply["results"]


def find(directory):
    """List the evidence directories below one report directory."""
    directory = Path(directory)
    if (directory / "manifest.json").is_file():
        return [directory]
    return sorted(p.parent for p in directory.glob("evidence/*/manifest.json"))


def function_key(request, graphs):
    """Keep semantic inputs, excluding the original dump and its source locations."""
    return digest(dict(request, checkerDeps=proof.checker_digest(),
                       graphs={side: content_digest(g) for side, g in graphs.items()}))


def check_unbound(path, manifest):
    """Check a record without a contract. It states no result, but it names its capture and the trust of it."""
    schema.check(manifest, "EvidenceManifest/v1")
    schema.check(manifest["budget"], "Budget/v2")
    capture = evidence.read(path, "capture.json", "Capture/v1")
    demand(digest(capture) == manifest["captureHash"], "manifest.captureHash")
    core.check_trust(capture, manifest)
    for k in IDENTITY:
        demand(capture["pairing"].get(k) == manifest["identity"].get(k), "capture.pairing." + k)
    # Only a record with a contract can have a region or a claim about the function.
    for k in ("alignmentHash", "coverageHash", "relationHash", "instancesHash", "compositionHash", "functionHash",
              "refutationHash", "memoryHash", "regionsHash", "proofRoot"):
        demand(manifest[k] is None, "manifest." + k, "a record without a contract")
    demand(not manifest["regionHashes"] and manifest["trust"]["binding"] == "python-checked", "manifest.trust.binding",
           "a record without a contract")


def check_index(directory):
    """Bind every indexed claim to exactly one manifest."""
    if (directory / "manifest.json").is_file():
        demand(not (directory / "run.json").exists(), "ambiguous evidence root")
        return {}
    demand((directory / "run.json").is_file(), "missing run.json")
    run = schema.check(json.loads((directory / "run.json").read_bytes()), "RunIndex/v1")
    paths = set(find(directory))
    claims = {}
    for k, x in enumerate(run["manifests"]):
        path = directory / x["path"]
        where = f"{path}: run.json manifests[{k}]"
        demand(path in paths and str(path) not in claims, where + ".path")
        claims[str(path)] = x
        manifest = json.loads((path / "manifest.json").read_bytes())
        demand(digest(manifest) == x["sha256"], where + ".sha256")
        demand(x["direction"] == contract.DIRECTION, where + ".direction")
        if manifest["schema"] == "RegionStatement/v1":
            demand(dict(manifest["claim"], sha256=digest(manifest)) == x, where + ".claim")
            continue
        ident = manifest["identity"]
        for field in ("comparison", "function", "input", "pass", "occurrence"):
            expected = ident[field]
            if field == "occurrence":
                expected = expected or 0
            if field == "input":
                expected = str(expected)
            demand(x[field] == expected, where + "." + field)
        bound = manifest.get("contractHash") is not None
        if bound:
            request = json.loads((path / "contract.json").read_bytes())
            graphs = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
            demand(x["conclusion"] == request["conclusion"], where + ".conclusion")
            demand(x["semanticKey"] == function_key(request, graphs), where + ".semanticKey")
            if (x.get("reason") or "").partition(":")[0] == "nondeterministic-value":
                demand(x["reason"] == float_env.unresolved(graphs), where + ".reason")
            # A selected block has a direct function proof even for an identity mapping.
            same = graphs["new"]["schema"] != _selected.BLOCK and len({
                content_digest(dict(g, side="")) for g in graphs.values()}) == 1
            hidden = same and contract.hidden_change(request, graphs.values())
            demand((x["status"] == "NO_GMIR_CHANGE") == (same and not hidden), where + ".status")
            if hidden:
                demand((x["status"], x["reason"]) == ("UNSUPPORTED", hidden), where + ".status")
            decided = [s for s, k in (("PROVED", "functionHash"), ("REFUTED", "refutationHash")) if manifest.get(k)]
            capture = json.loads((path / "capture.json").read_bytes())
            if not same and contract.capture_gaps(capture):
                # The dump format itself may have changed, so no verdict may rest on this capture.
                demand(x["status"] in ("UNKNOWN", "UNSUPPORTED"), where + ".status")
            elif decided:
                demand([x["status"]] == decided, where + ".status")
        else:
            demand(x["semanticKey"] is None, where + ".semanticKey")
            demand(x["status"] in ("UNSUPPORTED", "INVALID_INPUT", "UNKNOWN"), where + ".status")
            if contract.capture_gaps(json.loads((path / "capture.json").read_bytes())):
                demand(x["status"] != "INVALID_INPUT", where + ".status")
        if x["status"] == "REGIONS_REFUTED":
            demand(bound and any(r["status"] == "REFUTED" for r in
                                 json.loads((path / "instances.json").read_bytes())["instances"]), where + ".status")
        if x["status"] == "REGIONS_PROVED":
            states = [] if not bound else [
                r["status"] for r in json.loads((path / "instances.json").read_bytes())["instances"]]
            demand(set(states) == {"PROVED"}, where + ".status")
        required = {"PROVED": ("function-theorem", "functionHash"),
                    "REFUTED": ("function-refutation", "refutationHash")}
        if x["status"] in required:
            basis, key = required[x["status"]]
            demand(x["basis"] == basis, where + ".basis")
            demand(bound and manifest.get(key), where + ".status")
        else:
            demand(x["basis"] in (None, "regions"), where + ".basis")
            demand(x["status"] in ("REGIONS_PROVED", "REGIONS_REFUTED", "UNKNOWN", "UNSUPPORTED",
                                   "NO_GMIR_CHANGE", "INVALID_INPUT"), where + ".status")
    demand(set(claims) == set(map(str, paths)), "run.json incomplete index")
    return claims


def prepare_statement(directory, manifest):
    """Reconstruct the exact local obligation without calling search."""
    entry = manifest["claim"]
    demand(entry["comparison"] == "target_refines_source" and entry["direction"] == contract.DIRECTION
           and entry["conclusion"] in ("rewrite_refinement", "equivalence"), "statement conclusion")
    demand(manifest["checkerDeps"] == proof.checker_digest(), "statement checkerDeps")
    rewrite = manifest["rewrite"]
    demand(re.fullmatch("[0-9a-f]{64}\\.mir", rewrite), "statement rewrite")
    text = (directory / rewrite).read_bytes()
    demand(sha256(text) + ".mir" == rewrite, "statement rewrite hash")
    try:
        if partial_text(text.decode()):
            raise Unsupported("unspecified-result")     # As in `verify_batch`.
        require_formats(text.decode())
        names, dag, layout = read_rewrite(text.decode())
        key = proof.semantic_key(dag, layout, entry["conclusion"])
        status = "UNKNOWN"
        if entry["conclusion"] == "equivalence" and any(
                isinstance(o, Unsupported) for o in proof.obligations((text.decode(), names, dag, layout))):
            status = "UNSUPPORTED"
    except (Unsupported, Invalid) as exc:
        key = None
        status = "UNSUPPORTED" if isinstance(exc, Unsupported) else "INVALID_INPUT"
    demand(entry["semanticKey"] == key, "statement semanticKey")
    cert = manifest["certificate"]
    if cert is None:
        demand(entry["basis"] is None and entry["status"] == status and manifest["certificateHash"] is None,
               "unproved statement")
        return []
    demand(key and entry["basis"] == "region-certificate" and cert == rewrite[:-4] + ".gmir",
           "statement basis")
    raw = (directory / cert).read_bytes()
    demand(sha256(raw) == manifest["certificateHash"], "statement certificateHash")
    return [(raw, text)]


def check(directory):
    manifest = evidence.read(directory, "manifest.json", "EvidenceManifest/v1")
    if manifest["protocols"].get("graph.new.json") == f"{_selected.BLOCK}#{schema.load(_selected.BLOCK)[0]}":
        _, finish = _selected.prepare_evidence(Path(directory), Adapter())
        return finish([])
    adapter = Adapter()
    result = core.check(directory, adapter)
    if adapter.expanded:
        adapter.audit()
    return result


def strict(directory):
    """Replay all indexed function and local claims with one library audit."""
    try:
        return replay_directory(Path(directory))
    except (RegionError, ValueError, KeyError, TypeError, OSError) as exc:
        raise proof.Rejected(str(exc)) from exc


def replay_directory(directory):
    adapter = Adapter()
    # The counter belongs to the process. The answer reports the checks of this replay only.
    checks_before = proof.STATS["library_check_count"]
    rows, work, statements = [], [], []
    for path in find(directory):
        try:
            manifest = json.loads((path / "manifest.json").read_bytes())
            row = dict(evidence=str(path))
            rows.append(row)
            if manifest["schema"] == "RegionStatement/v1":
                part = prepare_statement(path.parent.parent, manifest)
                statements.append((row, part, manifest["claim"]))
            elif manifest.get("contractHash") is None:
                check_unbound(path, manifest)
                row.update(status="NO_EVIDENCE", reason="no region evidence was produced")
            elif manifest["protocols"].get("graph.new.json") == f"{_selected.BLOCK}#{schema.load(_selected.BLOCK)[0]}":
                work.append((row, *_selected.prepare_evidence(path, adapter)))
            else:
                work.append((row, *core.prepare(path, adapter)))
        except (BindingError, ValueError) as exc:
            raise proof.Rejected(f"{path}: {exc}") from exc
    claims = check_index(directory)
    if not rows:
        raise proof.Rejected("no evidence manifest below " + str(directory))
    if not work and not any(part for _, part, _ in statements):
        raise proof.Rejected("no region evidence below " + str(directory))
    jobs = list(dict.fromkeys(job for _, part, _ in work + statements for job in part))
    answers = dict(zip(jobs, adapter.replay(jobs) if jobs else [], strict=True))
    # Certificate replay already audited the library if there were any jobs.
    if adapter.expanded:
        adapter.audit()
    for row, part, last in work:
        row.update(last([answers[job] for job in part]))
    for row, part, entry in statements:
        if part:
            answer = answers[part[0]]
            if entry["conclusion"] == "equivalence":
                demand(answer.get("goal") == "equivalence", "statement certificate goal")
            elif answer.get("goal") == "equivalence":
                # A two-direction certificate also binds its forward component.
                answer = answer["forward"]
            demand(answer["status"] == entry["status"], "statement status")
        row.update(status="ACCEPTED" if part else "NO_EVIDENCE", scope="ValueSlice")
    for row in rows:
        x = claims.get(row["evidence"])
        if x is None:
            continue
        row["claim"] = {k: x[k] for k in ("status", "basis", "conclusion")}
        if (x.get("reason") or "").startswith("nondeterministic-value: "):
            row["reason"] = x["reason"]
        if x["basis"] in ("function-theorem", "function-refutation"):
            function = row.get("function")
            demand(function and function["status"] == x["status"] and function["conclusion"] == x["conclusion"],
                   "run.json status is not the replayed function result")
    # The verdict comes from the replayed claims. Nothing here reads report.json.
    extra = dict(summary=verdict.summary(claims.values(), "indexed claims")) if claims else {}
    return dict(status="ACCEPTED", **extra, manifests=rows, checkerDeps=proof.checker_digest(),
                libraryChecks=proof.STATS["library_check_count"] - checks_before)


__all__ = ["Adapter", "check", "flags_of", "identity", "project", "raw_record", "semantic_profile", "strict"]
