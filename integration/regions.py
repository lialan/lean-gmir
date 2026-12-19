"""Region path of `gmir diff --forward`, `gmir pass` and `gmir offline`."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import resource
import sys
import time

import proof
import region_capture
import region_chunks
import region_compose
import region_program
import region_rank
from dependencies import search_digest
from mir import Invalid, Unsupported
from region_graph import Syntax, opcode_table
from region_replay import identity, project, raw_record, semantic_profile, statement_failure
from region_semantics import Semantics
from region_core import binding, contract, evidence, instances, proofplan, schema, statement
from region_core.alignment import align
from region_core.canon import RegionError, canonical, digest, sha256
from region_core.discovery import discover
from region_core.exec import Unsupported as NotExecutable
from region_core.exec import check_statement, differential
from region_core.graph.model import content_digest
from region_core.keys import locate_changes
from region_core.planner import Planner
from region_core.relations import duties_of
from region_core.store import ProofCache

DECISIVE = re.compile(r"(?:CFG_|SLICE_)?(?:PROVED|REFUTED)")
STAGES = ("parse_ms", "graph_ms", "seeds_ms", "differential_ms", "align_ms", "closure_ms", "discover_ms", "vc_ms",
          "cache_ms", "prove_ms", "binding_ms", "capture_ms", "compose_ms", "records_ms", "evidence_ms")
# Measured design choice of task 1.0. See region-core/README.md.
TRANSPORT = "kernel-chunks"


def transport():
    """`kernel-chunks` unless the command asked for the compiled development mode."""
    name = os.environ.get("GMIR_TRANSPORT", TRANSPORT)
    if name not in ("kernel-chunks", "compiled-checker"):
        raise RuntimeError("unknown GMIR_TRANSPORT " + name)
    return name
def conclusion():
    """The default conclusion unless the command asked for `total_on_admissible_inputs`."""
    name = os.environ.get("GMIR_CONCLUSION", contract.RETURNS)
    if name not in (contract.RETURNS, contract.TOTAL):
        raise RuntimeError("unknown GMIR_CONCLUSION " + name)
    return name


COMPOSERS = int(os.environ.get("GMIR_COMPOSERS", "4"))


class Clock:
    """Accumulated stage times. A stage that never ran stays null."""

    def __init__(self):
        self.start = time.monotonic()
        self.stages = dict.fromkeys(STAGES)
        self.cpu_ms = dict.fromkeys(STAGES)
        self.current = []
        self.retries, self.retry_seconds = 0, 0.0

    @staticmethod
    def cpu():
        own, child = (resource.getrusage(k) for k in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
        return own.ru_utime + own.ru_stime + child.ru_utime + child.ru_stime

    def __call__(self, name):
        self.current.append((name, time.monotonic(), self.cpu()))
        return self

    def __enter__(self):
        return self

    def __exit__(self, *_):
        name, start, cpu = self.current.pop()
        self.cpu_ms[name] = (self.cpu_ms[name] or 0) + 1000 * (self.cpu() - cpu)
        self.stages[name] = (self.stages[name] or 0) + 1000 * (time.monotonic() - start)

    def row(self, command):
        own, child = (resource.getrusage(k) for k in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
        fields = {k: None if v is None else round(v) for k, v in self.stages.items()}
        ran = proof.STATS["lean_processes"] > 0
        fields.update(
            stage_cpu_ms={k: None if v is None else round(v) for k, v in self.cpu_ms.items()},
            replay_ms=None, library_check_ms=proof.STATS["library_check_ms"] if ran else None,
            library_check_count=proof.STATS["library_check_count"], lean_processes=proof.STATS["lean_processes"],
            lean_import_ms=None, lean_elab_ms=proof.STATS["lean_elab_ms"] if ran else None,
            cpu_user_ms=round(1000 * (own.ru_utime + child.ru_utime)),
            cpu_sys_ms=round(1000 * (own.ru_stime + child.ru_stime)), child_max_rss_kb=rss_bytes(child) // 1024,
            peak_rss_bytes=rss_bytes(own), retry_count=self.retries,
            retry_wall_ms=round(self.retry_seconds * 1000),
            verify_wall_ms=round(1000 * (time.monotonic() - self.start)), load_avg=[f"{x:.2f}" for x in os.getloadavg()],
            cpu_count=os.cpu_count(), lean_num_threads=int(os.environ.get("LEAN_NUM_THREADS", "4")))
        return schema.stamp("Timing/v1", command=command, **fields)


def rss_bytes(usage):
    """Peak memory of one rusage record. Only Darwin counts it in bytes."""
    return usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)


def line_seeds(before, after, trusted):
    left, right = (Counter(region_capture.instruction_lines(f)) for f in (before, after))
    return dict(status="used" if trusted else "ignored", old=sum((left - right).values()),
                new=sum((right - left).values()))


def evaluate(dag):
    try:
        return check_statement(dag, Semantics)
    except NotExecutable:
        return None


class Case:
    """One function of one pass instance, from raw text to evidence files."""

    def __init__(self, texts, name, capture, comparison, used_budget, clock, *, providers=None):
        self.texts, self.name, self.capture, self.comparison = texts, name, capture, comparison
        self.budget, self.clock, self.providers = used_budget, clock, providers
        self.reason, self.problem = None, "UNSUPPORTED"
        self.files, self.local = {"capture.json": capture}, {}
        self.identity = identity(comparison, capture["pairing"])
        self.planner = self.witness = self.relations = self.function = self.composed = self.refuted = None
        self.sampled = 0
        self.attempts, self.rounds, self.release = [], [], []
        self.unchanged = False
        try:
            self.prepare()
        except Invalid as exc:
            # One malformed function ends its own row and no other.
            self.planner, self.reason, self.problem = None, str(exc), "INVALID_INPUT"
        except (Unsupported, RegionError) as exc:
            self.planner, self.reason = None, str(exc)

    def prepare(self):
        clock = self.clock
        graphs, self.functions, self.profiles = [], [], []
        with clock("parse_ms"):
            for side, text in zip(("old", "new"), self.texts, strict=True):
                function, profile, graph = project(text, self.name, side)
                self.functions.append(function)
                self.profiles.append(profile)
                self.files.update({f"profile.{side}.json": profile, f"graph.{side}.json": graph.doc})
                graphs.append(graph)
        self.old, self.new = old, new = graphs
        with clock("graph_ms"):
            self.unchanged = content_digest(dict(old.doc, side="")) == content_digest(dict(new.doc, side=""))
            self.contract = contract.build(old, new, self.profiles, semantic_profile(old, new),
                                           conclusion=conclusion())
            self.files["contract.json"] = self.contract
        with clock("seeds_ms"):
            trusted = self.capture["source"] == "same-run" or self.capture["pairCheck"]["status"] == "pass"
            self.files["seeds.json"] = locate_changes(old, new, digest(self.contract),
                                                      line_seeds(*self.functions, trusted))
        banks = []
        if not self.unchanged:
            with clock("differential_ms"):
                banks = self.sample(self.budget["differentialInputs"])
        with clock("align_ms"):
            plans = align(old, new, self.contract, self.files["seeds.json"], self.budget,
                          providers=[*(self.providers or ()), *banks])
        with clock("closure_ms"):
            self.planner = p = Planner(old, new, self.contract, self.budget, plans, evaluate, self.witness)
            if self.witness:
                p.log("differential", source="data", witness=dict(self.witness, inputs={
                    k: str(v) for k, v in self.witness["inputs"].items()}, old=str(self.witness["old"]),
                    new=str(self.witness["new"])), detail="entryWitness")
            p.prepare()
            clock.retries += p.retries
            clock.retry_seconds += p.retry_seconds
        self.banks = banks
        self.assemble()

    def assemble(self):
        """Regions, relations and local statements of the plan that the planner holds now."""
        clock, p, old, new, banks = self.clock, self.planner, self.old, self.new, self.banks
        self.regions, self.statements = p.closed.regions, p.closed.statements
        with clock("discover_ms"):
            self.relations, notes = discover(p.plan, self.regions, old, new, self.contract, self.budget, banks)
            for x in notes:
                p.log("discover", failure=x["failure"], at=x["at"], source="data", witness=x["witness"])
        self.files["alignment.json"], self.files["coverage.json"] = p.plan.doc, p.closed.coverage
        with clock("vc_ms"):
            self.texts_of, self.skipped = {}, {}
            coverage_hash, duties = digest(p.closed.coverage), duties_of(self.relations)
            for r in self.regions:
                r["coverageRef"] = coverage_hash
                r["obligationIds"] = duties.get(r["id"], [])
                if r["id"] in p.closed.failures:
                    continue
                dag = self.statements[r["id"]]["dag"]
                text = statement.render(dag, Syntax)
                if failure := statement_failure(dag, text, self.capture, self.budget):
                    p.closed.failures[r["id"]] = failure["status"], failure["reason"], failure["detail"]
                    self.skipped[r["id"]] = failure
                    continue
                self.texts_of[r["id"]] = text

    def sample(self, count):
        """Run both functions on shared inputs. The result is never trusted."""
        try:
            found = differential(self.old, self.new, self.contract, Semantics, count, limit=4000)
        except NotExecutable:
            return []
        self.witness, self.sampled = found["witness"], found["completed"]
        return found["banks"]

    def goals(self):
        return list(self.texts_of.items()) if self.planner else []

    def key(self, rid):
        return statement.statement_key(self.statements[rid]["dag"], self.contract["direction"],
                                       self.contract["conclusion"], proof.checker_digest())

    def settle(self, answers):
        """Attach proof results, check each binding and fill the region rows."""
        self.rows = []
        if not self.planner:
            return
        failures = self.planner.closed.failures
        records = []
        refuted = any(answers[t]["status"] == "REFUTED" for t in self.texts_of.values())
        if refuted and not self.witness:
            # Try to lift a local counterexample to inputs of the function.
            self.sample(4 * self.budget["differentialInputs"])
            self.planner.witness = self.witness
            self.planner.log("lift", source="data", detail="found" if self.witness else "not found")
        with self.clock("binding_ms"):
            relation, problem = None, None
            try:
                binding.check_function(self.old, self.new, self.contract, self.planner.plan.doc,
                                       self.files["coverage.json"], self.regions)
                relation = binding.relate(self.old, self.new, self.planner.plan.doc, self.files["coverage.json"])
            except binding.BindingError as exc:
                problem = str(exc)
            describe = [raw_record(f, g) for f, g in zip(self.functions, (self.old, self.new))]
            for r in self.regions:
                dag = self.statements[r["id"]]["dag"]
                ops = [sum(b - a for a, b in r[s]["coveredIds"]) for s in ("source", "target")]
                row = dict(id=r["id"], scope="ValueSlice", statementKey=self.key(r["id"]), instanceKey=None, oldOps=ops[0],
                           newOps=ops[1], reason=None)
                self.rows.append(row)
                skip = self.skipped.get(r["id"])
                if r["id"] in failures:
                    row["status"], row["reason"], limit = failures[r["id"]]
                    if limit:
                        row["limit"] = limit
                    if not skip:
                        continue
                    answer = dict(status=skip["status"], rewrite=None)
                else:
                    answer = answers[self.texts_of[r["id"]]]
                certificate = answer.get("certificate")
                x = instances.record(
                    r, dag, self.contract, checker_deps=proof.checker_digest(), search_deps=search_digest(),
                    raw=dict(old=describe[0](r["source"]["coveredIds"]), new=describe[1](r["target"]["coveredIds"])),
                    rewrite=answer["rewrite"], status=answer["status"], certificate=certificate,
                    certificate_sha=answer.get("certificateSHA256"), failure=skip)
                records.append(x)
                row["instanceKey"] = x["instanceKey"]
                if not skip:
                    row["status"], row["reason"] = self.planner.settle(r, answer["status"])
                if answer["status"] == "REFUTED":
                    row["counterexample"] = answer["counterexample"]
                    slot = answer["counterexample"]["output"]
                    row["failingOutputs"] = [k for k, o in enumerate(r["exits"][0]["outputs"]) if o["slot"] == slot]
                if row["reason"] is None and "reason" in answer:
                    row["reason"] = answer["reason"]
                try:
                    if problem:
                        raise binding.BindingError(problem)
                    binding.check_binding(self.old, self.new, self.contract, relation, r, x, Syntax)
                except binding.BindingError as exc:
                    row.update(status="UNKNOWN", reason="binding: " + str(exc))
        with self.clock("records_ms"):
            self.files["relations.json"] = self.relations
            self.files["regions.json"] = schema.stamp("RegionSet/v1", regions=self.regions)
            self.files["instances.json"] = instances.document(records)
            self.files["proof-plan.json"] = proofplan.build(
                self.planner.plan.doc, self.contract, self.files["coverage.json"], self.regions, self.relations, records)
        self.attempts = self.planner.attempts
        self.records = records

    def compose(self, batch):
        """Try the theorem about the whole function. Lean decides it.

        A failure changes nothing: the row stays at its region-level status
        and carries the reason.
        """
        self.function = self.composed = self.refuted = None
        self.release = []
        if self.planner and self.witness and not self.unchanged:
            self.refute()
            return
        if not self.planner or self.summary()[0] != "REGIONS_PROVED":
            return
        records = self.files["instances.json"]["instances"]
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        compiled = transport() != "kernel-chunks"
        try:
            if not all(x["status"] == "PROVED" for x in records) or len(records) != len(self.regions):
                raise region_compose.Failure("a region has no certificate")
            doc = region_compose.compose(graphs, self.files["coverage.json"], records)
            if self.contract["conclusion"] == contract.TOTAL:
                # The total conclusion also needs old-side termination. Without a rank the row stays as it is.
                doc["conclusion"] = contract.TOTAL
                doc["termination"] = region_rank.certificate(
                    region_program.program(graphs["old"]), region_program.admissible(self.contract))
            doc = schema.check(doc, "Composition/v1")
            jobs = {x["certificate"]: ((batch / x["certificate"]).read_bytes(), (batch / x["rewrite"]).read_bytes())
                    for x in records}
            if compiled:
                # Screening only. Compiled code is in its trusted base, so the row is never PROVED.
                seen = region_program.check_compiled(doc, graphs, jobs, contract=self.contract)
                self.function = dict(status="REGIONS_PROVED", reason="compiled-transport", compiledCheck="pass",
                                     leanMs=seen["leanMs"], nativeAxioms=seen["nativeAxioms"])
                self.planner.log("compose", detail="compiled-transport")
                return
            if (cached := os.environ.get("GMIR_CHUNK_CACHE")) and "blockOrder" not in doc:
                # Opt-in incremental mode: the same theorem, built as modules with an .olean cache.
                checked = region_chunks.check_cached(doc, graphs, jobs, cached, contract=self.contract)
            else:
                checked = region_program.check(doc, graphs, jobs, contract=self.contract)
        except (region_rank.NoRank, region_compose.Failure, region_program.Unsupported, region_program.Rejected, RegionError) as exc:
            limit = str(exc).startswith("verifier-limit")
            self.release = list(getattr(exc, "release", ()))
            # Past the budget the kernel-only mode reports UNKNOWN. It never falls back to compiled code.
            self.function = dict(status="UNKNOWN" if limit and not compiled else "REGIONS_PROVED",
                                 reason=("" if limit else "compiled-transport: " if compiled else "composition: ")
                                 + str(exc)[:400])
            # The composer names the kind of its failure. Anything else asks for a stronger fact.
            named = exc.args[0] if isinstance(exc, region_compose.Failure) and exc.args and exc.args[0] in (
                "need-weaker-interface", "need-stronger-fact", "try-other-cut") else "need-stronger-fact"
            self.planner.log("compose", failure="verifier-limit" if limit else named,
                             source="structure", detail=str(exc)[:400])
            return
        except Exception as exc:  # The proposal is optional. A fault in it may not stop the run.
            self.function = dict(status="REGIONS_PROVED", reason=f"composition: internal: {type(exc).__name__}: {exc}"[:400])
            self.planner.log("compose", failure="verifier-limit", detail=self.function["reason"])
            return
        self.planner.log("compose", detail=checked["theorem"])
        self.files["composition.json"] = doc
        self.files["function.json"] = schema.check(schema.stamp(
            "FunctionProof/v1", theorem=checked["theorem"], axioms=checked["axioms"], lean=checked["lean"],
            programs=checked["programs"], composition=digest(doc), graphs={s: digest(graphs[s]) for s in graphs},
            contractHash=digest(self.contract), conclusion=self.contract["conclusion"]), "FunctionProof/v1")
        # The theorem resolves the loop duties and each node of the proof plan.
        from region_core.graph.loopdoc import loop_records, obligations
        from region_core.graph.relate import pairs_of
        plan, covered = self.planner.plan.doc, self.files["coverage.json"]
        # Each duty names the part of the checked composition that resolves it.
        self.relations["obligations"] = obligations(
            loop_records(self.old, self.new, plan, pairs_of(covered["contextBlocks"], self.old, self.new)),
            plan, self.old, self.new, self.regions, self.contract["conclusion"], composition=doc)
        self.files["relations.json"] = self.relations
        self.files["proof-plan.json"] = proofplan.build(
            self.planner.plan.doc, self.contract, self.files["coverage.json"], self.regions, self.relations,
            self.records, theorem=checked["theorem"])
        self.composed = dict(status="PROVED", theorem=checked["theorem"], axioms=checked["axioms"],
                             leanMs=checked["leanMs"], closes=[g["name"] for g in self.files["coverage.json"]["gaps"]],
                             **{k: checked[k] for k in ("transport",) if k in checked})
        self.function = self.composed

    KEPT = ("files", "regions", "statements", "relations", "texts_of", "skipped", "rows", "records", "function",
            "composed", "refuted")

    def wants_other_plan(self):
        """The composition failed for a reason that another alignment can remove, and one is left."""
        f = self.function
        if not (self.planner and f and not (self.composed or self.refuted) and f["status"] == "REGIONS_PROVED"
                and f.get("reason", "").startswith("composition: ")
                and not f["reason"].startswith("composition: internal")):
            return False
        wider = self.release and self.planner.expansions < self.budget["maxExpansions"]
        return bool(wider or self.planner.others)

    def note_round(self, reused=None, fresh=None):
        """One line of the alignment search for the report. The contract digest never changes."""
        f = self.function or {}
        self.rounds.append(dict(
            round=len(self.rounds), alignment=self.planner.plan.doc["id"], contract=digest(self.contract),
            status=f.get("status"), reason=f.get("reason"), regions=len(self.regions),
            reusedLocalProofs=reused, newLocalProofs=fresh))

    def realign(self):
        """Take the next plan of the aligner after a failed composition. Return the state to go back to.

        The contract, the observation and the direction stay as they are: only the plan changes.
        """
        p = self.planner
        kept = dict({k: getattr(self, k) for k in self.KEPT}, plan=p.plan, closed=p.closed, local=p.local,
                    failed=p.failed)
        before = digest(self.contract)
        p.failed = {}
        if self.release and p.expansions < self.budget["maxExpansions"]:
            # The composer named context pairs that stand inside a region. They join the changed part.
            p.log("expand", failure="try-other-cut", detail=self.function["reason"][:300])
            p.expansions += 1
            p.retry(self.release, p.plan)
        else:
            p.log("realign", failure="try-other-cut", detail=self.function["reason"][:300])
            p.plan = p.others.pop(0)
            p.retry()
        self.files = {k: v for k, v in self.files.items()
                      if k not in ("regions.json", "instances.json", "proof-plan.json", "relations.json",
                                   "composition.json", "function.json")}
        self.assemble()
        assert digest(self.contract) == before
        return kept

    def restore(self, kept):
        """Go back to the first plan: no later plan gave the theorem."""
        p = self.planner
        p.plan, p.closed, p.local, p.failed = kept["plan"], kept["closed"], kept["local"], kept["failed"]
        for k in self.KEPT:
            setattr(self, k, kept[k])
        p.log("realign", failure="try-other-cut", detail="no other plan gives the function theorem")
        self.attempts = p.attempts

    def refute(self):
        """Let the kernel confirm the sampled difference. Sampling alone decides nothing."""
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        if transport() != "kernel-chunks" or "proof-plan.json" not in self.files:
            return
        try:
            checked = region_program.check_refutation(graphs, self.witness["inputs"], contract=self.contract)
        except Exception as exc:  # Not confirmed: the row stays UNKNOWN with `unconfirmed-witness`.
            self.function = dict(status="UNKNOWN", reason=f"refutation: {exc}"[:400])
            self.planner.log("refute", source="data", failure="need-stronger-fact", detail=str(exc)[:400])
            return
        self.planner.log("refute", source="data", detail=checked["theorem"])
        self.files["refutation.json"] = schema.check(schema.stamp(
            "FunctionRefutation/v1", theorem=checked["theorem"], axioms=checked["axioms"], lean=checked["lean"],
            programs=checked["programs"], inputs=self.witness["inputs"], fuel=region_program.FUEL,
            graphs={s: digest(graphs[s]) for s in graphs}, contractHash=digest(self.contract),
            conclusion=self.contract["conclusion"]), "FunctionRefutation/v1")
        self.refuted = dict(status="REFUTED", theorem=checked["theorem"], axioms=checked["axioms"],
                            leanMs=checked["leanMs"], inputs=self.witness["inputs"])
        self.function = self.refuted

    def summary(self):
        """Status of the whole function, with its first reason."""
        if self.composed:
            return "PROVED", None
        if self.refuted:
            return "REFUTED", None
        if self.function and self.function["status"] == "UNKNOWN" and self.function["reason"].startswith(
                "verifier-limit"):
            return "UNKNOWN", "verifier-limit"
        if not self.planner:
            return self.problem, self.reason
        if self.unchanged:
            return "NO_GMIR_CHANGE", None
        states = [r["status"] for r in self.rows]
        cyclic = self.old.loops or self.new.loops
        if "REGION_REFUTED" in states and not (self.witness and cyclic):
            # P1 proves no loop duty. Around a loop, nothing ties the local
            # counterexample to the sampled difference of the whole function.
            return "REGIONS_REFUTED", None
        if self.witness:
            return "UNKNOWN", "unconfirmed-witness"
        for status in ("UNSUPPORTED", "UNKNOWN"):
            if bad := next((r for r in self.rows if r["status"] == status), None):
                return status, bad["reason"]
        if blocked := self.blocking():
            return "UNSUPPORTED", blocked[0]
        if not states:
            return "UNKNOWN", "no changed region"
        return "REGIONS_PROVED", None

    def blocking(self):
        return [g["name"] for g in self.files["coverage.json"]["gaps"] if g["blocks"] != "composition"]

    def merge(self, legacy):
        """Combine with the older whole-function result. Its meaning is kept."""
        status, reason = self.summary()
        own = DECISIVE.fullmatch(legacy["status"]) if legacy else None
        proved = [r["status"] == "REGION_PROVED" for r in self.rows]
        if own and legacy["status"].endswith("PROVED") and self.witness:
            raise RuntimeError(f"{self.name}: samples contradict the function proof at {self.witness['inputs']}")
        if own and legacy["status"].endswith("REFUTED") and proved and all(proved) and not self.blocking():
            raise RuntimeError(f"{self.name}: the function is refuted but every region is proved")
        if own and legacy["status"].endswith("REFUTED") and self.composed:
            raise RuntimeError(f"{self.name}: the function is refuted by the older path and proved by the theorem")
        wanted = self.contract["conclusion"] if self.planner else conclusion()
        # The older path proves one statement: the default conclusion, forward, checked by the kernel.
        # Its answer decides the row only when the command asked for that statement.
        withheld = None
        if own and wanted != contract.RETURNS:
            withheld = "conclusion-mismatch"
        elif own and legacy["status"].endswith("PROVED") and transport() != "kernel-chunks":
            withheld = "compiled-transport"
        decides = bool(own) and withheld is None and not (self.composed or self.refuted)
        item = dict(legacy or {})
        if self.composed or self.refuted:
            basis = "function-theorem" if self.composed else "function-refutation"
        elif decides:
            basis = "legacy-rewrite"
        elif legacy and legacy["status"] == "NO_GMIR_CHANGE":
            basis = None
        else:
            basis = "regions" if self.rows else None
        if decides or (legacy and legacy["status"] == "NO_GMIR_CHANGE" and not (self.composed or self.refuted)):
            status = legacy["status"]
        else:
            item.pop("reason", None)
            item["status"] = status
            if reason:
                item["reason"] = reason
            elif withheld and not (self.composed or self.refuted):
                item["reason"] = f"legacy-{withheld}"
        covered = self.files.get("coverage.json", {})
        ops = Counter(r["status"] for r in self.rows)
        uniform = (decides and not legacy["status"].startswith("SLICE_")) or bool(self.composed or self.refuted)
        item["function"] = self.function
        item["basis"] = basis
        if len(self.rounds) > 1:
            item["alignmentRounds"] = self.rounds
        item.update(
            comparison=self.comparison, direction=contract.DIRECTION,
            conclusion=self.contract["conclusion"] if self.planner else conclusion(),
            captureSource=self.capture["source"], pairCheck=self.capture["pairCheck"]["status"],
            legacy=legacy and dict(
                status=legacy["status"], reason=legacy.get("reason") or legacy.get("forward", {}).get("reason"),
                # The exact statement of the older path. It never changes with the request.
                conclusion=contract.RETURNS, direction=contract.DIRECTION, transport="kernel",
                certificate=legacy.get("forward", {}).get("certificate"), decides=decides, withheld=withheld),
            regions=self.rows,
            target=self.contract["target"] if self.planner else None,
            scope="Function" if uniform else "ValueSlice" if self.rows else None,
            coverage=covered.get("status", "none"), regionCounts=dict(ops), regionInstances=len(self.rows),
            witnesses=[dict(inputs=self.witness["inputs"], slot=self.witness["slot"], old=self.witness["old"],
                            new=self.witness["new"], trusted=False)] if self.witness else [],
            sampledInputs=self.sampled)
        if not self.planner:
            return dict(item, gaps=[dict(name=self.reason)])
        sizes = [len(g.instrs) for g in (self.old, self.new)]
        keys = {r["statementKey"] for r in self.rows if r["id"] in self.texts_of}
        done = {r["statementKey"] for r in self.rows if r["id"] in self.texts_of and
                self.answers[self.texts_of[r["id"]]]["status"] in ("PROVED", "REFUTED")}
        stats = self.planner.plan.stats
        seeds = self.files["seeds.json"]["lines"]
        item.update(
            beforeInstructions=sizes[0], afterInstructions=sizes[1], rawInstructions=sum(sizes),
            changedInstructions=sum(r["oldOps"] + r["newOps"] for r in self.rows), seedLines=seeds["old"] + seeds["new"],
            uniqueGoals=len(keys), localRewrite=dict(oldOps=sum(r["oldOps"] for r in self.rows),
                                                     newOps=sum(r["newOps"] for r in self.rows), uniqueProofs=len(done)),
            maxGoalOps=max((len(self.statements[k]["dag"]["nodes"]) for k in self.texts_of), default=0),
            maxGoalBytes=max((len(t.encode()) for t in self.texts_of.values()), default=0),
            contextBlocks=len(covered["contextBlocks"]),
            coveredEdges=sum(len(covered["edges"][s]["context"]) for s in ("old", "new")), gaps=covered["gaps"],
            bindingChecks=len(self.records), visitedNodes=stats["visitedNodes"], visitedEdges=stats["visitedEdges"],
            candidateExpansions=stats["candidateExpansions"], truncated=self.planner.plan.doc["truncated"])
        return item

    def write(self, directory, batch):
        """Write one evidence directory. Certificates are copied next to it."""
        directory.mkdir(parents=True)
        certificates = set()
        for x in self.files.get("instances.json", {}).get("instances", []):
            for name in (x["rewrite"], x["certificate"]):
                if name and not (directory / name).exists():
                    (directory / name).write_bytes((batch / name).read_bytes())
            if x["certificateSha256"]:
                certificates.add(x["certificateSha256"])
        bound = {k: v for k, v in self.files.items() if k != "seeds.json"}
        complete = "proof-plan.json" in bound
        if not complete:
            # A case outside the model has no region evidence to bind.
            bound = {k: v for k, v in bound.items() if k == "capture.json" or k.startswith(("profile.", "graph."))}
        regions = self.files["regions.json"]["regions"] if complete else []
        record = evidence.manifest(
            bound, regions, certificates, search_deps=search_digest(), checker_deps=proof.checker_digest(),
            used_budget=self.budget, identity=self.identity,
            trust=dict(transport=transport(), binding="lean-checked" if {"function.json", "refutation.json"} & set(bound) else "python-checked",
                       capture=self.capture["trust"]["capture"]))
        for name, doc in {**bound, **{k: v for k, v in self.files.items() if k == "seeds.json"}}.items():
            evidence.write(directory, name, doc)
        evidence.write(directory, "manifest.json", record)
        with (directory / "attempts.jsonl").open("wb") as out:
            for row in self.attempts:
                out.write(canonical(schema.check(row, "AttemptLog/v1")) + b"\n")
        return digest(record)


class Batch:
    """Collect the goals of one command, prove them once and write evidence."""

    def __init__(self, directory, command, *, cache=True, used_budget=None, clock=None):
        self.directory, self.command = directory, command
        self.budget = used_budget or evidence.budget()
        self.clock = clock or Clock()
        self.cases, self.pending = [], []
        root = os.environ.get("GMIR_CACHE") if cache else None
        self.store = ProofCache(root, proof.checker_digest())
        self.answers = {}

    def add(self, texts, name, capture, comparison, put, legacy=None, limit=None):
        """Queue one function. `put` receives its finished report row."""
        case = Case(texts, name, capture, comparison, self.budget, self.clock)
        self.cases.append((case, legacy, put, limit))
        return case

    def prove_more(self, cases):
        """Prove the statements of a later alignment round. A statement with an answer is not proved again."""
        from verify import verify_batch
        texts = list(dict.fromkeys(t for case in cases for _, t in case.goals() if t not in self.answers))
        if texts:
            with self.clock("prove_ms"):
                rows = verify_batch(self.directory, texts, {}, single=True, known={}, submitted=set())
            for text, answer in zip(texts, rows, strict=True):
                if answer.get("certificate"):
                    answer["certificateSHA256"] = sha256((self.directory / answer["certificate"]).read_bytes())
                self.answers[text] = answer
        return set(texts)

    def realign(self):
        """Give each function whose composition failed its next plans, within `maxAlignments`."""
        first = {}
        for case, *_ in self.cases:
            if case.function is not None:
                case.note_round()
        for _ in range(self.budget["maxAlignments"] - 1):
            again = [case for case, *_ in self.cases if case.wants_other_plan()]
            if not again:
                break
            for case in again:
                kept = case.realign()
                first.setdefault(id(case), (case, kept))
            fresh = self.prove_more(again)
            for case in again:
                goals = [t for _, t in case.goals()]
                case.answers = self.answers
                case.settle(self.answers)
            with self.clock("compose_ms"), ThreadPoolExecutor(COMPOSERS) as pool:
                list(pool.map(lambda case: case.compose(self.directory), again))
            for case in again:
                goals = {t for _, t in case.goals()}
                if case.function is None:
                    # The new plan is not at REGIONS_PROVED, so nothing was composed.
                    status, reason = case.summary()
                    case.function = dict(status=status, reason="composition: not tried: " + str(reason))
                    case.note_round(len(goals - fresh), len(goals & fresh))
                else:
                    case.note_round(len(goals - fresh), len(goals & fresh))
        for case, kept in first.values():
            if not case.composed:
                rounds = case.rounds
                case.restore(kept)
                case.rounds = rounds

    def prove(self):
        from verify import verify_batch
        owners, local = {}, []
        for case, *_ in self.cases:
            for rid, text in case.goals():
                local.append(text)
                owners.setdefault(text, (case, rid))
        known = {}
        with self.clock("cache_ms"):
            keys = {text: case.key(rid) for text, (case, rid) in owners.items()}
            for text in sorted(owners, key=lambda t: (keys[t], t)):
                case, rid = owners[text]
                hit = self.store.get(keys[text], case.statements[rid]["dag"])
                if hit and hit["certificate"]["body"]["rewrite"] == text:
                    known[text] = hit["certificate"]
        old = [x["obligation"] for _, x, *_ in self.cases if x and "obligation" in x]
        try:
            with self.clock("prove_ms"):
                texts = list(dict.fromkeys([*owners, *old]))
                submitted = set()
                rows = verify_batch(self.directory, texts, {}, single=True, known=known,
                                    submitted=submitted) if texts else []
            self.rewrites = {name: rewrite_stats(group, submitted) for name, group in
                             (("local", local), ("legacy", old), ("distinct", texts))}
            self.answers = dict(zip(texts, rows, strict=True))
            for text, answer in self.answers.items():
                if answer.get("certificate"):
                    data = (self.directory / answer["certificate"]).read_bytes()
                    answer["certificateSHA256"] = sha256(data)
                    if text in owners and text not in known:
                        case, rid = owners[text]
                        self.store.put(keys[text], case.statements[rid]["dag"], answer["status"], json.loads(data))
        finally:
            self.store.release()

    def finish(self):
        """Fill every report row. Return the manifest index."""
        self.prove()
        index, problems = [], []
        for case, legacy, *_ in self.cases:
            if legacy and "obligation" in legacy:
                answer = {a: b for a, b in self.answers[legacy.pop("obligation")].items() if a != "certificateSHA256"}
                legacy["status"] = legacy["status"].removesuffix("PENDING") + answer["status"]
                legacy["forward"] = answer
            case.answers = self.answers
            case.settle(self.answers)
        with self.clock("compose_ms"), ThreadPoolExecutor(COMPOSERS) as pool:
            # Each function has its own Lean process. The processes share nothing.
            list(pool.map(lambda entry: entry[0].compose(self.directory), self.cases))
        self.realign()
        for k, (case, legacy, put, limit) in enumerate(self.cases):
            try:
                row = case.merge(legacy)
            except RuntimeError as exc:
                problems.append(str(exc))
                row = dict(status="UNKNOWN", reason=str(exc))
            if limit and row["status"] not in ("NO_GMIR_CHANGE", "UNSUPPORTED"):
                row.update(status="UNKNOWN", reason=limit, basis=None)
            put(row)
            path = f"evidence/{k:04d}-{case.name[:80]}"
            with self.clock("evidence_ms"):
                sha = case.write(self.directory / path, self.directory)
            pairing = case.capture["pairing"]
            index.append(dict(path=path, comparison=case.comparison, input=str(pairing["input"]),
                              **{"pass": pairing["pass"]}, occurrence=pairing["occurrence"] or 0, function=case.name,
                              status=row["status"], reason=row.get("reason"), sha256=sha,
                              basis=row.get("basis"), conclusion=row.get("conclusion") or conclusion(),
                              legacy=dict(status=legacy["forward"]["status"], rewrite=legacy["forward"]["rewrite"],
                                          certificate=legacy["forward"]["certificate"])
                              if row.get("basis") == "legacy-rewrite" else None))
        with self.clock("evidence_ms"):
            run = schema.stamp("RunIndex/v1", command=self.command, manifests=index)
            evidence.write(self.directory, "run.json", schema.check(run, "RunIndex/v1"))
        with (self.directory / "timing.jsonl").open("ab") as out:
            out.write(canonical(schema.check(self.clock.row(self.command), "Timing/v1")) + b"\n")
        if problems:
            raise RuntimeError("; ".join(problems))
        return run

    def totals(self, rows):
        """Report fields that describe the whole command."""
        rows = list(rows)
        changed = [r for r in rows if r["status"] not in ("NO_GMIR_CHANGE", "NO_COMPARABLE_GMIR")]
        good = sum(bool(r.get("regions")) and r["status"] not in ("UNSUPPORTED", "INVALID_INPUT") for r in changed)
        regions = [x for r in rows for x in r.get("regions") or ()]
        return dict(schema="Report/v2", revision=1, regionCounts=dict(Counter(x["status"] for x in regions)),
                    regionInstances=len(regions), uniqueGoals=len({x["statementKey"] for x in regions}),
                    bindingChecks=sum(r.get("bindingChecks", 0) for r in rows),
                    basisCounts=dict(Counter(r["basis"] for r in rows if r.get("basis"))),
                    rewrites=self.rewrites, supportedShare=good / len(changed) if changed else None,
                    cache=dict(hits=self.store.hits, misses=self.store.misses, waits=self.store.waits),
                    libraryChecks=proof.STATS["library_check_count"], leanProcesses=proof.STATS["lean_processes"])


def rewrite_stats(texts, submitted):
    sizes = [len(t.encode()) for t in texts]
    return dict(requests=len(texts), distinct=len(set(texts)), bytes=sum(sizes), maxBytes=max(sizes, default=0),
                submitted=len(submitted.intersection(texts)))


def oversized_pure(*sides):
    """Skip full rewrite construction only for straight-line scalar integer chains."""
    limit = evidence.LIMITS["instructionsPerSide"]
    if all(len(lines) <= limit for lines in sides):
        return False
    pure = {k.split(":")[0] for k in opcode_table()["operations"]} | {"G_CONSTANT"}
    large = False
    for lines in sides:
        count = blocks = 0
        for line in lines:
            if line.startswith("bb."):
                blocks += 1
                continue
            if line.startswith(("liveins:", ";", "#")):
                continue
            dest, sep, expr = line.partition(" = ")
            if not sep or " :: " in expr or "implicit" in expr or "<" in line:
                return False
            op = expr.partition(" ")[0]
            if op not in pure or not (re.fullmatch(r"%\w+:_\([is]\d+\)", dest)
                                      or op == "COPY" and re.fullmatch(r"\$\w+", dest)):
                return False
            if op not in ("G_CONSTANT", "COPY"):
                count += 1
        if blocks != 1:
            return False
        large |= count > limit
    return large


def only_regions(lines):
    """Cyclic code and `S_ENDPGM` never had a whole-function answer."""
    if not lines:
        return False
    if any(line.startswith("S_ENDPGM") for line in lines[-1:]):
        return True
    from region_core.graph.cfg import loops, dominators
    names = [m[1] for line in lines if (m := re.match(r"bb\.(\d+)[^:]*:$", line))]
    index = {n: k for k, n in enumerate(names)}
    succ, here, listed = [[] for _ in names], None, set()
    for line in lines:
        if m := re.match(r"bb\.(\d+)[^:]*:$", line):
            here = index[m[1]]
        elif here is not None and not line.startswith("liveins:"):
            if line.startswith("successors:"):
                listed.add(here)
            if line.startswith(("successors:", "G_BR", "G_BRCOND")):
                succ[here] += [index[t] for t in re.findall(r"%bb\.(\d+)", line) if t in index]
    if not names:
        return False
    for k in range(len(names) - 1):
        if k not in listed:
            succ[k].append(k + 1)
    found, irreducible = loops(0, succ, dominators(0, succ))
    return bool(found or irreducible)


def pairing(function, *, source, build=None, pipeline=None, passes=None, occurrence=0, log=None, head=None):
    return dict(build=build, input=str(source), pipeline=pipeline, passName=None, occurrence=occurrence,
                function=function, log=log, head=head, **{"pass": passes})
