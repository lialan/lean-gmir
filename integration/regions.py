"""Batch function pairs and explicit value statements for all verification commands."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import resource
import sys
import time

import float_boundary
import float_env
import proof
import region_capture
import region_choice
import region_chunks
import region_compose
import region_convert
import region_cycle
import region_facts
import region_float_search
import region_memory
import region_memory_facts
import region_memory_search
import region_pointer
import region_plan
import region_program
import region_rank
import region_unread
from dependencies import search_digest
from families import _selected, vectors
from mir import Invalid, Unsupported, header
from region_graph import Syntax
from region_replay import context_failure, function_key, identity, project, raw_record, revision, semantic_profile, statement_failure
from region_core import binding, contract, evidence, instances, profiles, proofplan, schema, statement
from region_core.alignment import align
from region_core.canon import InvalidProgram, RegionError, canonical, digest, sha256
from region_core.discovery import discover
from region_core.graph.model import content_digest
from region_core.graph.relate import pairs_of
from region_core.keys import locate_changes
from region_core.planner import Planner
from region_core.relations import duties_of
from region_core.storage import ALIAS
from region_core.store import ProofCache

import symbolic
from worker import evaluate_for

STAGES = ("parse_ms", "graph_ms", "seeds_ms", "align_ms", "closure_ms", "discover_ms", "vc_ms",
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
    name = os.environ.get("GMIR_CONCLUSION", contract.REFINES)
    if name not in (contract.REFINES, contract.TOTAL):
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
        self.before = dict(proof.STATS)

    def counted(self):
        """The counters of the proof process since this clock started. An earlier batch of the process has its own."""
        return {k: v - self.before[k] for k, v in proof.STATS.items()}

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
        stats = self.counted()
        ran = stats["lean_processes"] > 0
        fields.update(
            stage_cpu_ms={k: None if v is None else round(v) for k, v in self.cpu_ms.items()},
            replay_ms=None, library_check_ms=stats["library_check_ms"] if ran else None,
            library_check_count=stats["library_check_count"], lean_processes=stats["lean_processes"],
            lean_import_ms=None, lean_elab_ms=stats["lean_elab_ms"] if ran else None,
            cpu_user_ms=round(1000 * (own.ru_utime + child.ru_utime)),
            cpu_sys_ms=round(1000 * (own.ru_stime + child.ru_stime)), child_max_rss_kb=rss_bytes(child) // 1024,
            peak_rss_bytes=rss_bytes(own), retry_count=self.retries,
            retry_wall_ms=round(self.retry_seconds * 1000),
            verify_wall_ms=round(1000 * (time.monotonic() - self.start)), load_avg=[f"{x:.2f}" for x in os.getloadavg()],
            cpu_count=os.cpu_count(), lean_num_threads=int(os.environ.get("LEAN_NUM_THREADS", "4")))
        if stats["library_reuse_count"]:
            fields.update({k: stats[k] for k in ("library_reuse_count", "library_reuse_ms")})
        if stats["library_replay_reuse_count"]:
            fields["library_replay_reuse_count"] = stats["library_replay_reuse_count"]
        return schema.stamp("Timing/v2", command=command, **fields)


def rss_bytes(usage):
    """Peak memory of one rusage record. Only Darwin counts it in bytes."""
    return usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)


def line_seeds(before, after, trusted):
    left, right = (Counter(region_capture.instruction_lines(f)) for f in (before, after))
    return dict(status="used" if trusted else "ignored", old=sum((left - right).values()),
                new=sum((right - left).values()))


class Case:
    """One function of one pass instance, from raw text to evidence files."""

    def __init__(self, texts, name, capture, comparison, used_budget, clock, requested="auto", selected=False):
        self.texts, self.name, self.capture, self.comparison = texts, name, capture, comparison
        self.budget, self.clock = used_budget, clock
        self.reason, self.problem = None, "UNSUPPORTED"
        self.files = {"capture.json": capture}
        self.identity = identity(comparison, capture["pairing"])
        self.planner = self.relations = self.function = self.composed = self.refuted = None
        self.contextual = []    # The statements of `add_facts`, for the counts in the report.
        self.turns = set()      # The alignments that had a try with facts.
        self.queried_function = False
        self.diagram_limit = None
        self.plan = None
        self.attempts, self.rounds, self.release, self.divided, self.joined = [], [], [], None, set()
        self.unchanged = False
        self.requested = requested
        self.selected = selected or requested in profiles.SELECTED
        try:
            self.prepare(requested)
        except (Invalid, InvalidProgram) as exc:
            # One malformed function ends its own row and no other.
            self.planner, self.reason, self.problem = None, str(exc), "INVALID_INPUT"
        except (Unsupported, region_program.Unsupported, RegionError) as exc:
            self.planner, self.reason = None, str(exc)

    def prepare(self, requested):
        clock = self.clock
        if self.selected:
            if transport() != TRANSPORT or conclusion() != contract.REFINES:
                raise Unsupported("selected MIR requires kernel-checked behavioral refinement")
            with clock("parse_ms"):
                try:
                    self.files.update(_selected.prepare(self.texts, self.name, self.capture, requested, self.comparison))
                except ValueError as exc:
                    raise Unsupported(str(exc)) from exc
            self.contract = self.files["contract.json"]
            return
        graphs, self.functions, self.profiles = [], [], []
        with clock("parse_ms"):
            for side, text, other in zip(("old", "new"), self.texts, self.texts[::-1], strict=True):
                function, profile, graph = project(text, self.name, side, other=lambda text=other: text,
                                                   revision=revision(self.capture), capture=self.capture)
                self.functions.append(function)
                self.profiles.append(profile)
                self.files.update({f"profile.{side}.json": profile, f"graph.{side}.json": graph.doc})
                graphs.append(graph)
        self.old, self.new = old, new = graphs
        with clock("graph_ms"):
            self.unchanged = content_digest(dict(old.doc, side="")) == content_digest(dict(new.doc, side=""))
            self.contract = contract.build(old, new, self.profiles, semantic_profile(old, new),
                                           conclusion=conclusion(), requested=requested,
                                           memory=region_memory.contract(old.doc, new.doc, self.profiles),
                                           placement=region_pointer.placement(old, new))
            self.files["contract.json"] = self.contract
        with clock("seeds_ms"):
            trusted = self.capture["source"] == "same-run" or self.capture["pairCheck"]["status"] == "pass"
            self.files["seeds.json"] = locate_changes(old, new, digest(self.contract),
                                                      line_seeds(*self.functions, trusted))
        with clock("align_ms"):
            plans = align(old, new, self.contract, self.files["seeds.json"], self.budget)
        with clock("closure_ms"):
            self.planner = p = Planner(old, new, self.contract, self.budget, plans)
            p.prepare()
            clock.retries += p.retries
            clock.retry_seconds += p.retry_seconds
        self.assemble()

    def assemble(self):
        """Regions, relations and local statements of the plan that the planner holds now."""
        clock, p, old, new = self.clock, self.planner, self.old, self.new
        self.regions, self.statements = p.closed.regions, p.closed.statements
        with clock("discover_ms"):
            self.relations, _ = discover(p.plan, self.regions, old, new, self.contract, self.budget)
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

    def goals(self):
        return list(self.texts_of.items()) if self.planner else []

    def key(self, rid):
        return statement.statement_key(self.statements[rid]["dag"], self.contract["direction"],
                                       self.contract["conclusion"], proof.checker_digest())

    def settle(self, answers):
        """Attach proof results, check each binding and fill the region rows."""
        self.rows, self.joined = [], set()
        if not self.planner:
            return
        self.answers = answers.setdefault(profile_key(self.contract), {})
        failures = self.planner.closed.failures
        records = []
        with self.clock("binding_ms"):
            relation, problem = None, None
            try:
                binding.check_function(self.old, self.new, self.contract, self.planner.plan.doc,
                                       self.files["coverage.json"], self.regions)
                relation = binding.relate(self.old, self.new, self.planner.plan.doc, self.files["coverage.json"])
            except binding.BindingError as exc:
                problem = str(exc)
            describe = [raw_record(f, g) for f, g in zip(self.functions, (self.old, self.new))]
            context = set(pairs_of(self.planner.plan.context, self.old, self.new))
            for r in self.regions:
                dag = self.statements[r["id"]]["dag"]
                ops = [sum(b - a for a, b in r[s]["coveredIds"]) for s in ("source", "target")]
                row = dict(id=r["id"], scope="ValueSlice", statementKey=self.key(r["id"]), instanceKey=None, oldOps=ops[0],
                           newOps=ops[1], reason=None, semanticExtensions=profiles.local_extensions(r))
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
                    answer = self.answers[self.texts_of[r["id"]]]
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
                    if row["status"] in ("UNKNOWN", "REGION_REFUTED"):
                        wider = self.planner.wider(r)
                        self.joined |= wider
                        # A select can mask poison only under its actual condition.
                        for i, j in wider:
                            if not all(g.instrs[k]["opKey"] == "G_SELECT" and g.operands[k]
                                       for g, k in ((self.old, i), (self.new, j))):
                                continue
                            a, b = (g.producer(g.operands[k][0]) for g, k in ((self.old, i), (self.new, j)))
                            if (a, b) in context and self.planner.movable(self.old.instrs[a]["id"], self.new.instrs[b]["id"]):
                                self.joined.add((a, b))
                    if row["status"] == "REGION_REFUTED":
                        # A shared context definition can leave an observation
                        # with a free input. Release all its paired writers together.
                        writers = self.planner.writers(r)
                        for block in self.planner.plan.context:
                            if block["map"] != "parallel" and writers.intersection(map(tuple, block["map"])):
                                self.joined.update(map(tuple, block["map"]))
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
                    # Keep the wider cut for composition. The replayed certificate already
                    # refutes this exact slice, even if its inputs are unreachable.
                    if (row["reason"] == "local-counterexample" and answer["status"] == "REFUTED"
                            and certificate and answer.get("replay") == "ACCEPTED"):
                        row.update(status="REGION_REFUTED", reason=None)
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

    def plan_choices(self):
        """Propose a proof of the changed regions with choices. Return its local statements.

        `self.plan` is the composition and its statements, or the reason why there is none. It is not
        necessary if each choice is in unchanged code: then the certificates of the regions are sufficient.
        """
        self.plan = None
        if not self.planner or contract.observes_memory(self.contract):
            return []  # `compose_memory` proves the choices of a function with memory.
        if self.unchanged or not self.nondeterministic() or \
                contract.target_gaps(self.contract) or contract.capture_gaps(self.capture) or \
                self.contract["conclusion"] == contract.TOTAL or transport() != "kernel-chunks":
            return []
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        coverage, records = self.files["coverage.json"], self.files["instances.json"]["instances"]
        try:
            if self.ready():
                region_compose.compose(graphs, coverage, records)
                return []
        except (region_compose.Failure, region_program.Unsupported, RegionError):
            pass
        try:
            self.plan = region_plan.compose(graphs, coverage, records)
            return self.plan[1]
        except (region_compose.Failure, region_program.Unsupported, RegionError) as exc:
            self.plan = exc
        except Exception as exc:  # The proposal is optional. A fault in it may not stop the run.
            self.plan = f"internal: {type(exc).__name__}: {exc}"
        return []

    def ready(self):
        """Each region has a certificate, and only nondeterministic values block the function claim."""
        return all(r["status"] == "REGION_PROVED" for r in self.rows) and \
            set(self.blocking()) <= {region_choice.REASON}

    def missing_extension_contract(self):
        return (self.old.extensions != self.contract["source"]["semanticExtensions"]
                or self.new.extensions != self.contract["target"]["semanticExtensions"]
                or profiles.combine((self.old.extensions, self.new.extensions)) != self.contract["semanticExtensions"])

    def propose_context(self):
        """A composition in which the open regions use facts of the old program, or None (region_facts.py)."""
        if self.planner and self.missing_extension_contract():
            return None
        if self.planner and contract.observes_memory(self.contract):
            return self.propose_memory_context()
        if (transport() != "kernel-chunks" or not self.planner or contract.observes_memory(self.contract)
                or self.unchanged or self.composed or self.refuted or not self.records or len(self.records) != len(self.regions)
                or contract.target_gaps(self.contract) or contract.capture_gaps(self.capture)
                or any(x["failure"] for x in self.records)):
            return None
        # Facts go past a choice site, so a nondeterministic value does not stop them (GMIR/ChoiceFacts.lean).
        choices = self.nondeterministic()
        if set(self.blocking()) - ({region_choice.REASON} if choices else set()):
            return None
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        try:
            if choices and self.contract["conclusion"] == contract.TOTAL and not region_unread.only_unread_picks(
                    region_program.programs(graphs)):
                return None
            found = region_facts.propose(graphs, self.files["coverage.json"], self.records)
            # Strict replay applies these limits to each contextual statement, so a proof of a larger one is of no use.
            if bad := next(filter(None, (context_failure(t, self.capture, self.budget) for t in found.texts())), None) if found else None:
                self.planner.log("compose", failure="verifier-limit", source="structure", detail=f"facts: {bad['reason']} {bad['detail']}")
                return None
            return found
        except (region_compose.Failure, region_program.Unsupported, RegionError) as exc:
            self.planner.log("compose", failure="need-stronger-fact", source="structure", detail=f"facts: {exc}"[:400])
        except Exception as exc:  # The proposal is optional. A fault in it may not stop the run.
            self.planner.log("compose", failure="verifier-limit", detail=f"facts: {type(exc).__name__}: {exc}"[:400])
        return None

    def propose_memory_context(self):
        """As `propose_context`, for a function with memory (region_memory_facts.py)."""
        if (transport() != "kernel-chunks" or self.unchanged or self.composed or self.refuted
                or "proof-plan.json" not in self.files or contract.target_gaps(self.contract) or contract.capture_gaps(self.capture)):
            return None
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        found, missing = self.searched(lambda: region_memory_facts.propose(
            graphs, self.contract, self.records, lambda text: context_failure(text, self.capture, self.budget)), "facts")
        if missing:
            self.planner.log("compose", failure="need-stronger-fact", source="structure", detail=missing["reason"])
        return found

    def compose_context(self, batch, proposal, answers):
        """Try the theorem with facts. Return whether more memory goals need proofs."""
        kept = self.function
        if contract.observes_memory(self.contract):
            missing = self.prove_memory(batch, lambda: proposal.close(answers), "facts")
            if missing:
                self.planner.log("compose", failure="need-stronger-fact", source="structure", detail=missing["reason"])
                self.function = kept
                more, failure = self.searched(lambda: proposal.recollect(answers), "facts")
                if failure:
                    self.planner.log("compose", failure="need-stronger-fact", source="structure", detail=failure["reason"])
                return more
            return
        try:
            doc = proposal.close(answers)
        except region_compose.Failure as exc:
            self.planner.log("compose", failure="need-stronger-fact", source="structure", detail=f"facts: {exc}"[:400])
            return
        release, divided = self.release, self.divided
        self.compose(batch, doc)
        if self.composed:
            for row in self.rows:
                if any(x["region"] == row["id"] for x in doc["contexts"]):
                    row["context"] = "PROVED"
        else:
            self.function = kept
            self.release, self.divided = release, divided

    def compose(self, batch, proposal=None):
        """Try the theorem about the whole function. Lean decides it.

        A failure changes nothing: the row stays at its region-level status
        and carries the reason. `proposal` is a complete document of `region_facts`.
        """
        self.function = self.composed = self.refuted = None
        self.release, self.divided = [], None
        if self.selected and not self.reason:
            try:
                record = _selected.decide(self.files, self.budget)
            except region_program.Rejected as exc:
                self.problem, self.reason = "UNKNOWN", str(exc)
                return
            self.function = _selected.result(record)
            self.refuted = "inputs" in record
            self.composed = not self.refuted
            self.files["refutation.json" if self.refuted else "function.json"] = record
            return
        if self.planner and contract.target_gaps(self.contract):
            return  # Two machines or two entry states: the contract allows no function claim, proved or refuted.
        if self.planner and contract.capture_gaps(self.capture):
            return  # The dump format may have changed. Strict replay rejects each function claim here.
        if not self.planner:
            return
        if self.missing_extension_contract():
            return
        if contract.observes_memory(self.contract):
            if not self.unchanged:
                self.compose_memory(batch)
            return
        if not self.unchanged and (gap := region_memory.gap(self.old.doc, self.new.doc, self.profiles)):
            self.function = dict(status="UNSUPPORTED", reason=gap)
            return
        if proposal is None and self.nondeterministic() and not self.unchanged:
            self.compose_choices(batch)
            if not self.composed and not self.release:
                self.release = sorted(self.joined)
        else:
            self.compose_regions(batch, proposal=proposal)
        if proposal is None and not self.unchanged and not self.composed and (checked := self.refute()):
            self.confirm(*checked)

    def compose_joint_return(self, batch):
        """Try one proof independent of the cuts after all region and context proofs."""
        if (not self.planner or self.unchanged or self.composed or self.refuted or transport() != "kernel-chunks"
                or "proof-plan.json" not in self.files or contract.observes_memory(self.contract)
                or contract.target_gaps(self.contract) or contract.capture_gaps(self.capture)
                or set(self.blocking()) - {region_choice.REASON, "verifier-limit"}
                or any(x["reason"] != "verifier-limit" for x in self.skipped.values())
                or region_memory.gap(self.old.doc, self.new.doc, self.profiles)):
            return
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        if vectors.joint.unstable(graphs, revision(self.capture)):
            return
        doc, _ = self.searched(lambda: vectors.joint.proposal(graphs, self.contract), "jointReturn")
        if doc:
            kept = self.function, self.release, self.divided
            self.compose_regions(batch, ready=True, doc=doc)
            if not self.composed:
                self.function, self.release, self.divided = kept

    def nondeterministic(self):
        return any(region_choice.nondeterministic(g.doc) for g in (self.old, self.new))

    def compose_choices(self, batch):
        """Compose the theorem for a function with choices.

        The certificates of the regions are sufficient if no changed region has a choice. Else `plan_choices`
        gave a composition with its own statements.
        """
        if type(self.plan) is tuple:
            doc, texts = self.plan
            failed = [self.answers[t] for t in texts if self.answers[t]["status"] != "PROVED"]
            if failed:
                self.function = dict(status="UNKNOWN", reason="composition: a statement about choices has no proof: "
                                     + str(failed[0].get("reason", failed[0]["status"]))[:300])
            else:
                self.compose_regions(batch, ready=True, doc=doc)
        elif self.plan:
            self.function = self.refused(self.plan, "composition")
        elif self.ready():
            self.compose_regions(batch, ready=True)

    def compose_regions(self, batch, ready=False, doc=None, proposal=None):
        """Compose the certificates. `ready` means that only nondeterministic values block the function claim.

        `doc` is a composition of `region_plan`. It names its own certificates. `proposal` is a complete
        document of `region_facts`.
        """
        # Without a changed region the sides differ in dead code or order only. The theorem still needs Lean.
        status, reason = self.outcome()
        if proposal is None and status != "REGIONS_PROVED" and reason != "no changed region" and not ready:
            self.release = sorted(self.joined) if status in ("UNKNOWN", "REGIONS_REFUTED") else []
            return
        records = self.files["instances.json"]["instances"]
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        compiled = transport() != "kernel-chunks"
        try:
            if doc is None:
                if proposal is None and not all(x["status"] == "PROVED" for x in records) or len(records) != len(self.regions):
                    raise region_compose.Failure("a region has no certificate")
                doc = proposal or region_compose.compose(graphs, self.files["coverage.json"], records)
                names = [(x["certificate"], x["rewrite"]) for x in [*records, *doc.get("contexts", ())] if x["certificate"]]
            else:
                names = [(name, evidence.statement_name(name)) for name in evidence.planned(doc)]
                if not evidence.alone(doc) and not self.ready():
                    # Without a step that has its own rule, strict replay needs a certificate of each region.
                    raise region_compose.Failure("a region has no certificate")
            if self.contract["conclusion"] == contract.TOTAL:
                # The total conclusion also needs old-side termination. Without a rank the row stays as it is.
                doc["conclusion"] = contract.TOTAL
                sides = region_program.programs(graphs)
                blocks = sides["old"].blocks
                if sides["old"].CHOICES:
                    if not region_unread.only_unread_picks(sides):
                        raise region_program.Unsupported("nondeterministic-value: total correctness")
                    blocks = region_unread.without(blocks)
                doc["termination"] = region_rank.certificate(blocks, region_program.admissible(self.contract))
            doc = schema.check(doc, "Composition/v1")
            jobs = {name: ((batch / name).read_bytes(), (batch / rewrite).read_bytes()) for name, rewrite in names}
            if compiled:
                # Screening only. Compiled code is in its trusted base, so the row is never PROVED.
                seen = region_program.check_compiled(doc, graphs, jobs, contract=self.contract)
                self.function = dict(status=status, reason="compiled-transport", compiledCheck="pass",
                                     leanMs=seen["leanMs"], nativeAxioms=seen["nativeAxioms"])
                self.planner.log("compose", detail="compiled-transport")
                return
            if (cached := os.environ.get("GMIR_CHUNK_CACHE")) and not ready and \
                    not {"blockOrder", "facts", "schedule"} & doc.keys():
                # Opt-in incremental mode: the same theorem, built as modules with an .olean cache.
                checked = region_chunks.check_cached(doc, graphs, jobs, cached, contract=self.contract)
            else:
                checked = region_program.check(doc, graphs, jobs, contract=self.contract)
        except (region_rank.NoRank, region_compose.Failure, region_program.Unsupported, region_program.Rejected, RegionError) as exc:
            limit = str(exc).startswith(("verifier-limit", "verifier-timeout"))
            self.release = list(getattr(exc, "release", ()))
            if not self.release and isinstance(exc, region_compose.Failure) and exc.args[:1] == ("try-other-cut",):
                # A shared definition between two members can form a cycle
                # in the schedule. Include it in the local theorem instead.
                p = self.planner
                self.release = sorted({pair for r in self.regions for pair in p.readers(r) & p.writers(r)})
            if (region := getattr(exc, "divide", None)) and self.planner.expansions < self.budget["maxExpansions"]:
                self.divided = self.planner.divide(region)
            elif (joints := getattr(exc, "joints", None)) and self.planner.expansions < self.budget["maxExpansions"]:
                self.divided = self.planner.cut(joints)
            # Past the budget the kernel-only mode reports UNKNOWN. It never falls back to compiled code.
            self.function = dict(status="UNKNOWN" if limit and not compiled else status,
                                 reason=("" if limit else "compiled-transport: " if compiled else "composition: ")
                                 + str(exc)[:400])
            # The composer names the kind of its failure. Anything else asks for a stronger fact.
            named = exc.args[0] if isinstance(exc, region_compose.Failure) and exc.args and exc.args[0] in (
                "need-weaker-interface", "need-stronger-fact", "try-other-cut") else "need-stronger-fact"
            self.planner.log("compose", failure="verifier-limit" if limit else named,
                             source="structure", detail=str(exc)[:400])
            return
        except Exception as exc:  # The proposal is optional. A fault in it may not stop the run.
            self.function = dict(status=status, reason=f"composition: internal: {type(exc).__name__}: {exc}"[:400])
            self.planner.log("compose", failure="verifier-limit", detail=self.function["reason"])
            return
        self.planner.log("compose", detail=checked["theorem"])
        self.accept(doc, checked, graphs, "composition.json")

    def accept(self, doc, checked, graphs, name):
        """Write the evidence of a function theorem that Lean checked."""
        self.files[name] = doc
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
            self.records, theorem=checked["theorem"], composition=doc)
        self.composed = dict(status="PROVED", theorem=checked["theorem"], axioms=checked["axioms"],
                             assumptions=contract.assumptions(self.contract),
                             leanMs=checked["leanMs"], closes=[g["name"] for g in self.files["coverage.json"]["gaps"]],
                             **{k: checked[k] for k in ("transport",) if k in checked})
        self.function = self.composed

    def compose_memory(self, batch):
        """The theorem for a function with memory. The search proposes, and the kernel decides.

        A fault in the search may not stop the run, so each exception of it is a missing proposal. A fault in the trusted
        check is no answer of the kernel and no missing proposal, so only its own rejections are caught.
        """
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        if gaps := contract.memory_gaps(self.contract):
            # There is nothing to search. The reader of the programs names the effect without a model.
            _, named = self.searched(lambda: region_memory.programs(graphs, self.contract), "memory")
            self.function = dict(status="UNSUPPORTED", reason=(named or {}).get("reason") or ", ".join(gaps))
            return
        if transport() != "kernel-chunks" or "proof-plan.json" not in self.files:
            self.function = dict(status="UNKNOWN", reason="memory: needs the transport kernel-chunks")
            return
        records = self.files["instances.json"]["instances"]
        found = self.prove_memory(batch, lambda: region_memory_search.compose(graphs, self.contract, records), "memory")
        if found:
            self.planner.log("compose", failure="need-stronger-fact", source="structure", detail=found["reason"])
            self.function = found
        if not self.composed and (checked := self.refute()):
            self.confirm(*checked)

    def prove_memory(self, batch, search, step):
        """Let the kernel check the document that `search` proposes. Return None, or the row without a proof."""
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        doc, found = self.searched(lambda: schema.check(search(), "MemoryComposition/v1"), step)
        if found:
            return found
        try:
            jobs = {name: tuple((batch / x).read_bytes() for x in (name, evidence.statement_name(name)))
                    for name in evidence.planned(doc)}
            checked = region_memory.check(doc, graphs, self.contract, jobs)
        except (region_program.Unsupported, region_program.Rejected, RegionError) as exc:
            return self.refused(exc, step)
        self.planner.log("compose", detail=checked["theorem"])
        doc = schema.check(dict(doc, summary=checked["summary"]), "MemoryComposition/v1")
        self.accept(doc, checked, graphs, "memory.json")
        return None

    @staticmethod
    def refused(exc, step):
        if str(exc).startswith("verifier-timeout"):
            return dict(status="UNKNOWN", reason=str(exc)[:400])
        known = isinstance(exc, region_program.Unsupported)
        return dict(status="UNSUPPORTED" if known else "UNKNOWN", reason=("" if known else step + ": ") + str(exc)[:400])

    def searched(self, search, step):
        """(proposal or None, the reason without one or None)."""
        try:
            return search(), None
        except (region_program.Unsupported, region_memory_search.Failure, region_choice.Exhausted, RegionError) as exc:
            if str(exc) == region_plan.WORK_LIMIT:
                self.diagram_limit = str(exc)
            return None, self.refused(exc, step)
        except Exception as exc:
            return None, dict(status="UNKNOWN", reason=f"{step}: internal: {type(exc).__name__}: {exc}"[:400])

    KEPT = ("files", "regions", "statements", "relations", "texts_of", "skipped", "rows", "records", "function",
            "composed", "refuted")

    def wants_other_plan(self):
        """The composition failed for a reason that another alignment can remove, and one is left."""
        f = self.function
        if not self.planner or self.composed or self.refuted:
            return False
        if self.release and self.planner.expansions < self.budget["maxExpansions"]:
            return True
        if self.planner.others and self.summary()[0] == "REGIONS_REFUTED":
            return True
        if not (f and f["status"] == "REGIONS_PROVED"
                and f.get("reason", "").startswith("composition: ")
                and not f["reason"].startswith("composition: internal")):
            return False
        return bool(self.divided or self.planner.others)

    def note_round(self, reused=None, fresh=None, **more):
        """One line of the alignment search for the report. The contract digest never changes. `more` can have `facts`: a
        plan can fail without the facts of the old program and then have a try with them."""
        status, reason = self.summary()
        if self.function:
            status, reason = self.function["status"], self.function.get("reason")
        self.rounds.append(dict(
            round=len(self.rounds), alignment=self.planner.plan.doc["id"], contract=digest(self.contract),
            status=status, reason=reason, regions=len(self.regions),
            reusedLocalProofs=reused, newLocalProofs=fresh, **more))

    def tied(self):
        """The plans with as few gaps as the first one that did not have a turn, if the function has no verdict.

        Alternative successor pairings have separate guard and context obligations.
        """
        p = self.planner
        if (not p or self.unchanged or self.composed or self.refuted or transport() != "kernel-chunks"
                or contract.observes_memory(self.contract) or contract.target_gaps(self.contract)
                or contract.capture_gaps(self.capture) or set(self.blocking()) - {region_choice.REASON}):
            return []
        self.turns |= {p.plan.doc["id"], p.plan.doc.get("parent")}
        few = len(p.plans[0].doc["gaps"])
        return [x for x in p.plans if x.doc["id"] not in self.turns and len(x.doc["gaps"]) == few]

    def realign(self, plan=None):
        """Take the next plan of the aligner after a failed composition, or `plan`. Return the state to go back to.

        The contract, the observation and the direction stay as they are: only the plan changes.
        """
        p = self.planner
        kept = dict({k: getattr(self, k) for k in self.KEPT}, plan=p.plan, closed=p.closed,
                    status=self.summary()[0])
        before = digest(self.contract)
        reason = (self.function.get("reason") or "")[:300] if self.function else "open region obligation"
        prior = p.retry_seconds
        if plan:
            p.log("realign", failure="try-other-cut", detail="a plan with as few gaps")
            p.plan = plan
            p.retry()
        elif self.divided:
            # A region has instructions in two blocks, or an operation with a range whose operands need their own
            # proof. Each part becomes a region with a port between them.
            p.log("divide", failure="try-other-cut", detail=self.function["reason"][:300])
            p.expansions += 1
            p.plan = self.divided
            p.retry()
        elif self.release and p.expansions < self.budget["maxExpansions"]:
            # The composer named context pairs that stand inside a region. They join the changed part.
            p.log("expand", failure="try-other-cut" if self.function else "need-weaker-interface", detail=reason)
            p.expansions += 1
            p.retry(self.release, p.plan)
        else:
            p.log("realign", failure="try-other-cut", detail=reason)
            p.plan = p.others.pop(0)
            p.retry()
        self.clock.retries += 1
        self.clock.retry_seconds += p.retry_seconds - prior
        self.files = {k: v for k, v in self.files.items()
                      if k not in ("regions.json", "instances.json", "proof-plan.json", "relations.json",
                                   "composition.json", "memory.json", "function.json")}
        self.assemble()
        assert digest(self.contract) == before
        return kept

    def prefer(self, saved):
        """Keep the first complete set of local proofs. A wider open
        obligation also supersedes a counterexample to an internal port.
        """
        _, kept = saved[id(self)]
        old, new = kept["status"], self.summary()[0]
        if (old == "REGIONS_REFUTED" and new == "UNKNOWN"
                or old != "REGIONS_PROVED" and new == "REGIONS_PROVED"):
            del saved[id(self)]

    def restore(self, kept):
        """No later plan gave stronger evidence."""
        p = self.planner
        p.plan, p.closed = kept["plan"], kept["closed"]
        for k in self.KEPT:
            setattr(self, k, kept[k])
        p.log("realign", failure="try-other-cut", detail="no other plan gives the function theorem")
        self.attempts = p.attempts

    def proposals(self, graphs):
        """Independent queries. A rejected model leaves the next query available."""
        if contract.observes_memory(self.contract):
            if self.queried_function:
                return
            self.queried_function = True
            yield lambda: region_memory_search.refutation(graphs, self.contract)
            return
        cyclic = any(g.loops or g.irreducible for g in (self.old, self.new))
        views = {p["id"]: p["view"] for cut in self.planner.plan.doc["cuts"] for p in cut["ports"]}
        for region, row in zip(self.regions, self.rows, strict=True):
            if "counterexample" in row and not str(row["reason"]).startswith("binding:"):
                local = dict(views=views, counterexample=row["counterexample"])
                yield lambda r=region, x=local: symbolic.refute_path(graphs, self.contract, r, x, budget=self.budget, check=False)
        # Realignment changes the local paths, never the two programs or their contract.
        if self.queried_function:
            return
        self.queried_function = True
        candidate = None

        def whole():
            nonlocal candidate
            candidate = symbolic.refute(graphs, self.contract, budget=self.budget, check=False)
            return candidate

        yield whole
        # The generator resumes only if the first proposal was not confirmed.
        if candidate and candidate.get("square"):
            yield lambda: symbolic.refute(graphs, self.contract, budget=self.budget, check=False, use_bound=False)
        conversions = any(i["opKey"] in region_convert.KEYS for g in graphs.values() for i in g["instrs"])
        nondeterministic = self.nondeterministic()
        if nondeterministic or (conversions and not cyclic):
            def choices():
                sides = region_program.programs(graphs)
                inputs = [(x["location"], region_program.width(x["type"])) for x in self.contract["entry"]["inputs"]]
                if sides["old"].FLOATS:
                    return None     # symbolic.refute has the same query.
                solve = region_cycle.refute_choices if sides["old"].CHOICES else region_float_search.refute_constants
                return solve(sides["old"], sides["new"], inputs, region_program.admissible(self.contract))
            yield choices
        if cyclic:
            yield lambda: region_cycle.refute(graphs, self.contract)
            if not nondeterministic:
                yield lambda: self.terminating_paths(graphs)

    def terminating_paths(self, graphs):
        """A cycle in the CFG can also have two finite, separating executions."""
        sides = region_program.programs(graphs)
        inputs = [(x["location"], region_program.width(x["type"])) for x in self.contract["entry"]["inputs"]]
        required = region_program.admissible(self.contract)
        found = region_cycle.Transfer(inputs, required).solve(sides["old"], sides["new"])
        if found:
            given, _, _, kind, _ = found
            return given, dict(old=region_program.stop("returns"), new=region_program.stop(kind))

    def refute(self):
        """Only a kernel check of the original programs can return evidence."""
        if transport() != "kernel-chunks" or "proof-plan.json" not in self.files:
            return None
        graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
        for query in self.proposals(graphs):
            try:
                candidate = query()
                if candidate is None:
                    continue
                if isinstance(candidate, dict):
                    if candidate["status"] != "candidate":
                        self.planner.log("refute", source="symbolic", detail=str(candidate.get("reason"))[:400])
                        continue
                else:
                    inputs, ends, *memory = candidate
                    candidate = dict(inputs=inputs, ends=ends, memory=memory[0] if memory else None)
                inputs, ends, memory = candidate["inputs"], candidate["ends"], candidate.get("memory")
                if memory is not None:
                    action = lambda: region_memory.check_refutation(graphs, inputs, ends, memory, self.contract)
                else:
                    action = lambda: region_program.check_refutation(graphs, inputs, ends, self.contract)
                checked = evaluate_for("check-model", inputs, action)
                return checked, graphs, inputs, ends, memory
            except (region_choice.Exhausted, region_memory_search.Failure) as exc:
                if str(exc) == region_plan.WORK_LIMIT:
                    self.diagram_limit = str(exc)
                self.planner.log("refute", source="symbolic", detail=str(exc)[:400])
            except Exception as exc:
                self.planner.log("refute", source="symbolic", detail=f"unconfirmed candidate: {exc}"[:400])
        return None

    def confirm(self, checked, graphs, inputs, ends, memory=None):
        """Write the evidence of a refutation that Lean checked."""
        self.planner.log("refute", source="symbolic", detail=checked["theorem"])
        self.files["refutation.json"] = schema.check(schema.stamp(
            "FunctionRefutation/v1", theorem=checked["theorem"], axioms=checked["axioms"], lean=checked["lean"],
            programs=checked["programs"], inputs=inputs, ends=ends,
            graphs={s: digest(graphs[s]) for s in graphs}, contractHash=digest(self.contract),
            conclusion=self.contract["conclusion"], **({"memory": memory} if memory is not None else {})),
            "FunctionRefutation/v1")
        self.refuted = dict(status="REFUTED", theorem=checked["theorem"], axioms=checked["axioms"],
                            leanMs=checked["leanMs"], inputs=inputs,
                            ends={s: e["kind"] for s, e in ends.items()},
                            assumptions=contract.assumptions(self.contract, ends))
        if self.composed:
            self.function = dict(status="TOOL_ERROR", reason="internal error: conflicting checked function theorems",
                                 proof=self.composed, refutation=self.refuted)
        else:
            self.function = self.refuted

    def summary(self):
        """Status of the whole function, with its first reason. `REGIONS_PROVED` needs a certificate of each region."""
        status, reason = self.outcome()
        if status == "REGIONS_PROVED" and (bad := next((r for r in self.rows if r["status"] != "REGION_PROVED"), None)):
            return "UNSUPPORTED", bad["reason"]
        return status, reason

    def outcome(self):
        """The status for the composition. It is also `REGIONS_PROVED` if the local decoder rejects a region (`INVALID_INPUT`):
        another alignment can have that instruction in unchanged code. A report uses `summary`."""
        if self.composed and self.refuted:
            return "TOOL_ERROR", self.function["reason"]
        if self.composed:
            return "PROVED", None
        if self.refuted:
            return "REFUTED", None
        if self.function and self.function["status"] == "UNKNOWN":
            reason = self.function["reason"].partition(":")[0]
            if reason in ("verifier-limit", "verifier-timeout"):
                return "UNKNOWN", reason
        if not self.planner:
            return self.problem, self.reason
        if self.unchanged:
            hidden = contract.hidden_change(self.contract, (self.old.doc, self.new.doc))
            return ("UNSUPPORTED", hidden) if hidden else ("NO_GMIR_CHANGE", None)
        if gaps := contract.target_gaps(self.contract):
            return "UNSUPPORTED", gaps[0]["name"]
        if self.aliased():
            return "UNSUPPORTED", ALIAS     # The same for a value that depends on another view of its register.
        blocked = self.blocking()
        if gap := next((g for g in blocked if g.startswith("target-model: ")), None):
            return "UNSUPPORTED", gap
        if gap := float_env.reported(blocked):
            return "UNSUPPORTED", gap
        states = [r["status"] for r in self.rows]
        if any(r["reason"] == "local-counterexample" for r in self.rows) and not any(
                r["status"] == "UNSUPPORTED" and r["reason"] == region_choice.REASON for r in self.rows):
            return "UNKNOWN", "local-counterexample"
        if "REGION_REFUTED" in states and any(
                r["status"] == "UNSUPPORTED" and r["reason"] == region_choice.REASON for r in self.rows):
            # A free port cannot witness a difference across an unmodeled choice.
            return "UNSUPPORTED", region_choice.REASON
        if "REGION_REFUTED" in states:
            return "REGIONS_REFUTED", None
        if contract.observes_memory(self.contract) and self.function:
            return self.function["status"], self.function["reason"]
        for status in ("UNSUPPORTED", "UNKNOWN"):
            if bad := next((r for r in self.rows if r["status"] == status), None):
                if status == "UNSUPPORTED" and bad["reason"] == region_choice.REASON:
                    # A choice can have a proof. Another gap of the function is the reason that there is none.
                    return status, next((g for g in blocked if g != region_choice.REASON), bad["reason"])
                return status, bad["reason"]
        if blocked:
            # An instruction that depends on the FP environment has a name in the report, also on one side only.
            return "UNSUPPORTED", float_env.reported(blocked) or blocked[0]
        if self.missing_extension_contract():
            return "UNSUPPORTED", "missing-extension-contract"
        if not states:
            return "UNKNOWN", "no changed region"
        return "REGIONS_PROVED", None

    def aliased(self):
        return any(u["kind"] == ALIAS for g in (self.old, self.new) for u in g.doc["unknowns"])

    def blocking(self):
        return [g["name"] for g in self.files["coverage.json"]["gaps"] if g["blocks"] != "composition"]

    def report(self):
        """Only the exact composition or refutation can decide the function."""
        status, reason = self.summary()
        # Keep local status available to realignment until all strategies have run.
        if status != "UNSUPPORTED" and self.diagram_limit and not (self.composed or self.refuted):
            status, reason = "UNKNOWN", self.diagram_limit
        basis = (None if self.composed and self.refuted else "function-theorem" if self.composed else "function-refutation" if self.refuted
                 else "regions" if self.rows else None)
        covered = self.files.get("coverage.json", {})
        ops = Counter(r["status"] for r in self.rows)
        function = self.function
        if function and function["status"] == "REGIONS_PROVED":
            function = dict(function, status=status)
        item = dict(status=status, function=function, basis=basis,
                    semanticKey=function_key(self.contract, {"old": self.old.doc, "new": self.new.doc})
                    if self.planner else None)
        if reason == region_choice.REASON and self.planner:
            reason = float_env.unresolved({"old": self.old.doc, "new": self.new.doc})
        if reason:
            item["reason"] = reason
        if self.selected and self.function:
            graphs = {s: self.files[f"graph.{s}.json"] for s in ("old", "new")}
            return dict(item, **profiles.summary(self.contract), semanticKey=function_key(self.contract, graphs),
                        comparison=self.comparison, scope="Function", assumptions=self.function["assumptions"],
                        certificateHash=self.function["certificateHash"], captureSource=self.capture["source"],
                        pairCheck=self.capture["pairCheck"]["status"], coverage="complete", gaps=[],
                        regions=[], regionCounts={}, regionInstances=0)
        if self.planner and not (self.refuted or self.composed):
            details = [a["detail"] for a in self.planner.attempts if a["strategy"] == "refute" and a["detail"]]
            if details:
                item["diagnostics"] = list(dict.fromkeys(details))
        if len(self.rounds) > 1:
            item["alignmentRounds"] = self.rounds
        graphs = [self.files[k] for k in ("graph.old.json", "graph.new.json") if k in self.files]
        if not self.selected and (boundary := float_boundary.found(*graphs)):
            item["floatBoundary"] = boundary
        item.update(
            comparison=self.comparison,
            captureSource=self.capture["source"], pairCheck=self.capture["pairCheck"]["status"],
            regions=self.rows,
            **(profiles.summary(self.contract) if self.planner else dict(direction=contract.DIRECTION, conclusion=conclusion())),
            **({k: v for k, v in self.contract.items() if k == "memory"} if self.planner else {}),
            assumptions=(self.function if self.composed or self.refuted else {}).get(
                "assumptions", contract.assumptions(self.contract)) if self.planner else [],
            scope="Function" if self.composed or self.refuted else "ValueSlice" if self.rows else None,
            coverage=covered.get("status", "none"), regionCounts=dict(ops), regionInstances=len(self.rows))
        if not self.planner:
            return dict(item, requestedProfile=self.requested, gaps=[dict(name=reason or self.reason)])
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
            maxGoalBytes=max((len(t.encode()) for t in (*self.texts_of.values(), *self.contextual)), default=0),
            **(dict(contextGoals=dict(requests=len(self.contextual), distinct=len(set(self.contextual)), proved=sum(
                self.answers[t]["status"] == "PROVED" for t in set(self.contextual)))) if self.contextual else {}),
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
        for name in evidence.planned(self.files.get("composition.json") or self.files.get("memory.json")):
            for part in (evidence.statement_name(name), name):
                (directory / part).write_bytes((batch / part).read_bytes())
            certificates.add(sha256((batch / name).read_bytes()))
        for x in self.files.get("composition.json", {}).get("contexts", []):
            for name in (x["rewrite"], x["certificate"]):
                if not (directory / name).exists():
                    (directory / name).write_bytes((batch / name).read_bytes())
            certificates.add(x["certificateSha256"])
        bound = {k: v for k, v in self.files.items() if k != "seeds.json"}
        complete = "proof-plan.json" in bound
        if not complete and not (self.selected and self.function):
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
                out.write(canonical(schema.check(row, "AttemptLog/v2")) + b"\n")
        return digest(record)


def profile_key(request):
    """Share a universal local statement only inside the same comparison semantics."""
    return request["entryPolicy"], profiles.cache_domain(request), proof.checker_digest()


def local_premises(text, policy, domains):
    """The first 'given' outputs of this exact rewrite are hypotheses. No cut input is frozen."""
    trapping, partial, given = header(text)
    return dict(entryPolicy=policy, domains=sorted(domains), rewriteSHA256=sha256(text.encode()),
                givenOutputs=given, undefinedDivision=trapping, partialResults=partial)


class Batch:
    """Collect the goals of one command, prove them once and write evidence."""

    def __init__(self, directory, command, *, cache=True, used_budget=None, clock=None, equiv=False, explain=False,
                 reverse_diagnostics=False, requested="auto"):
        self.requested = requested
        self.reverse_diagnostics = reverse_diagnostics
        self.equiv, self.explain = equiv, explain
        self.directory, self.command = directory, command
        self.budget = evidence.budget() if used_budget is None else schema.check(used_budget, "Budget/v2")
        self.clock = clock or Clock()
        self.cases, self.leaves = [], []
        root = os.environ.get("GMIR_CACHE") if cache else None
        self.store = ProofCache(root, proof.checker_digest())
        self.answers, self.rewrites, self.later = {}, {}, {}
        self.proof_dirs = {}

    def proof_dir(self, case):
        """Keep text-addressed files in the same partitions as the answers.

        Standalone statements are replayed from the run root. Each function
        copies its own partition's certificates into its evidence directory.
        """
        if not case or not case.planner:
            return self.directory
        key = profile_key(case.contract)
        if key not in self.proof_dirs:
            path = self.directory
            if self.leaves or self.proof_dirs:
                path = path / ("profile-" + digest(key))
                path.mkdir()
            self.proof_dirs[key] = path
        return self.proof_dirs[key]

    def add(self, texts, name, capture, comparison, put, limit=None, *, selected=False):
        """Queue one function. `put` receives its finished report row."""
        case = Case(texts, name, capture, comparison, self.budget, self.clock, self.requested, selected)
        self.cases.append((case, put, limit))
        return case

    def local(self, text, name, source, put):
        """A supplied region has exactly one goal and no enclosing function claim."""
        self.leaves.append((text, name, source, put))

    def turn(self):
        """Give each function without a verdict its other plans with as few gaps, also with facts. See `Case.tied`."""
        first = {}
        for _ in range(self.budget["maxAlignments"] - 1):
            found = [(case, plans[0]) for case, *_ in self.cases if (plans := case.tied())]
            if not found:
                break
            for case, plan in found:
                if not case.rounds:
                    case.note_round()
                first.setdefault(id(case), (case, case.realign(plan)))
            again = [case for case, _ in found]
            fresh = self.prove_more(again)
            for case in again:
                case.settle(self.answers)
            self.plan_choices(again)
            with self.clock("compose_ms"), ThreadPoolExecutor(COMPOSERS) as pool:
                list(pool.map(lambda case: case.compose(self.proof_dir(case)), again))
            self.add_facts(again)
            for case in again:
                policy = profile_key(case.contract)
                goals = {(policy, t) for _, t in case.goals()}
                case.note_round(len(goals - fresh), len(goals & fresh), facts=True)
                case.prefer(first)
        for case, kept in first.values():
            if not (case.composed or case.refuted):
                case.restore(kept)

    def add_facts(self, cases=None):
        """Try the facts of the old side, including demands exposed by rejected memory steps."""
        cases = [case for case, *_ in self.cases] if cases is None else cases
        with self.clock("compose_ms"), ThreadPoolExecutor(COMPOSERS) as pool:
            found = [(c, p) for c, p in zip(cases, pool.map(lambda case: case.propose_context(), cases)) if p]
        while found:
            for case, proposal in found:
                case.contextual += proposal.texts()
            self.prove_texts([(c, t) for c, p in found for t in p.texts()], "context")
            with self.clock("compose_ms"), ThreadPoolExecutor(COMPOSERS) as pool:
                more = pool.map(lambda x: x[0].compose_context(self.proof_dir(x[0]), x[1], x[0].answers), found)
                found = [pair for pair, retry in zip(found, more) if retry]

    def prove_more(self, cases):
        """Prove the statements of a later alignment round. A statement with an answer is not proved again."""
        return self.prove_texts([(case, t) for case in cases for _, t in case.goals()], "realigned")

    def plan_choices(self, cases):
        """Prove the statements about choices of all functions together: each batch checks the library once."""
        self.prove_texts([(case, t) for case in cases for t in case.plan_choices()], "choices")

    def prove_texts(self, requests, kind):
        """Prove the statements that have no answer yet. `kind` names the row of the counts in `rewrites`."""
        fresh, submitted = self.prove_requests((case, None, text) for case, text in requests)
        if requests:
            # A later alignment round can ask again, so the counts of one kind are sums. `distinct` counts a text once.
            asked, sent = self.later.setdefault(kind, ([], set()))
            asked.extend(t for _, t in requests)
            sent |= submitted
            self.rewrites[kind] = rewrite_stats(asked, sent)
        return fresh

    def prove_requests(self, requests):
        """Batch kernel work across contracts, keeping each application in its own domain."""
        from verify import verify_batch
        groups, policies = {}, {}
        for case, rid, text in requests:
            if case not in policies:
                policies[case] = profile_key(case.contract)
            policy = policies[case]
            if text in self.answers.setdefault(policy, {}):
                continue
            group = groups.setdefault(policy[0], {})
            group.setdefault((policy, text), (case, rid))

        fresh, submitted = set(), set()
        for group in groups.values():
            keys, premises, dags, known, directories = {}, {}, {}, {}, {}
            for item, (case, rid) in group.items():
                policy, text = item
                fresh.add(item)
                directories[item] = self.proof_dir(case)
                premises[item] = local_premises(text, policy[0], [policy[1]])
                dags[item] = case.statements[rid]["dag"] if rid is not None else dict(rewrite=text)
                identity = dict(statement=case.key(rid)) if rid is not None else dict(checkerDeps=policy[2])
                keys[item] = digest(dict(identity, premises=premises[item]))
            try:
                with self.clock("cache_ms"):
                    for item in sorted(group, key=keys.get):
                        hit = self.store.get(keys[item], dags[item], premises=premises[item])
                        text = item[1]
                        if hit and hit["certificate"]["body"]["rewrite"] == text:
                            known[directories[item], text] = hit["certificate"]
                with self.clock("prove_ms"):
                    rows = verify_batch(next(iter(directories.values())), [t for _, t in group], {},
                                        directories=list(directories.values()), known=known, submitted=submitted,
                                        explain=self.explain, regions=True)
                for item, answer in zip(group, rows, strict=True):
                    policy, text = item
                    directory = directories[item]
                    if answer.get("certificate"):
                        data = (directory / answer["certificate"]).read_bytes()
                        answer["certificateSHA256"] = sha256(data)
                        if (directory, text) not in known:
                            self.store.put(keys[item], dags[item], answer["status"], json.loads(data),
                                           premises=premises[item])
                    self.answers[policy][text] = answer
            finally:
                self.store.release()
        return fresh, submitted

    def realign(self):
        """Give each function whose composition failed its next plans, within `maxAlignments`."""
        first = {}
        for case, *_ in self.cases:
            if case.planner and (case.function is not None or case.wants_other_plan()):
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
                case.settle(self.answers)
            self.plan_choices(again)
            with self.clock("compose_ms"), ThreadPoolExecutor(COMPOSERS) as pool:
                list(pool.map(lambda case: case.compose(self.proof_dir(case)), again))
            for case in again:
                policy = profile_key(case.contract)
                goals = {(policy, t) for _, t in case.goals()}
                case.note_round(len(goals - fresh), len(goals & fresh))
                case.prefer(first)
        for case, kept in first.values():
            if not (case.composed or case.refuted):
                case.restore(kept)

    def prove(self):
        if (self.equiv or self.reverse_diagnostics) and self.cases:
            raise ValueError("function equivalence requires two directed contracts")
        from verify import verify_batch
        requests = []
        for case, *_ in self.cases:
            if case.planner:
                self.proof_dir(case)
                requests.extend((case, rid, text) for rid, text in case.goals())
        _, submitted = self.prove_requests(requests)
        local = [text for _, _, text in requests]
        if self.leaves:
            local.extend(text for text, *_ in self.leaves)
            texts = list(dict.fromkeys(text for text, *_ in self.leaves))
            with self.clock("prove_ms"):
                rows = verify_batch(self.directory, texts, {}, submitted=submitted, equiv=self.equiv,
                                    explain=self.explain, reverse_diagnostics=self.reverse_diagnostics)
            self.answers[None] = dict(zip(texts, rows, strict=True))
            for answer in rows:
                if answer.get("certificate"):
                    answer["certificateSHA256"] = sha256((self.directory / answer["certificate"]).read_bytes())
        self.rewrites = {name: rewrite_stats(group, submitted) for name, group in
                         (("local", local), ("distinct", list(dict.fromkeys(local))))}

    def finish(self):
        """Fill every report row. Return the manifest index."""
        self.prove()
        index = []
        for case, *_ in self.cases:
            case.settle(self.answers)
        self.plan_choices([case for case, *_ in self.cases])
        with self.clock("compose_ms"), ThreadPoolExecutor(COMPOSERS) as pool:
            # Each function has its own Lean process. The processes share nothing.
            list(pool.map(lambda entry: entry[0].compose(self.proof_dir(entry[0])), self.cases))
        # An expansion can absorb the definitions that supply a contextual proof.
        # Discharge the original obligations before replacing them by a wider cut.
        self.add_facts([c for c, *_ in self.cases if c.release and c.wants_other_plan()])
        self.realign()
        self.add_facts()
        self.turn()
        with self.clock("compose_ms"), ThreadPoolExecutor(COMPOSERS) as pool:
            list(pool.map(lambda case: case.compose_joint_return(self.proof_dir(case)),
                          (case for case, *_ in self.cases if not case.composed and not case.refuted)))
        for k, (case, put, limit) in enumerate(self.cases):
            row = case.report()
            # The capture written as evidence decides the restriction, as in strict replay
            # (region_replay.check_index). A caller cannot leave it out.
            gaps = contract.capture_gaps(case.capture)
            if gaps:
                limit = limit or (case.capture["trust"]["capture"] if "untrusted-capture" in gaps else ", ".join(gaps))
            if limit and row["status"] not in ("NO_GMIR_CHANGE", "TOOL_ERROR") and (
                    row["status"] != "UNSUPPORTED" or gaps and case.planner and not case.unchanged):
                row.update(status="UNKNOWN", reason=limit, basis=None)
            put(row)
            path = f"evidence/{k:04d}-{case.name[:80]}"
            with self.clock("evidence_ms"):
                sha = case.write(self.directory / path, self.proof_dir(case))
            pairing = case.capture["pairing"]
            index.append(dict(path=path, comparison=case.comparison, input=str(pairing["input"]),
                              **{"pass": pairing["pass"]}, occurrence=pairing["occurrence"] or 0, function=case.name,
                              status=row["status"], reason=row.get("reason"), sha256=sha,
                              basis=row.get("basis"), conclusion=row.get("conclusion") or conclusion(),
                              direction=row["direction"], semanticKey=row["semanticKey"]))
        for text, name, source, put in self.leaves:
            row = dict(self.answers[None][text])
            row.update(scope="ValueSlice", comparison="target_refines_source",
                       direction=contract.DIRECTION, conclusion="equivalence" if self.equiv else "rewrite_refinement",
                       basis="region-certificate" if row.get("certificate") else None)
            put(row)
            if not self.equiv and "forward" in row:
                row.update(status=row["forward"]["status"], reason=row["forward"].get("reason"))
            path = f"evidence/{len(index):04d}-region"
            entry = dict(path=path, comparison=row["comparison"], input=source, function=name,
                         occurrence=0, **{"pass": None}, direction=row["direction"],
                         conclusion=row["conclusion"], status=row["status"], basis=row["basis"],
                         reason=row.get("reason"), semanticKey=row.get("semanticKey"))
            directory = self.directory / path
            directory.mkdir(parents=True)
            manifest = dict(schema="RegionStatement/v1", claim=entry, rewrite=row["rewrite"],
                            certificate=row.get("certificate"), certificateHash=row.get("certificateSHA256"),
                            checkerDeps=proof.checker_digest())
            (directory / "manifest.json").write_bytes(canonical(manifest) + b"\n")
            index.append(dict(entry, sha256=digest(manifest)))
        with self.clock("evidence_ms"):
            run = schema.stamp("RunIndex/v1", command=self.command, manifests=index)
            evidence.write(self.directory, "run.json", schema.check(run, "RunIndex/v1"))
        with (self.directory / "timing.jsonl").open("ab") as out:
            out.write(canonical(schema.check(self.clock.row(self.command), "Timing/v2")) + b"\n")
        return run

    def totals(self, rows):
        """Report fields that describe the whole command."""
        rows = list(rows)
        changed = [r for r in rows if r["status"] not in ("NO_GMIR_CHANGE", "NO_COMPARABLE_GMIR")]
        good = sum((bool(r.get("regions")) or r.get("scope") == "Function" and
                    r.get("semanticProfile") in ("machine-v1", "gmir-to-machine-v1"))
                   and r["status"] not in ("UNSUPPORTED", "INVALID_INPUT") for r in changed)
        regions = [x for r in rows for x in r.get("regions") or ()]
        # A stored library check of a test run is not a check. Other runs do not have this field.
        stats = self.clock.counted()
        reuses, replays = (stats[k] for k in ("library_reuse_count", "library_replay_reuse_count"))
        return dict(schema="Report/v3", revision=1, regionCounts=dict(Counter(x["status"] for x in regions)),
                    regionInstances=len(regions), uniqueGoals=len({x["statementKey"] for x in regions}),
                    bindingChecks=sum(r.get("bindingChecks", 0) for r in rows),
                    basisCounts=dict(Counter(r["basis"] for r in rows if r.get("basis"))),
                    rewrites=self.rewrites, supportedShare=good / len(changed) if changed else None,
                    cache=dict(hits=self.store.hits, misses=self.store.misses, waits=self.store.waits),
                    libraryChecks=stats["library_check_count"], leanProcesses=stats["lean_processes"],
                    **(dict(libraryReuses=reuses) if reuses else {}),
                    **(dict(libraryReplayReuses=replays) if replays else {}))


def rewrite_stats(texts, submitted):
    sizes = [len(t.encode()) for t in texts]
    return dict(requests=len(texts), distinct=len(set(texts)), bytes=sum(sizes), maxBytes=max(sizes, default=0),
                submitted=len(submitted.intersection(texts)))


def pairing(function, *, source, build=None, pipeline=None, passes=None, occurrence=0, log=None, head=None):
    return dict(build=build, input=str(source), pipeline=pipeline, passName=None, occurrence=occurrence,
                function=function, log=log, head=head, **{"pass": passes})
