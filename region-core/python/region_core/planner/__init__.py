"""Choose the next attempt within a budget. Phase 2 extends this module.

The planner never edits a contract, an observation or a module's result. It
asks the aligner for a plan with a new id and closes that plan again.
"""
from itertools import islice
import time

from .. import alignment, schema
from ..canon import RegionError, expand, local_id
from ..closure import close
from ..graph.relate import Steps, only_traps, pairs_of

FAILURES = ("need-stronger-fact", "need-weaker-interface", "missing-source", "try-other-cut",
            "needs-expansion", "verifier-limit")


class Planner:
    """Drive one pair of functions until its statements can go to a prover.

    `evaluate(dag)` returns a concrete counterexample or None. It only vetoes.
    `witness` is an untrusted function-level difference, or None.
    """

    def __init__(self, old, new, contract, budget, plans, evaluate, witness=None):
        self.old, self.new, self.contract, self.budget = old, new, contract, budget
        self.plans, self.evaluate, self.witness = list(plans), evaluate, witness
        self.plan, self.others = self.plans[0], self.plans[1:]
        self.attempts, self.expansions, self.last = [], 0, None
        self.closed = self.local = None
        self.failed = {}
        self.exhausted = False
        self.retries, self.retry_seconds = 0, 0.0

    def log(self, strategy, *, failure=None, at=None, source="structure", witness=None, truncated=False, scope=None,
            detail=None):
        row = schema.stamp("AttemptLog/v1", parent=self.last, strategy=strategy, scope=scope or self.plan.doc["id"],
                           budget=self.budget, source=source, failure=failure, at=at, truncated=truncated,
                           witness=witness, trusted=False, cost=dict(self.plan.stats), detail=detail)
        row["id"] = local_id(dict(row, sequence=len(self.attempts)))
        self.attempts.append(row)
        self.last = row["id"]
        return row

    def prepare(self):
        """Close regions and repair the failures that samples reveal."""
        self.log("align", truncated=self.plan.doc["truncated"])
        for v in self.plan.vetoes:
            self.log("rank-port", failure="try-other-cut", at=v["new"], source=v["source"], witness=v)
        self.measure()
        while self.over_limit() and self.others:
            region = self.over_limit()
            self.log("close", failure="verifier-limit", at=region, detail=self.closed.failures[region][2])
            self.plan = self.others.pop(0)
            self.log("realign", failure="try-other-cut", at=region)
            self.retry()
        if region := self.over_limit():
            self.log("close", failure="verifier-limit", at=region, detail=self.closed.failures[region][2])
            self.log("realign", failure="try-other-cut", at=region, detail="no other plan")
        while not self.witness and (bad := self.weak_region()):
            if not self.repair(bad):
                break
        if self.failed and not self.witness:
            self.fall_back()

    def fall_back(self):
        """Use another plan when it leaves no local difference."""
        kept = self.plan, self.closed, self.local
        while self.others:
            self.plan = self.others.pop(0)
            self.retry()
            if not self.local:
                region = self.over_limit()
                self.log("realign", failure="verifier-limit" if region else "try-other-cut", at=region,
                         detail=self.closed.failures[region][2] if region else None)
                self.failed = {}
                return
        self.plan, self.closed, self.local = kept

    def retry(self, release=None, previous=None):
        """Subset of closure time spent replanning and evaluating another candidate."""
        start = time.monotonic()
        if release is not None:
            self.plan = alignment.replan(previous, self.old, self.new, release)
        self.measure()
        self.retries += 1
        self.retry_seconds += time.monotonic() - start

    def measure(self):
        self.closed, self.local = self.measured(self.plan)

    def measured(self, plan):
        closed, local = close(plan, self.old, self.new, self.contract, self.budget["limits"]), {}
        for r in closed.regions:
            if r["id"] not in closed.failures:
                found = self.evaluate(closed.statements[r["id"]]["dag"])
                if found:
                    local[r["id"]] = found
        return closed, local

    def divide(self, name, tries=16):
        """Return a plan that cuts one region where a value goes from one block to another, or None.

        Each such value needs a mate of the same type in the aligned block of the other side. The samples
        select the mates. The region that computes a pair has to prove it, and the reader takes it as an input.
        """
        region = next(r for r in self.closed.regions if r["id"] == name)
        blocks, sides = Steps(self.plan.doc, self.old, self.new).blocks, []
        for g, side in ((self.old, "source"), (self.new, "target")):
            own = set(expand(region[side]["coveredIds"], len(g.instrs)))
            sides.append([v for i in sorted(own) for v in g.results[i]
                          if any(u in own and g.home[u] != g.home[i] for u, _ in g.uses[v])])
        left, right = sides
        if not 1 <= len(left) == len(right) <= 8:
            return None  # The number of orders grows with the factorial.

        def mates(v, w):
            return self.old.types[v] == self.new.types[w] and blocks.get(self.old.home_of(v)) == self.new.home_of(w)

        def orders(k, rest):
            if k == len(left):
                yield ()
            for w in rest:
                if mates(left[k], w):
                    yield from ((w, *more) for more in orders(k + 1, [x for x in rest if x != w]))
        for row in islice(orders(0, right), tries):
            joints = [(self.old.name(v), self.new.name(w)) for v, w in zip(left, row, strict=True)]
            try:
                plan = alignment.replan(self.plan, self.old, self.new, joints=joints)
                closed, local = self.measured(plan)
            except RegionError:
                continue  # For example, the regions rely on each other.
            if not closed.failures and not local:
                return plan
        return None

    def cut(self, joints):
        """Return a plan in which a region ends at each value pair of `joints` (old name, new name), or None."""
        try:
            plan = alignment.replan(self.plan, self.old, self.new, joints=joints)
            closed, local = self.measured(plan)
        except (RegionError, KeyError):
            return None     # For example, the regions rely on each other.
        return None if closed.failures or local or plan.doc["id"] == self.plan.doc["id"] else plan

    def over_limit(self):
        return next((r for r, f in self.closed.failures.items() if f[1] == "verifier-limit"), None)

    def weak_region(self):
        return next((r for r in self.closed.regions if r["id"] in self.local and r["id"] not in self.failed), None)

    def readers(self, region):
        """Context pairs that read an output and could join the region."""
        pairs = set()
        for out in region["exits"][0]["outputs"]:
            for x in out["uses"]:
                if x["kind"] == "operand" and self.movable(x["old"], x["new"]):
                    pairs.add((self.old.index[x["old"]], self.new.index[x["new"]]))
        return pairs

    def writers(self, region):
        """Context pairs that define an input of the region."""
        pairs = set()
        for p in region["entry"]["inputs"]:
            if p["old"] and p["new"]:
                i, j = (g.producer(g.lookup[p[s]]) for g, s in ((self.old, "old"), (self.new, "new")))
                if i is not None and j is not None and self.movable(self.old.instrs[i]["id"], self.new.instrs[j]["id"]):
                    pairs.add((i, j))
        return pairs

    def chain(self, region, limit=128):
        """All context pairs that the region reads or that read it, directly or not."""
        partner = dict(pairs_of(self.plan.context, self.old, self.new))
        found = set()
        for start, following in ((self.writers(region), self.before), (self.readers(region), self.after)):
            todo, seen = sorted(start), set()
            while todo and len(found) < limit:
                i, j = todo.pop()
                if (i, j) in seen:
                    continue
                seen.add((i, j))
                found.add((i, j))
                for k in following(i):
                    if k in partner and self.movable(self.old.instrs[k]["id"], self.new.instrs[partner[k]]["id"]):
                        todo.append((k, partner[k]))
        return found

    def wider(self, region):
        """The context pairs to release if the solver refutes a region that later instructions still read."""
        return self.chain(region) & set(pairs_of(self.plan.context, self.old, self.new))

    def before(self, i):
        return [k for v in self.old.operands[i] if (k := self.old.producer(v)) is not None]

    def after(self, i):
        return [k for v in self.old.results[i] for k, _ in self.old.uses[v]]

    def movable(self, a, b):
        i, j = self.old.index[a], self.new.index[b]
        ins = self.old.instrs[i]
        if any(self.old.value[v][0] == "entry" for v in self.old.operands[i]):
            # A copy of an entry location is the input itself.
            return False
        return (ins["defs"] and ins["valueIdentity"] == "structural" and only_traps(ins)
                and not self.old.is_phi[i] and ins["opKey"] != "const" and self.new.instrs[j]["defs"])

    def repair(self, region):
        """Try a wider region. Keep it only when the samples then agree."""
        found = self.local[region["id"]]
        if self.expansions >= self.budget["maxExpansions"]:
            self.failed[region["id"]] = found
            self.exhausted = True
            self.log("expand", failure="needs-expansion", at=region["id"], truncated=True, witness=visible(found))
            return True
        down, up = self.readers(region), self.writers(region)
        context = set(pairs_of(self.plan.context, self.old, self.new))
        before = self.plan, self.closed, self.local
        tried = []
        for failure, release in (("need-weaker-interface", down), ("need-stronger-fact", up),
                                 ("need-weaker-interface", down | up)):
            release = release & context
            if not release or release in [t[1] for t in tried]:
                continue
            self.retry(release, before[0])
            owner = self.holder(region)
            good = owner is not None and owner not in self.local and owner not in self.closed.failures
            tried.append((failure, release, self.plan, self.closed, self.local, good))
            if good:
                break
        if tried and not tried[-1][5]:
            # A chain of operations can be longer than the number of expansions.
            release = self.chain(region) & context
            if release and release not in [t[1] for t in tried]:
                self.retry(release, before[0])
                if not self.local and not self.closed.failures:
                    tried.append(("needs-expansion", release, self.plan, self.closed, self.local, True))
        if not tried:
            self.failed[region["id"]] = found
            return True
        best = next((t for t in tried if t[5]), None)
        if best is None:
            # Continue from the widest step when it stays inside the limits.
            wide = [t for t in tried if not t[3].failures]
            best = wide[-1] if wide and self.expansions + 1 < self.budget["maxExpansions"] else None
        if best is None:
            self.plan, self.closed, self.local = before
            self.failed[region["id"]] = found
            self.log("expand", failure="try-other-cut", at=region["id"], witness=visible(found), source="data")
            return True
        self.expansions += 1
        self.plan = before[0]
        self.log("expand", failure=best[0], at=region["id"], witness=visible(found), source="data",
                 detail=f"{len(best[1])} context pairs join the region")
        self.plan, self.closed, self.local = best[2:5]
        return True

    def holder(self, region):
        """Find the region that now contains the operations of an earlier one."""
        for side in ("source", "target"):
            for lo, _ in region[side]["coveredIds"]:
                for r in self.closed.regions:
                    if any(a <= lo < b for a, b in r[side]["coveredIds"]):
                        return r["id"]
        mine = {(x["old"], x["new"]) for o in region["exits"][0]["outputs"] for x in o["uses"] if "index" in x}
        for r in self.closed.regions:
            ids = {self.old.instrs[i]["id"] for a, b in r["source"]["coveredIds"] for i in range(a, b)}
            if any(a in ids for a, _ in mine):
                return r["id"]
        return None

    def unmodeled(self, region):
        """Name an unmodeled producer. Its results may never take such values."""
        for p in region["entry"]["inputs"]:
            for g, side in ((self.old, "old"), (self.new, "new")):
                i = None if p[side] is None else g.producer(g.lookup[p[side]])
                effects = i is not None and g.instrs[i]["effects"]
                if effects and effects["unknowns"]:
                    return effects["unknowns"][0]
        return None

    def at_observation(self, region):
        """A local difference counts when no reader can still hide it."""
        return not self.readers(region) and not any(
            x["kind"] == "region" for out in region["exits"][0]["outputs"] for x in out["uses"])

    def settle(self, region, status):
        """Turn a proof result into the reported region status."""
        if status == "REFUTED" and not self.witness and (name := self.unmodeled(region)):
            return "UNSUPPORTED", name
        if status == "REFUTED" and not self.witness and not self.at_observation(region):
            self.log("prove", failure="try-other-cut", at=region["id"])
            return "UNKNOWN", "local-counterexample"
        return {"PROVED": ("REGION_PROVED", None), "REFUTED": ("REGION_REFUTED", None)}.get(status, (status, None))


def visible(found):
    return dict(inputs=[str(x) for x in found["inputs"]], output=found["output"], old=str(found["old"]),
                new=str(found["new"]))
