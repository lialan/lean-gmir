"""Choose the next attempt within a budget. Phase 2 extends this module.

The planner never edits a contract, an observation or a module's result. It
asks the aligner for a plan with a new id and closes that plan again.
"""
from collections import deque
from itertools import islice
import time

from .. import alignment, schema
from ..canon import RegionError, expand, local_id
from ..closure import close
from ..graph.relate import Steps, only_traps, pairs_of
from ..keys import operation

FAILURES = ("need-stronger-fact", "need-weaker-interface", "missing-source", "try-other-cut",
            "needs-expansion", "verifier-limit")


class Planner:
    """Close structural plans before submitting their obligations."""

    def __init__(self, old, new, contract, budget, plans):
        self.old, self.new, self.contract, self.budget = old, new, contract, budget
        self.plans = list(plans)
        self.plan, self.others = self.plans[0], deque(self.plans[1:])
        self.attempts, self.expansions, self.last = [], 0, None
        self.closed = None
        self.retries, self.retry_seconds = 0, 0.0

    def log(self, strategy, *, failure=None, at=None, source="structure", truncated=False, scope=None,
            detail=None):
        row = schema.stamp("AttemptLog/v2", parent=self.last, strategy=strategy, scope=scope or self.plan.doc["id"],
                           budget=self.budget, source=source, failure=failure, at=at, truncated=truncated,
                           cost=dict(self.plan.stats), detail=detail)
        row["id"] = local_id(dict(row, sequence=len(self.attempts)))
        self.attempts.append(row)
        self.last = row["id"]
        return row

    def prepare(self):
        """Close regions and retry plans that exceed the verifier limits."""
        self.log("align", truncated=self.plan.doc["truncated"])
        self.closed = self.measured(self.plan)
        while self.others and (region := self.over_limit()):
            self.log("close", failure="verifier-limit", at=region, detail=self.closed.failures[region][2])
            self.plan = self.others.popleft()
            self.log("realign", failure="try-other-cut", at=region)
            self.retry()
        if region := self.over_limit():
            self.log("close", failure="verifier-limit", at=region, detail=self.closed.failures[region][2])
            self.log("realign", failure="try-other-cut", at=region, detail="no other plan")

    def retry(self, release=None, previous=None):
        """Subset of closure time spent closing another plan."""
        start = time.monotonic()
        if release is not None:
            self.plan = alignment.replan(previous, self.old, self.new, release)
        self.closed = self.measured(self.plan)
        if region := self.over_limit():
            self.log("close", failure="verifier-limit", at=region, detail=self.closed.failures[region][2])
        self.retries += 1
        self.retry_seconds += time.monotonic() - start

    def measured(self, plan):
        return close(plan, self.old, self.new, self.contract, self.budget["limits"])

    def divide(self, name, tries=16):
        """Return a plan that cuts one region where a value goes from one block to another, or None.

        Each such value needs a mate of the same type in the aligned block of the other side. The region that computes a pair has to prove it, and the reader takes it as an input.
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
                return
            op = operation(self.old, self.old.producer(left[k]))
            for w in sorted(rest, key=lambda v: operation(self.new, self.new.producer(v)) != op):
                if mates(left[k], w):
                    yield from ((w, *more) for more in orders(k + 1, [x for x in rest if x != w]))
        for row in islice(orders(0, right), tries):
            joints = [(self.old.name(v), self.new.name(w)) for v, w in zip(left, row, strict=True)]
            try:
                plan = alignment.replan(self.plan, self.old, self.new, joints=joints)
                closed = self.measured(plan)
            except RegionError:
                continue  # For example, the regions rely on each other.
            if not closed.failures:
                return plan
        return None

    def cut(self, joints):
        """Return a plan in which a region ends at each value pair of `joints` (old name, new name), or None."""
        try:
            plan = alignment.replan(self.plan, self.old, self.new, joints=joints)
            closed = self.measured(plan)
        except (RegionError, KeyError):
            return None     # For example, the regions rely on each other.
        return None if closed.failures or plan.doc["id"] == self.plan.doc["id"] else plan

    def over_limit(self):
        return next((r for r, f in self.closed.failures.items() if f[1] == "verifier-limit"), None)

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
        """The context pairs to release around an open local obligation."""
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
        if status == "REFUTED" and (name := self.unmodeled(region)):
            return "UNSUPPORTED", name
        if status == "REFUTED" and not self.at_observation(region):
            self.log("prove", failure="try-other-cut", at=region["id"])
            return "UNKNOWN", "local-counterexample"
        return {"PROVED": ("REGION_PROVED", None), "REFUTED": ("REGION_REFUTED", None)}.get(status, (status, None))
