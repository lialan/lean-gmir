"""Locate a rewrite before semantic projection. This is search, never a function proof.

An independent expression can be checked even if an enclosing function has
no model. Its input words are universally quantified. Leave the full inputs
and every effect in the function sent to the normal checker and replay.
"""
from collections import Counter, defaultdict
from difflib import SequenceMatcher
import re

from mir import REGISTER, read_rewrite
from region_graph import flags_of, read_functions


# Only plain virtual operations may be classified outside the dependency
# cone. In particular no physical writes, control, division or strict FP.
VALUES = frozenset("""
COPY G_CONSTANT G_FCONSTANT G_ADD G_SUB G_MUL G_AND G_OR G_XOR G_SHL G_LSHR G_ASHR
G_ROTL G_ROTR G_BSWAP G_BITREVERSE G_CTPOP G_CTLZ G_CTTZ G_ICMP G_SELECT
G_TRUNC G_SEXT G_ZEXT G_ANYEXT G_BITCAST G_FNEG G_FABS G_FADD G_FSUB G_FMUL
G_FREM G_FDIV G_FSQRT G_FMA G_FPOW G_BUILD_VECTOR G_CONCAT_VECTORS
G_EXTRACT_VECTOR_ELT G_INSERT_VECTOR_ELT G_SHUFFLE_VECTOR G_UNMERGE_VALUES
G_MERGE_VALUES G_PTR_ADD G_ADDRSPACE_CAST G_PTRTOINT G_INTTOPTR
""".split())
SCALAR = re.compile(rf"({REGISTER}):_\(([is][1-9]\d{{0,2}})\) = (.+)")
SITE = re.compile(r"\bbb\.\d+/\d+\b")


def value(item):
    return (item["opcode"] in VALUES and item["defs"] and not item["flags"]
            and not re.search(r"\$|::|[;{}]|\b(?:implicit|implicit-def|undef)\b", item["text"])
            and all(r.startswith("%") for r in item["defs"] + item["uses"]))


def numbered(function):
    ids = {b["name"]: i for i, b in enumerate(function["blocks"])}
    counts = Counter()
    rows = {}
    for item in function["body"]:
        if "opcode" in item:
            k = ids[item["block"]]
            rows[f"bb.{k}/{counts[k]}"] = item
            counts[k] += 1
    return rows


def closure(seed, edges):
    seen = set(seed)
    todo = list(seen)
    while todo:
        for node in edges.get(todo.pop(), ()):
            if node not in seen:
                seen.add(node)
                todo.append(node)
    return seen


def classify(rows, delta, straight):
    """Follow changed values to consumers, then collect their inputs.

    Do not walk back out to every other reader of an unchanged input.
    Keep effects and unknown operations and their producers as context.
    """
    if not straight:
        return {k: "IN_DIFF" if k in delta else "DEPENDENCY" for k in rows}
    defs, users = defaultdict(set), defaultdict(set)
    for site, item in rows.items():
        # Physical names are not SSA. In particular a return register
        # often reuses the name of an incoming argument.
        for r in item["defs"]:
            if r.startswith("%"):
                defs[r].add(site)
        for r in item["uses"]:
            if r.startswith("%"):
                users[r].add(site)
    down, up = defaultdict(set), defaultdict(set)
    for reg in defs.keys() & users.keys():
        for producer in defs[reg]:
            down[producer].update(users[reg])
        for reader in users[reg]:
            up[reader].update(defs[reg])
    needed = closure(delta, down)
    # Separate terminal physical copies do not connect all returned
    # values. A physical write earlier in the block might alias a read.
    outputs = set()
    for site, item in reversed(rows.items()):
        if not re.fullmatch(rf"\$\w+ = COPY {REGISTER}\(\w+\)|"
                            r"(?:S_ENDPGM 0|RET_ReallyLR|PseudoRET|RetRA|SI_RETURN)"
                            r"(?:,? implicit \$\w+)*", item["text"]):
            break
        outputs.add(site)
    for site, item in rows.items():
        if site not in outputs and not value(item):
            needed.add(site)
    needed = closure(needed, up) | outputs
    return {site: "IN_DIFF" if site in delta else "DEPENDENCY" if site in needed else "UNRELATED"
            for site in rows}


def analyze(texts, name):
    try:
        functions = [read_functions(t)[name] for t in texts]
        sides = [numbered(f) for f in functions]
    except (KeyError, ValueError):
        return None
    straight = all(len(f["blocks"]) == 1 and flags_of(f)["isSSA"] is True
                   and not f["blocks"][0].get("bundles") for f in functions)
    for rows in sides:
        names = [r for item in rows.values() for r in item["defs"] if r.startswith("%")]
        straight &= len(set(names)) == len(names)
    keys = [[(i["block"], i["text"]) for i in rows.values()] for rows in sides]
    if keys[0] == keys[1]:
        return None
    # Bound the cost on long runs of repeated machine instructions. A
    # conservative larger diff loses precision but never removes a change.
    delta = [set(s) for s in sides]
    if len(keys[0]) * len(keys[1]) <= 4_000_000:
        names = [list(s) for s in sides]
        for a, b, length in SequenceMatcher(None, *keys, autojunk=False).get_matching_blocks():
            for k, start in enumerate((a, b)):
                delta[k].difference_update(names[k][start:start + length])
    labels = [classify(rows, changes, straight) for rows, changes in zip(sides, delta)]
    # Context needed on either side is required on both sides.
    common = [[s for s in rows if s not in d] for rows, d in zip(sides, delta)]
    for a, b in zip(*common, strict=True):
        if labels[0][a] != labels[1][b]:
            labels[0][a] = labels[1][b] = "DEPENDENCY"
    return Scope(sides, labels, straight)


class Scope:
    def __init__(self, sides, labels, straight):
        self.sides, self.labels, self.straight = sides, labels, straight

    def describe(self, case=None, reason=""):
        result = {}
        for side, rows, labels in zip(("old", "new"), self.sides, self.labels):
            gaps = defaultdict(set)
            if case is not None:
                graph = case.files.get(f"graph.{side}.json", {})
                for ins in graph.get("instrs", ()):
                    for gap in (ins["effects"] or {}).get("unknowns", ()):
                        if gap != "nondeterministic-value" and ins["id"] in labels:
                            gaps[ins["id"]].add(gap)
            result[side] = dict(counts=dict(Counter(labels.values())),
                                changed=[k for k in labels if labels[k] == "IN_DIFF"],
                                gaps=[dict(at=k, opcode=rows[k]["opcode"], kind=labels[k], reasons=sorted(v))
                                      for k, v in gaps.items()])
        # A diagnostic without a side must not be attributed to one side
        # by guessing. Keep both possible locations, even if they differ.
        if match := SITE.search(reason or ""):
            k = match[0]
            result["locations"] = {side: dict(at=k, opcode=rows[k]["opcode"], kind=labels[k])
                                   for side, rows, labels in zip(("old", "new"), self.sides, self.labels) if k in rows}
        return result

    def rewrite(self):
        """One contiguous, pure scalar SSA rewrite with an unchanged interface.

        No unchanged unsupported instruction enters this statement. Require
        all changed instructions to be included and all live results returned.
        Only the statement itself, not its embedding, is certified here.
        """
        if not self.straight or not any("UNRELATED" in x.values() for x in self.labels):
            return None
        parts, inputs, outputs = [], {}, []
        for rows, labels in zip(self.sides, self.labels):
            items = list(rows.values())
            diff = [i for i, s in enumerate(rows) if labels[s] == "IN_DIFF"]
            if not diff or diff[-1] - diff[0] + 1 != len(diff):
                return None
            defs = {}
            for i, item in enumerate(items):
                for reg in item["defs"]:
                    if reg.startswith("%"):
                        if reg in defs:
                            return None
                        defs[reg] = i, SCALAR.fullmatch(item["text"])
            local = set()
            constants = set()
            for i in diff:
                item = items[i]
                if not value(item) or len(item["defs"]) != 1 or not defs[item["defs"][0]][1]:
                    return None
                for reg in item["uses"]:
                    if reg not in defs or defs[reg][0] >= i or not defs[reg][1]:
                        return None
                    if reg not in local:
                        producer = defs[reg][0]
                        if value(items[producer]) and items[producer]["opcode"] == "G_CONSTANT":
                            constants.add(producer)
                            continue
                        ty = defs[reg][1][2]
                        if inputs.setdefault(reg, ty) != ty:
                            return None
                local.update(item["defs"])
            live = sorted(local & {reg for item in items[diff[-1]+1:] for reg in item["uses"]})
            if not live or local & inputs.keys():
                return None
            outputs.append([(reg, defs[reg][1][2]) for reg in live])
            parts.append([*(items[i]["text"] for i in [*sorted(constants), *diff]), "ret " + ", ".join(live)])
        if outputs[0] != outputs[1]:
            return None
        start = ["inputs " + ", ".join(f"{r}:_({t})" for r, t in sorted(inputs.items()))] if inputs else []
        text = "\n".join([*start, *parts[0], "=>", *parts[1], ""])
        try:
            read_rewrite(text)
        except ValueError:
            return None
        return text
