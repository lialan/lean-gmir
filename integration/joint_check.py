"""Rebuild the pinned joint descriptors from replayed statements, without Z3."""
from collections import Counter
from pathlib import Path
import subprocess
import sys

from catalog import CONSUMER, PIN, TOOL, joint, obligations, pinned
from replay import OUT, run
from worker import canonical, require

sys.path.insert(0, str(TOOL))


def match_order(nodes, anchor, constants):
    order = [dict(node=anchor, how="anchor", via=None)]
    done = {anchor}
    while len(done) < len(nodes):
        bindings = [(i,j,a) for i in sorted(done) for j,a in enumerate(nodes[i]["args"])]
        source = next(((a[1],[i,j]) for i,j,a in bindings
                       if a[0] == "n" and a[1] not in done), None)
        if source:
            node, via = source
            how = "def"
        else:
            bound = {a[1] for _,_,a in bindings if a[0] == "in"} - constants
            user = next(((i,a) for i,n in enumerate(nodes) if i not in done
                         for a in n["args"] if (a[0] == "n" and a[1] in done)
                         or (a[0] == "in" and a[1] in bound)), None)
            require(user, "disconnected joint source")
            node, via = user
            how = "user"
        done.add(node)
        order.append(dict(node=node, how=how, via=via))
    return order


def width_maps(inputs, nodes):
    # The pinned search tries the original types first. Only a single wide
    # class with portable literals can be specialized to other widths.
    widths = sorted({x["w"] for x in inputs} | {w for n in nodes for w in n["ws"]})
    wide = [w for w in widths if w > 1]
    # The in-register immediate stays fixed when its operand is resized.
    immediates = [n for n in nodes if n["op"] == "G_SEXT_INREG"]
    for n in immediates:
        require(type(n["attr"]) is int and 0 < n["attr"] < n["ws"][0],
                "invalid in-register width")
    maps = [[[w, w] for w in widths]]
    if len(wide) == 1 and all("const" not in x or
            int(x["const"], 16) in (0, 1, (1 << x["w"]) - 1) for x in inputs):
        for new in (8, 16, 32, 64):
            if new != wide[0] and all(n["attr"] < new for n in immediates):
                maps.append([[w, new if w == wide[0] else w] for w in widths])
    return maps


def reconstruct(rule):
    from girs import ops

    src, dst = rule["source"], rule["candidate"]
    nodes, inputs = src["instrs"], src["inputs"]
    target, outputs = dst["new_instruction_dag"], dst["output_mapping"]
    maps = width_maps(inputs, nodes + target)
    require(canonical(maps) == canonical([p["width_map"] for p in rule["proofs"]]),
            "joint domain")
    require([p["output"] for p in outputs] == src["outputs"] and
            len(set(map(tuple, src["outputs"]))) == len(outputs), "joint output order")
    changed = [p for p in outputs if p["value"] != ["n",*p["output"]]]
    replaced = {p["output"][0] for p in changed}

    def closure(refs, *, support=False):
        seen = set()
        pending = list(map(tuple, refs))
        while pending:
            ref = pending.pop()
            if ref in seen:
                continue
            seen.add(ref)
            kind, index, *_ = ref
            if kind in ("n","t"):
                node = (nodes if kind == "n" else target)[index]
                # A freeze reads its input once even when its result is
                # shared. Retention and flag actions still follow the edge.
                if support and node["op"] == "G_FREEZE":
                    continue
                pending.extend(map(tuple, node["args"]))
        return seen

    values = [p["value"] for p in outputs]
    live = closure(values)
    kept = {r[1] for r in live if r[0] == "n"}
    relaxed = {r[1] for r in closure(p["value"] for p in changed) if r[0] == "n"}
    require(replaced and not kept & replaced and sorted(kept) == dst["reused_source_instructions"]
            and sorted(relaxed) == dst["relax_flags"], "joint retention")
    require({r[1] for r in live if r[0] == "t"} == set(range(len(target))), "dead joint target")
    reads = Counter(map(tuple, values))
    for n in [nodes[i] for i in kept] + target:
        reads.update(map(tuple,n["args"]))
    shared = closure((r for r,count in reads.items() if count > 1), support=True)
    constants = {i for i,x in enumerate(inputs) if "const" in x}
    defined = {r[1] for r in shared if r[0] == "in"} - constants
    guards = dict(defined=sorted(defined), constant=sorted(constants),
                  distinct=sorted(set(range(len(inputs))) - defined - constants))
    require(canonical(guards) == canonical(dst["required_guards"]), "joint guard")
    guards.update(constant=[[i,inputs[i]["const"]] for i in sorted(constants)],
                  same_block=True, width_maps=maps)
    actions = [dict(node=i, action="relax" if i in relaxed else "keep" if i in kept
                    else "replace" if i in replaced else "erase") for i in range(len(nodes))]
    anchor = max(replaced)
    cost = dst["estimated_cost"]
    before = sum(ops.REGISTRY[n["op"]].cost for n in nodes)
    after = sum(ops.REGISTRY[n["op"]].cost for n in [nodes[i] for i in kept] + target)
    slack = rule.get("cost_policy", {}).get("cost_slack")
    require(canonical([before, after, before - after]) ==
            canonical([cost["before"], cost["after"], cost["gain"]]) and
            after <= before + (-1 if slack is None else slack), "joint cost")
    plan = dict(anchor=anchor, matched_instructions=actions,
                match_order=match_order(nodes, anchor, constants),
                preserved_bindings=[actions[i] for i in sorted(kept)],
                insertion_point="before the first replaced output, after every value that "
                                "the new instructions read; checked by the matcher in the block",
                new_instruction_dag=[dict(n,id=i) for i,n in enumerate(target)],
                output_replacements=changed, erase_candidates=[i for i in range(len(nodes)) if i not in kept],
                guards=guards, original_only=after >= before)
    require(canonical(plan) == canonical({"original_only":False, **rule["plan"]}), "joint plan")
    return dict(rule,plan=plan)


def checked_rules(rules, certs):
    proofs = iter(certs)
    checked = []
    for r in rules:
        rule = reconstruct(r)
        for m in rule["plan"]["guards"]["width_maps"]:
            cert = next(proofs, None)
            dag = joint(rule, dict(m))
            require(dag and cert and cert["status"] == "proved" and
                    canonical(cert["dag"]) == canonical(dag), "joint proof binding")
        checked.append(rule)
    require(checked and next(proofs, None) is None, "joint coverage")
    return checked


def check(path):
    require(path.resolve() == TOOL/"joint/rules.json", "expected pinned joint catalog")
    rules = pinned(path.resolve())["rules"]
    certs = run(OUT/"certificates.json", False)
    selected = [c for (_,_,role,_),c in zip(obligations(),certs[:-4],strict=True)
                if role == "joint"]
    checked = checked_rules(rules, selected)
    ops = pinned(TOOL/"girs/gmir_ops.json")["operators"]
    commutative = {o["name"] for o in ops if o.get("commutative")}
    from girs import joint_emit
    td, inc, info = joint_emit._render(checked, None, "eq ne ugt uge ult ule sgt sge slt sle".split(),
                                      commutative)
    require(info == dict(rules=21, skipped={}), "joint count")
    for name, data in [("td/GISynthJointCombines.td",td),
                       ("include/GISelEGraphSynth/GISynthJointRules.inc",inc)]:
        expected = subprocess.check_output(["git","-C",CONSUMER,"show",PIN+":"+name])
        require(expected == data.encode() == (CONSUMER/name).read_bytes(), "joint emission " + name)
    print("21 joint descriptors match the pinned compiler after Lean replay")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
