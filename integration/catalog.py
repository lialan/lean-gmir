"""Translate pinned consumer inputs independently of the worker and solver."""
from pathlib import Path
import subprocess

from worker import ROOT, digest, load, require

CONSUMER = ROOT / ".consumer"
TOOL = CONSUMER / "tools/gisel-rule-synth"
PIN = "a7472983dd51748e8c1a8669f1335991f7c5cd4b"
XOR = "synth_xor_535a60d9"
JOINT = "joint_9e28056d92"


def pinned(path):
    original = subprocess.check_output(["git", "-C", CONSUMER, "show",
                                        PIN + ":" + str(path.relative_to(CONSUMER))])
    require(path.read_bytes() == original, f"changed input {path}")
    return load(path)


def bits(w, x):
    return format(x % (1 << w), f"0{(w + 3) // 4}x")


def literal(w, n):
    return ["lit", w, bits(w, n)]


class Graph:
    def __init__(self):
        self.nodes = []

    def visit(self, tree):
        if isinstance(tree, list):
            return tree
        op, w, args = tree
        node = [op, [w], [self.visit(a) for a in args]]
        if node not in self.nodes:
            self.nodes.append(node)
        return ["n", self.nodes.index(node), 0]

    def dag(self, ws, guard, pairs):
        outputs = [[self.visit(a), self.visit(b)] for a, b in pairs]
        return dict(inputs=ws, guard=guard, nodes=self.nodes, outputs=outputs)


def predicate(atoms, ws, result_width):
    match atoms:
        case [["fitsfp",0,bool(s),32]] if ws == [32] and result_width == 32:
            return ["fits32",s]
        case [["fpclass",0,472],["fpintegral",0]] if ws == [32] and result_width == 32:
            return ["integral32"]
        case [["all",["O",1]],["ltw",1,0]]:
            return ["boundedOnes",ws[0],ws[1]]
        case [["lowones",["Z",0],"r"]]:
            return ["lowBits",ws[0],result_width,False]
        case [["lowones",["O",1],"r"]]:
            return ["lowBits",ws[1],result_width,True]
        case [["ugew",1,"r"]]:
            return ["shiftAtLeast",ws[1],result_width]
        case [["abits",i,1]]:
            return ["active",ws[i],ws[1],i]
        case [["msb",["Z",0]]]:
            return ["signZero",ws[0]]
        case [["lead",["Z",0],1]]:
            return ["leadingZeros",ws[0],ws[1]]
        case [[op,0,j]] if op in ("ult","ule") and ws[0] != ws[j]:
            return ["bound",ws[0],ws[j],j,op == "ult"]
        case [["ult",i,j]]:
            return ["ult",ws[i],i,j]
        case [["lead",["Z",2],1],["trailc",["O",2],1]]:
            return ["ashrMask",ws[0],ws[1]]
        case [["trailc",["O",1],2]]:
            return ["shlMask",ws[0]]
        case [["trail",["O",2],1],["trailc",["Z",1],2]]:
            return ["doubleShift",ws[0]]
        case [["lead",["Z",1],0],["ule",0,1]]:
            return ["absRange",ws[0]]
        case []:
            return ["true"]
        case [["all", ["O", i]]]:
            return ["ones", ws[i], i]
        case [["hiones", ["Z", 1], 0], ["lowones", ["O", 1], 0]]:
            return ["low", ws[1], ws[0]]
        case [["all2", ["O",0], ["Z",2]], ["all2", ["Z",1], ["O",2]]]:
            return ["subset", ws[0]]
        case [["all", ["Z", i]]]:
            return ["zero", ws[i], i]
        case [["all2", ["O", i], ["Z", j]]]:
            return ["masks", ws[j], j, i, True]
        case [["all2", ["Z", i], [kind, j]]] if kind in ("Z", "O"):
            return ["masks", ws[i], i, j, kind == "O"]
        case [["all2",["O",i],["O",j]]]:
            return ["cover",ws[i],i,j]
        case [["hiones",[kind,i],j]] if kind in ("O","Z"):
            return ["high",ws[i],ws[j],i,kind == "O"]
        case [["trail",[kind,i],j]] if kind in ("O","Z"):
            return ["trailing",ws[i],i,ws[j],j,kind == "O"]
        case [["trailc",["Z",i],j]]:
            return ["trailComplement",ws[i],i,j]
        case [a,b]:
            left, right = (predicate([x],ws,result_width) for x in (a,b))
            return ["and",left,right] if left and right else None
        case _:
            return None


def ordinary(r, m, commute=False, clause=None):
    ws = [m[w] for w in r["vw"]]
    if clause is None:
        clause, = r["disjuncts"]
    guard = predicate(clause["pred_json"], ws, m[r["source_json"]["w"]])
    if guard is None:
        return None

    def tree(t):
        if "var" in t:
            i = t["var"]
            return ["in", i, ws[i]]
        if "lit" in t:
            return literal(m[t["w"]], int(t["lit"]))
        return t["op"], m[t["w"]], [tree(x) for x in t["args"]]

    src = tree(r["source_json"])
    if commute:
        require(r["id"] == XOR and src[0] == "G_XOR", "commutation")
        src[2].reverse()
    dag = Graph().dag(ws, guard, [(src, tree(r["replacement_json"]))])
    if r["source_json"]["op"] == "G_UNMERGE_VALUES":
        # The ordinary replacement is for result zero only. Keep all other
        # observations on the original definition in the same tuple.
        require("res" not in r["source_json"], "unexpected result")
        index = dag["outputs"][0][0][1]
        w = src[1]
        count, remainder = divmod(m[r["source_json"]["args"][0]["w"]], w)
        require(not remainder and 2 <= count <= 8, "unmerge widths")
        dag["nodes"][index][1] = [w] * count
        dag["outputs"].extend([[["n",index,i],["n",index,i]] for i in range(1,count)])
    return dag


def joint(r, m):
    src, dst, plan = r["source"], r["candidate"], r["plan"]
    guards = dst["required_guards"]
    ws, refs, defined = [], {}, []
    for i, x in enumerate(src["inputs"]):
        w = m[x["w"]]
        if i in guards["constant"]:
            value = int(x["const"],16)
            if x["w"] > 1 and value == (1 << x["w"]) - 1:
                value = -1
            require(w == x["w"] or value in (-1, 0, 1), "nonportable constant")
            refs["in",i] = literal(w, value)
        else:
            if i in guards["defined"]:
                defined.append(len(ws))
            refs["in",i] = ["in",len(ws),w]
            ws.append(w)
    # Independent inputs universally quantify over equal values too.
    require(sorted(guards["distinct"] + guards["defined"] + guards["constant"])
            == list(range(len(src["inputs"]))), "joint guards")
    if len(defined) > 3:
        return None
    if defined == [0,1] and len(ws) == 2 and ws[0] == ws[1]:
        guard = ["both", ws[0]]
    else:
        # The worker accepts at most three right-associated guard atoms.
        guard = ["true"]
        for i in reversed(defined):
            atom = ["defined", ws[i], i]
            guard = atom if guard == ["true"] else ["and", atom, guard]

    def ref(a):
        if a[0] == "lit":
            return literal(m[a[2]], int(a[1]))
        return refs[tuple(a)]

    # GMIR.flaggedSource applies only to the source. Track dependencies
    # through unflagged users too, independently of the saved reuse list.
    affected = set()
    for kind, nodes in [("n",src["instrs"]), ("t",dst["new_instruction_dag"])]:
        for i, n in enumerate(nodes):
            if n["op"] == "G_FREEZE":
                # A stable scalar DAG has no choice-site identity.
                return None
            if n.get("flags"):
                if kind != "n" or (n["op"],n["flags"]) not in [
                        ("G_SUB",["nsw"]), ("G_SUB",["nsw","nuw"]),
                        ("G_ADD",["nsw"]), ("G_ADD",["nsw","nuw"]),
                        ("G_SHL",["nsw"]), ("G_SHL",["nuw"]), ("G_SHL",["nsw","nuw"]),
                        ("G_LSHR",["exact"]), ("G_MUL",["nsw"]), ("G_OR",["disjoint"]),
                        ("G_ZEXT",["nneg"]), ("G_TRUNC",["nuw"]), ("G_ICMP",["samesign"])]:
                    return None
                affected.add(("n",i,0))
            if any(tuple(a) in affected for a in n["args"]):
                if kind == "t":
                    return None
                affected.add(("n",i,0))
            if (kind,i,0) in affected and (
                    i in dst["reused_source_instructions"] or i in dst["relax_flags"]
                    or i not in plan["erase_candidates"]
                    or plan["matched_instructions"][i] not in
                       (dict(node=i,action="erase"), dict(node=i,action="replace"))):
                return None
            w, = n["ws"]
            op = n["op"] + (":" + str(n["attr"]) if n.get("attr") else "")
            refs[kind,i,0] = op, m[w], [ref(a) for a in n["args"]]
    if any(tuple(p["value"]) in affected for p in dst["output_mapping"]):
        return None
    require([p["output"] for p in dst["output_mapping"]] == src["outputs"], "order")
    if r["id"] == JOINT:
        require(plan["original_only"] and plan["guards"]["same_block"]
                and plan["preserved_bindings"] == [{"action":"relax","node":0}]
                and dst["relax_flags"] == dst["reused_source_instructions"] == [0]
                and plan["output_replacements"] == dst["output_mapping"][1:], "joint actions")
    pairs = [(refs[("n",*p["output"])],ref(p["value"])) for p in dst["output_mapping"]]
    return Graph().dag(ws, guard, pairs)


def obligations():
    profiles = [pinned(TOOL / "targets" / (name + ".json")) for name in ("AMDGPU","AArch64")]
    selected = {x.removesuffix("_1u") for p in profiles for x in p["baseline"]["order"]}
    require(len(selected) == 31, "target selection")
    for r in pinned(TOOL / "rules.json")["rules"]:
        if r["id"] not in selected:
            continue
        clause, = r["disjuncts"]
        domain = clause["width_maps"]
        require(domain and len(set(map(digest, domain))) == len(domain)
                and sorted(domain) == sorted(p["width_map"] for p in r["semantic_status"]["dnf_proofs"]),
                "ordinary domain")
        for m in domain:
            for rev in ([False,True] if r["id"] == XOR else [False]):
                yield r["id"], m, "commuted" if rev else "dnf", ordinary(r, dict(m), rev)
    for r in pinned(TOOL / "joint/rules.json")["rules"]:
        domain = r["plan"]["guards"]["width_maps"]
        require(domain and sorted(domain) == sorted(p["width_map"] for p in r["proofs"]),
                "joint domain")
        for m in domain:
            yield r["id"], m, "joint", joint(r, dict(m))


def carry():
    a, b, s, u, c = ["in",0,32], ["in",1,32], ["n",0,0], ["n",1,0], ["n",1,1]
    return dict(inputs=[32,32], guard=["true"],
                nodes=[["G_ADD",[32],[a,b]], ["G_UADDO",[32,1],[a,b]],
                       ["G_ICMP:ult",[1],[s,a]]], outputs=[[s,u],[["n",2,0],c]])
