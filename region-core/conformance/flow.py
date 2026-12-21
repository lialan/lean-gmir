"""A short text form for abstract flow graphs, and a table of u32 operations.

    P:
      $B := 0
      -> H
    H:
      k = phi P:n T:k1
      c:i1 = eq k, 0
      ? c X T
    X:
      ret $B, k

`$B` is a mutable location. `$B[0:16] := v if g lanes 3 else zero` is a
partial write. `? c X T` goes to X when c is 1. `-> ?` is an unknown target.
`%io` and `%unknown-effect` are events without values.
"""
import re

from region_core import schema
from region_core.exec import POISON, run  # noqa: F401
from region_core.graph.model import load

WIDTH = re.compile(r"i(\d+)")
KNOWN = dict(br=(), brcond=(), ret=())


def parse(text, side):
    names, types = {}, {}
    blocks, order = {}, []
    for line in text.splitlines():
        line = line.split(" #")[0].strip()
        if not line:
            continue
        if re.fullmatch(r"\w+:", line):
            here = line[:-1]
            order.append(here)
            blocks[here] = []
        else:
            blocks[here].append(line)
    for b in order:
        k = 0
        for line in blocks[b]:
            if m := re.match(r"(\w+)(?::(i\d+))? = ", line):
                names[m[1]], types[m[1]] = f"{b}/{k}#0", m[2] or "i32"
            k += 1
    places = {}

    def read(x, ty="i32"):
        if x.startswith("$"):
            return dict(loc=x, type=places.setdefault(x, ty))
        if x in names:
            return {"def": names[x], "type": types[x]}
        bits = int(WIDTH.fullmatch(ty)[1])
        return dict(imm=f"{int(x, 0) % (1 << bits):0{max(1, (bits + 3) // 4)}x}", type=ty)
    instrs, edges, exits, unknowns = [], [], [], []
    transfers, rows = {}, []
    for b in order:
        ids = []
        for k, line in enumerate(blocks[b]):
            ins = dict(id=f"{b}/{k}", origin=None, opKey="", flags=[], valueIdentity="structural", defs=[], reads=[],
                       writes=[], effects=None)
            ids.append(ins["id"])
            if line.startswith("->") or line.startswith("?"):
                if line.startswith("?"):
                    c, *targets = line[1:].split()
                    ins.update(opKey="brcond", reads=[read(c, "i1")])
                    conditions = [dict(read=read(c, "i1"), when=w) for w in (True, False)]
                else:
                    ins["opKey"], targets, conditions = "br", line[2:].split(), [None]
                    conditions *= len(targets)
                for slot, (to, cond) in enumerate(zip(targets, conditions, strict=True)):
                    edge = {"from": b, "id": f"{b}@{slot}", "slot": slot, "to": None if to == "?" else to,
                            "condition": cond, "transfer": []}
                    edges.append(edge)
                    if to == "?":
                        unknowns.append(dict(at=edge["id"], kind="unknown-target", detail="no static target"))
            elif line.startswith("ret"):
                ins["opKey"] = "ret"
                seen = [read(x.strip()) for x in line[3:].split(",") if x.strip()]
                exits.append(dict(id=f"exit{len(exits)}", block=b, instr=ins["id"], kind="ret", observes=[
                    dict(slot=s, type=r["type"], read=r) for s, r in enumerate(seen)]))
            elif line.startswith("%"):
                kind, *names_ = line[1:].split()
                ins["opKey"] = kind
                unknown = kind.startswith("unknown")
                ins["effects"] = dict(mayRead=[], mustWrite=[], mayWrite=names_, guardedWrites=[],
                                      unknowns=[kind] if unknown else [], events=[] if unknown else [dict(kind=kind)])
            elif m := re.fullmatch(r"(\$\w+)(?:\[(\d+):(\d+)\])? := (\S+)(?: if (\S+))?(?: lanes (\d+))?(?: else (\w+))?", line):
                ins["opKey"] = "write"
                ty = f"i{m[3]}" if m[3] else places.get(m[1], "i32")
                ins["writes"] = [dict(location=m[1], bitRange=[int(m[2]), int(m[3])] if m[2] else None,
                                      laneSet=int(m[6]) if m[6] else None, guard=read(m[5]) if m[5] else None,
                                      value=read(m[4], ty), otherwise=m[7] or "preserve")]
                places.setdefault(m[1], "i32")
            else:
                m = re.fullmatch(r"(\w+)(?::(i\d+))? = (\w+)(?:\.(\w+))?(?: (.*))?", line)
                ty = m[2] or "i32"
                ins["defs"] = [ty]
                args = [x.strip() for x in (m[5] or "").split(" " if m[3] == "phi" else ",") if x.strip()]
                ins["opKey"] = m[3]
                if m[3] == "phi":
                    ins["valueIdentity"] = "unique"
                    for x in args:
                        source, value = x.split(":")
                        transfers.setdefault((source, b), []).append({"def": ins["id"] + "#0", "value": read(value, ty)})
                else:
                    ins["reads"] = [read(x, ty if m[3] != "eq" else m[4] or "i32") for x in args]
            instrs.append(ins)
        rows.append(dict(id=b, ordinal=len(rows), instrs=ids))
    for edge in edges:
        edge["transfer"] = transfers.get((edge["from"], edge["to"]), [])
    return schema.stamp("FlowGraph/v1", side=side, rawDigest=None, profileRef=None, entry=order[0], blocks=rows,
                        instrs=instrs, edges=edges, exits=exits, unknowns=unknowns)


def graph(text, side="old"):
    return load(parse(text, side))


class Semantics:
    """Wrapping unsigned operations for the abstract graphs. Poison spreads."""
    TABLE = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "and": lambda a, b: a & b, "or": lambda a, b: a | b,
             "xor": lambda a, b: a ^ b, "mul": lambda a, b: a * b, "eq": lambda a, b: int(a == b),
             "not": lambda a: ~a, "copy": lambda a: a, "const": lambda a: a, "shr": lambda a, b: a >> b if b < 32 else 0}

    @classmethod
    def function(cls, op, flags, reads, defs):
        f, size = cls.TABLE[op], 1 << int(defs[0][1:])
        return lambda *xs: (POISON if POISON in xs else f(*xs) % size,)


def rename(doc, seed):
    """Reorder independent operations and give every instruction a new id."""
    import copy
    import random
    rng, doc = random.Random(seed), copy.deepcopy(doc)
    table = {i["id"]: i for i in doc["instrs"]}
    names, instrs = {}, []
    for block in doc["blocks"]:
        left, done, fresh = list(block["instrs"]), set(), []
        while left:
            def ready(k):
                x = table[left[k]]
                if k == 0:
                    return True
                if x["opKey"] == "phi" or x["writes"] or x["effects"] or not x["defs"] or any("loc" in r for r in x["reads"]):
                    return False
                if any(table[y]["opKey"] == "phi" for y in left[:k]):
                    return False
                return not {r["def"].partition("#")[0] for r in x["reads"] if "def" in r} & set(left[:k])
            pick = rng.choice([k for k in range(len(left)) if ready(k)])
            fresh.append(left.pop(pick))
        for k, x in enumerate(fresh):
            names[x] = f"{block['id']}/{k}"
            instrs.append(table[x])
        block["instrs"] = [names[x] for x in fresh]

    def walk(x):
        for k, v in (x.items() if isinstance(x, dict) else enumerate(x)):
            if isinstance(v, (dict, list)):
                walk(v)
            elif k == "def":
                a, _, b = v.partition("#")
                x[k] = names[a] + "#" + b
    for ins in instrs:
        ins["id"] = names[ins["id"]]
    doc["instrs"] = instrs
    walk(doc)
    for x in doc["exits"]:
        x["instr"] = names.get(x["instr"], x["instr"])
    return doc, names
