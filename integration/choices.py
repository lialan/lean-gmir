"""Check the two byte-sized ANYEXT fixtures under stable shared observations."""
import json
import subprocess

from worker import ROOT, require, unique


def check_window(row, name, uses):
    expr = row["expr"]
    src, *rest = row["inputs"]

    def args(node, op, w, count=1):
        require(node["op"] == op and node["type"] == f"s{w}" and node["w"] == w
                and node["uses"] == count and node["flags"] == [] and node["bb"] == 0,
                "wrong choice window")
        return node["args"]

    require(src["type"] == "s8" and src["w"] == 8 and src["def"] == "G_TRUNC",
            "wrong byte input")
    if name == "literal":
        ext, literal = args(expr,"G_XOR",16)
        c, = rest
        require(literal == {"in":1} and c["type"] == "s16" and c["w"] == 16
                and c["def"] == "G_CONSTANT" and int(c["const"],16) == 0x1200,
                "wrong captured literal")
    else:
        require(not rest, "unexpected BSWAP inputs")
        swap, = args(expr,"G_TRUNC",8)
        ext, = args(swap,"G_BSWAP",16)
    require(args(ext,"G_ANYEXT",16,uses) == [{"in":0}], "wrong choice operand")


def check_fills(rows):
    matches = dict(literal=0,bswap=0)
    for a, row in zip(range(256), rows, strict=True):
        require(row == dict(literal=[18],bswap=[a],broken=[]), "wrong private witnesses")
        # The target's second output observes a particular high byte. Both
        # outputs must be realizable by the same source definition.
        for kind in matches:
            matches[kind] += sum(b in row[kind] for b in range(256))
    require(matches == dict(literal=256,bswap=256), "shared observation")
    return matches


def run():
    subprocess.run(["bash","integration/extract.sh"], cwd=ROOT, check=True, timeout=90)
    for file, shared, deep in [("choices",False,False),("choices3",False,True),("shared3",True,True)]:
        rows = [json.loads(line, object_pairs_hook=unique)
                for line in (ROOT / ".build" / (file + ".jsonl")).read_bytes().splitlines()]
        for name, depth, op in [("literal",2,"G_XOR"),("bswap",3,"G_TRUNC")]:
            fn = ("shared_" if shared else "") + name
            found = [r for r in rows if r["fn"] == fn and r["interior"] == depth
                     and r["expr"]["op"] == op]
            if not deep and depth == 3:
                require(not found, "unexpected depth-three candidate")
                continue
            row, = found
            check_window(row,name,2 if shared else 1)
    raw = subprocess.check_output(["lake","env","lean","--run","integration/ChoiceProbe.lean"],
                                  cwd=ROOT, timeout=60)
    matches = check_fills(json.loads(line,object_pairs_hook=unique) for line in raw.splitlines())
    print("ANYEXT private witnesses 256/256 each, shared matches per 65536", matches)


if __name__ == "__main__":
    run()
