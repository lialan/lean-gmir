"""Check the two byte-sized ANYEXT fixtures under stable shared observations."""
import json
import subprocess

from worker import ROOT, require, unique


def check_window(row, name, uses, frozen):
    expr = row["expr"]
    src, *rest = row["inputs"]

    def args(node, op, w, count=1):
        require(node["op"] == op and node["type"] == f"s{w}" and node["w"] == w
                and node["uses"] == count and node["flags"] == [] and node["bb"] == 0,
                "wrong choice window")
        return node["args"]

    require(src["type"] == "s8" and src["w"] == 8 and src["noundef"] is frozen
            and src["def"] == ("G_FREEZE" if frozen else "G_TRUNC"),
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
    require(row["bb"] == 0 and row["root"] == expr["reg"], "wrong choice root")
    return ext["reg"]


def check_outputs(rows, name, shared, frozen):
    fn = ("shared_" if shared else "") + name
    depth, op, width = (2,"G_XOR",16) if name == "literal" else (3,"G_TRUNC",8)
    row, = [r for r in rows if r["fn"] == fn and r["interior"] == depth
            and r["expr"]["op"] == op]
    ext = check_window(row, name, 2 if shared else 1, frozen)
    expected = [(row["root"],op,width)]
    if shared:
        expected.append((ext,"G_ANYEXT",16))
    outputs = [r for r in rows if r["fn"] == fn and r["interior"] == 1
               and r["expr"]["op"] == "G_ZEXT"]
    for out, (reg, definition, bits) in zip(outputs, expected, strict=True):
        src, = out["inputs"]
        e = out["expr"]
        require(out["root"] == e["reg"] and out["bb"] == e["bb"] == 0
                and e["args"] == [{"in":0}] and e["uses"] == 1 and e["flags"] == []
                and e["w"] == 32 and e["type"] == "s32"
                and src["reg"] == reg and src["def"] == definition
                and src["type"] == f"s{bits}" and src["w"] == bits, "wrong observed value")


def records(path):
    return [json.loads(line, object_pairs_hook=unique) for line in path.read_bytes().splitlines()]


def frozen_windows():
    # Preserve the original fixtures for discovery and its depth regression.
    source = "".join((ROOT/"tests/mir"/file).read_text() for file in ("choices.mir","shared.mir"))
    trunc = "%x:_(s8) = G_TRUNC %a(s32)"
    require(source.count(trunc) == 4, "missing truncation")
    mir = ROOT/".build/defined-choices.mir"
    mir.write_text(source.replace(trunc, "%t:_(s8) = G_TRUNC %a(s32)\n    %x:_(s8) = G_FREEZE %t"))
    path = mir.with_suffix(".jsonl")
    subprocess.run([ROOT/".build/plugin/bin/llc", "-verify-machineinstrs",
                    "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1100", "-run-pass=gisel-synth-corpus",
                    "-gisel-synth-corpus-max-depth=3", "-gisel-synth-corpus-out=" + str(path),
                    mir, "-o", "/dev/null"], check=True, timeout=30)
    return records(path)


def run():
    subprocess.run(["bash","integration/extract.sh"], cwd=ROOT, check=True, timeout=90)
    shallow = records(ROOT/".build/choices.jsonl")
    check_outputs(shallow, "literal", False, False)
    require(not any(r["fn"] == "bswap" and r["interior"] == 3 and r["expr"]["op"] == "G_TRUNC"
                    for r in shallow), "unexpected depth-three candidate")
    frozen = frozen_windows()
    for file, shared in [("choices3",False),("shared3",True)]:
        original = records(ROOT/".build"/(file + ".jsonl"))
        for name in ("literal","bswap"):
            check_outputs(original, name, shared, False)
            check_outputs(frozen, name, shared, True)
    subprocess.run(["lake", "env", "lean", "integration/ChoiceProbe.lean"],
                   cwd=ROOT, check=True, timeout=60)


if __name__ == "__main__":
    run()
