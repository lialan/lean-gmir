"""Check the native report against every pinned GISelValueTracking MIR RUN."""
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
llvm = root / ".build/llvm"
codegen = llvm / "src/llvm/test/CodeGen"
llc = llvm / "out/bin/llc"
filecheck = llvm / "out/bin/FileCheck"
native = Path(os.environ.get("MIR_BUILD", root / ".build/mir")).resolve() / "gmir-native"


def check(source, line):
    # Accept only the pinned printer flags. Never execute a RUN line.
    tokens = shlex.split(line.split("RUN:", 1)[1])
    assert tokens.pop(0) == "llc"
    args = [native, "analyze", source, "--llc", llc]
    fields = None
    while tokens[0] != "|":
        flag = tokens.pop(0)
        if flag == "-mtriple":
            args.extend(["--mtriple", tokens.pop(0)])
        elif flag.startswith(("-mtriple=", "-mattr=")):
            args.append("-" + flag)
        elif flag == "-O0":
            args.append(flag)
        elif flag == "-passes=print<gisel-value-tracking>":
            args.append("--integer-only")
            fields = ("KnownBits", "SignBits", "IsKnownNeverZero")
        elif flag == "-passes=print<gisel-value-tracking-fpclass>":
            fields = ("FPClasses", "SignBitKnown")
        elif flag == "-o":
            assert tokens.pop(0) == "-"
        else:
            assert flag in ("%s", "-filetype=null", "2>&1"), flag
    assert fields and tokens[:3] == ["|", "FileCheck", "%s"]
    assert all(re.fullmatch("--check-prefix=CHECK-(DEFAULT|O0)", s) for s in tokens[3:])
    report = json.loads(subprocess.check_output(args, env={"PATH": "/missing"}, timeout=120))
    assert report["status"] == "ANALYZED"
    functions = report["functions"]
    # Import the actual saved output separately. Use the register spelling in
    # canonical MIR, which may differ from both the source and the next parse.
    with tempfile.TemporaryDirectory() as tmp:
        canonical = Path(tmp) / "canonical.mir"
        facts = Path(tmp) / "facts"
        target = [arg.replace("--", "-", 1) for arg in args[5:] if arg != "--integer-only"]
        printer = next(t for t in shlex.split(line) if t.startswith("-passes="))
        with facts.open("wb") as stream:
            subprocess.run([llc, source, printer, *target, "-o", canonical],
                           stderr=stream, check=True, timeout=120)
        saved = json.loads(subprocess.check_output(
            [native, "analyze", canonical, facts, *(arg for arg in args[5:]
                                                    if arg != "--integer-only")],
            env={"PATH": "/missing"}, timeout=120))["functions"]
        standalone = json.loads(subprocess.check_output(
            [native, "analyze", facts], env={"PATH": "/missing"}, timeout=120))["functions"]
        dump = Path(tmp) / "dump"
        with dump.open("wb") as stream:
            subprocess.run([llc, source, printer, *target, "-print-after-all", "-o", os.devnull],
                           stderr=stream, check=True, timeout=120)
        frames = json.loads(subprocess.check_output(
            [native, "analyze", dump, *(arg for arg in args[5:] if arg != "--integer-only")],
            env={"PATH": "/missing"}, timeout=120))["functions"]
    assert functions.keys() == saved.keys() == standalone.keys() == frames.keys()
    lines = []
    count = 0
    for function in sorted(functions.values(), key=lambda f: f["index"]):
        lines.append("name: " + function["symbol"])
        for mi in function["body"]:
            for reg in mi["defs"]:
                facts = function["registers"][reg]
                if "printedOperand" in facts:
                    imported = saved[function["name"]]["registers"][facts.get("printedRegister", reg)]
                    frame = frames[function["name"]]
                    assert frame["pass"]["position"] == "After"
                    bound = frame["registers"][facts.get("printedRegister", reg)]
                    assert len(bound["definitions"]) == 1 and bound["type"] == facts["type"]
                    unbound = standalone[function["name"]]
                    assert unbound["reportOnly"] and "body" not in unbound
                    supplied = unbound["registers"][facts.get("printedRegister", reg)]
                    assert supplied["printedOperand"] == facts["printedOperand"]
                    assert "definitions" not in supplied
                    for field in fields:
                        assert bound[field] == imported[field], (reg, field, bound, imported)
                        assert supplied[field] == imported[field], (reg, field, supplied, imported)
                        assert facts[field] == imported[field], (reg, field, facts, imported)
                    lines.append("  " + facts["printedOperand"] + "".join(
                        f" {field}:{facts[field]}" for field in fields))
                    count += 1
    subprocess.run([filecheck, source, *tokens[3:]], input="\n".join(lines) + "\n",
                   text=True, check=True, timeout=30)
    return len(functions), count


runs = functions = registers = 0
files = set()
for source in sorted(codegen.rglob("*.mir")):
    for line in source.read_text(errors="replace").splitlines():
        if "RUN:" in line and "print<gisel-value-tracking" in line:
            print(source.relative_to(codegen), line, flush=True)
            n, m = check(source, line)
            files.add(source)
            runs += 1
            functions += n
            registers += m
print(f"{len(files)} files, {runs} runs, {functions} functions, {registers} definitions")
assert (len(files), runs) == (53, 54)
