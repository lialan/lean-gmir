"""Reproduce the frozen gfx1250 MIR from the repository root, without changing the ledger."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

DOCS = Path("docs/gfx1250")
PIN = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def toolchain(llc, ir_tools):
    tools = {}
    for name, binary in (("llc", Path(llc)), ("llvm-as", Path(ir_tools) / "bin/llvm-as"),
                         ("llvm-dis", Path(ir_tools) / "bin/llvm-dis")):
        header = binary.resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        if f'#define LLVM_REVISION R"({PIN})"' not in header.read_text().splitlines():
            raise ValueError(f"wrong LLVM revision in {header}")
        version = subprocess.check_output([binary, "--version"], text=True)
        tools[name] = dict(version=re.search(r"LLVM version (\S+)", version)[1],
                           sha256=sha(binary.read_bytes()), vcsHeaderSHA256=sha(header.read_bytes()))
    return tools


def verify(llc, target, data):
    subprocess.run([llc, *target, "-run-pass=none", "-verify-machineinstrs", "-x", "mir", "-", "-o", "/dev/null"],
                   input=data, check=True)


def capture(llc, recipe):
    source = Path(recipe["input"])
    if sha(source.read_bytes()) != recipe["inputSHA256"]:
        raise ValueError(f"changed source {source}")
    target = recipe["target"]
    data = subprocess.check_output([llc, *target, "-run-pass=" + recipe["runPass"],
                                    "-verify-machineinstrs", source, "-o", "-"])
    verify(llc, target, data)
    return data


def bodies(data):
    return {name: body for name, body in re.findall(
        r"^name: +(\S+)\n.*?^body: *\|\n(.*?)^\.\.\.", data.decode(), re.M | re.S)}


def representation(data):
    text = data.decode()
    fields = {}
    for key in ("isSSA", "legalized", "regBankSelected", "selected", "failedISel"):
        values = re.findall(rf"^{key}: +(true|false)$", text, re.M)
        if len(values) != len(bodies(data)) or len(set(values)) != 1:
            raise ValueError(f"missing or inconsistent {key}")
        fields[key] = values[0] == "true"
    return fields


def observed(body):
    """Follow the explicit return of a single straight-line fixture back to its target instructions."""
    registers = re.compile(r"[%$]\w+")
    types, dependencies, operations = {}, {}, []
    lines = body.strip().splitlines()
    if not lines[-1].strip().startswith("S_ENDPGM 0, implicit "):
        raise ValueError("missing output")
    outputs = registers.findall(lines[-1])
    for line in lines[:-1]:
        if " = " not in line:
            continue
        lhs, rhs = line.split(" = ")
        defs = registers.findall(lhs)
        types.update(re.findall(r"(%\w+):\w+\(([^)]+)\)", lhs))
        uses = registers.findall(rhs)
        for reg in defs:
            dependencies[reg] = uses
        if "G_AMDGPU_" in rhs:
            flags, prefix, rest = rhs.partition("G_AMDGPU_")
            operations.append(dict(opcode=prefix + rest.split()[0], defs=defs,
                                   inputs=[types[x] for x in uses if x.startswith("%")],
                                   outputs=[types[x] for x in defs], flags=flags.split(),
                                   implicit=re.findall(r"implicit (\$\w+)", rhs)))
    live = set(outputs)
    for reg, uses in reversed(dependencies.items()):
        if reg in live:
            live.update(uses)
    for op in operations:
        op["observedResults"] = [i for i, reg in enumerate(op.pop("defs")) if reg in live]
    return dict(observations=outputs, operations=operations)


def reproduce(llc, recipes, out):
    out.mkdir(parents=True)
    for name, recipe in recipes.items():
        print(name, flush=True)
        data = capture(llc, recipe)
        (out / (name + ".mir")).write_bytes(data)
        if sha(data) != recipe["sha256"]:
            raise ValueError(f"changed capture {name}")


if __name__ == "__main__":
    llc, ir_tools, directory = sys.argv[1:]
    ledger = json.loads((DOCS / "cases.json").read_bytes())
    print(toolchain(llc, ir_tools))
    reproduce(llc, ledger["snapshots"], Path(directory))
