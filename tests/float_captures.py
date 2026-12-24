#!/usr/bin/env python3
"""Run each floating-point form of docs/phase29/forms.json through the real AMDGPU legalizer (29G02, 29G03).

    python3 -B tests/float_captures.py LLC [--output OBSERVED.json]     compare the forms with this compiler
    python3 -B tests/float_captures.py LLC --mir CPU                    print the input of one subtarget

The expected end of each form comes from the rules of the pinned source (`actions` in forms.json) and the features of the
subtarget (`CPUS`). It was written before the first capture. The end `fails` is the exception: the source gave no certain
answer, and the captures decided it. This program does not read an expectation from the compiler.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from slots import each

FORMS = Path(__file__).resolve().parents[1] / "docs/phase29/forms.json"
# One subtarget for each set of features that the rules read. GCNFeatures.td gives the features.
VI = {"has16BitInsts", "hasMadMacF32Insts", "hasMadF16"}
GFX9 = VI | {"hasVOP3PInsts"}
GFX11 = {"has16BitInsts", "hasVOP3PInsts", "hasVCvtPkIU16F32"}
GFX12 = GFX11 | {"hasSALUFloatInsts", "hasIEEEMinimumMaximumInsts"}
CPUS = {
    "gfx600": {"hasMadMacF32Insts"},
    "gfx803": VI,
    "gfx900": GFX9,
    "gfx90a": GFX9 - {"hasMadMacF32Insts"} | {"hasAnyPackedFP32Ops"},
    "gfx1030": {"has16BitInsts", "hasVOP3PInsts"},
    "gfx1100": GFX11,
    "gfx1150": GFX11 | {"hasSALUFloatInsts"},
    "gfx1200": GFX12,
    "gfx1250": GFX12 | {"hasBF16PackedInsts", "hasBF16TransInsts", "hasAnyPackedFP32Ops", "hasCvtPkF16F32Inst"},
}
CONCRETE = {"f16", "bf16", "f32", "f64", "i1", "i8", "i16", "i32", "i64", None}
KEYWORD = {"f16": "half", "bf16": "bfloat", "f32": "float", "f64": "double"}
TERNARY, UNARY = {"G_FMA", "G_FMAD"}, {"G_FNEG", "G_FABS", "G_FCANONICALIZE", "G_FSQRT", "G_FPEXT", "G_FPTRUNC"}


def forms(doc):
    """(name, opcode, form) for each form with a concrete type. An s16 row has no format, so it has no expected end."""
    for op, entry in doc["opcodes"].items():
        for f in entry["forms"]:
            if type(f["lanes"]) is int and {f["dst"], f.get("src")} <= CONCRETE:
                yield "_".join([op, f["dst"], *([f["src"]] if f.get("src") else []), f"x{f['lanes']}"]), op, f


def body(op, form):
    """The instructions of one function. The inputs are undefined values, so only the form itself needs a rule."""
    def typed(t):
        return t if form["lanes"] == 1 else f"<{form['lanes']} x {t}>"
    dst, src = typed(form["dst"]), typed(form.get("src") or form["dst"])
    # A vector result goes to scalars, because no rule accepts each vector type as an operand of S_ENDPGM.
    end = ["S_ENDPGM 0, implicit %r"] if form["lanes"] == 1 else [
        ", ".join(f"%e{k}:_({form['dst']})" for k in range(form["lanes"])) + f" = G_UNMERGE_VALUES %r({dst})",
        "S_ENDPGM 0" + "".join(f", implicit %e{k}" for k in range(form["lanes"]))]
    if op == "G_FCONSTANT":
        return [f"%r:_({dst}) = G_FCONSTANT {KEYWORD[form['dst']]} 1.0", *end]
    if op == "G_FPEXTLOAD":
        return ["%p:_(p1) = G_IMPLICIT_DEF", f"%r:_({dst}) = G_FPEXTLOAD %p(p1) :: (load ({src}), addrspace 1)", *end]
    if op == "G_FPTRUNCSTORE":
        return ["%p:_(p1) = G_IMPLICIT_DEF", f"%a:_({src}) = G_IMPLICIT_DEF",
                f"G_FPTRUNCSTORE %a({src}), %p(p1) :: (store ({dst}), addrspace 1)", "S_ENDPGM 0"]
    count = 3 if op in TERNARY else 1 if op in UNARY or op.startswith(("G_FPTO", "G_SITOFP", "G_UITOFP", "G_IS_")) else 2
    names = ["%a", "%b", "%c"][:count]
    types = [src] * count
    args = f"%a({src})" if count == 1 else ", ".join(names)
    if op == "G_FCMP":
        args = f"floatpred(oeq), %a({src}), %b"
    elif op == "G_IS_FPCLASS":
        args = f"%a({src}), 3"
    elif op == "G_FCOPYSIGN":
        args, types = f"%a, %b({src})", [dst, src]
    return [*(f"{n}:_({t}) = G_IMPLICIT_DEF" for n, t in zip(names, types)), f"%r:_({dst}) = {op} {args}", *end]


def with_registers(op, form):
    """Use independent incoming bits for each lane of a legal pre-legalizer instruction."""
    lines = []
    for i, line in enumerate(body(op, form)):
        m = re.fullmatch(r"(%\w+):_\((.+)\) = G_IMPLICIT_DEF", line)
        if not m:
            lines.append(line)
            continue
        name, ty = m.groups()
        t = ty.split()[-1].rstrip(">")
        w = 64 if t == "p1" else int(re.search(r"\d+", t)[0])
        count = form["lanes"]
        for k in range(count):
            loc = 8 * i + 2 * k
            value = name if count == 1 else name + str(k)
            if w < 32:
                lines.append(f"{value}raw:_(i32) = COPY $vgpr{loc}")
                truncated = value + "int" if "f" in t else value
                lines.append(f"{truncated}:_(i{w}) = G_TRUNC {value}raw")
                if truncated != value:
                    lines.append(f"{value}:_({t}) = G_BITCAST {truncated}(i{w})")
            else:
                lines.append(f"{value}:_({t}) = COPY $vgpr{loc}" + (f"_vgpr{loc+1}" if w == 64 else ""))
        if count > 1:
            lines.append(f"{name}:_({ty}) = G_BUILD_VECTOR " + ", ".join(f"{name}{k}({t})" for k in range(count)))
    count, t = form["lanes"], form["dst"]
    if count == 1:
        return lines
    # Observe the complete vector in one physical register. The verifier form
    # uses G_UNMERGE_VALUES, which is a different operation under test.
    lines = lines[:-2]
    w = int(re.search(r"\d+", t)[0])
    value = "%r"
    if w < 32:
        if "f" in t:
            lines.append(f"%res:_(<{count} x i{w}>) = G_BITCAST %r(<{count} x {t}>)")
            value = "%res"
        lines.append(f"%wide:_(<{count} x i32>) = G_ZEXT {value}(<{count} x i{w}>)")
        value, t, w = "%wide", "i32", 32
    reg = "$" + "_".join("vgpr" + str(24 + k) for k in range(count * w // 32))
    return [*lines, f"{reg} = COPY {value}(<{count} x {t}>)", f"S_ENDPGM 0, implicit {reg}"]


def source(rows):
    return "".join(f"---\nname: {name}\nbody: |\n  bb.0:\n" + "".join(f"    {x}\n" for x in body(op, f)) + "...\n"
                   for name, op, f in rows)


def action(form, features):
    """The first rule that matches the subtarget. `test_float_inventory` tests that exactly one action matches."""
    for a in form["actions"]:
        if a["when"] == "always" or all((t.lstrip("!") in features) != t.startswith("!") for t in a["when"].split(" && ")):
            return a
    return {"action": "unsupported", "end": "unsupported"}


def legalize(llc, cpu, text):
    argv = [str(llc), "-mtriple=amdgcn-amd-amdhsa", f"-mcpu={cpu}", "-run-pass=legalizer", "-global-isel-abort=0",
            "-pass-remarks-missed=gisel.*", "-x", "mir", "-o", "-", "-"]
    return subprocess.run(argv, input=text, capture_output=True, text=True)


def answers(llc, cpu, rows):
    """What the legalizer does with each form: (`stays`, `changes` or `fails`, the instruction that fails).

    An assertion or a parser error stops the compiler, so then the halves run alone.
    """
    if not rows:
        return {}
    run = legalize(llc, cpu, source(rows))
    if run.returncode:
        if len(rows) == 1:
            if rows[0][1] == "G_FCOPYSIGN" and not rows[0][2]["legalizes"]:
                if "MachineIRBuilder::validateTruncExt" not in run.stderr or "invalid widening trunc" not in run.stderr:
                    raise AssertionError((rows[0][0], cpu, run.returncode, run.stderr[:500]))
            lines = [x for x in run.stderr.splitlines() if re.search(r"Assertion|UNREACHABLE|LLVM ERROR|error:", x)]
            return {rows[0][0]: ("stops", re.sub(r"^.*?(\w+\.(?:cpp|h):\d+|error: )", r"\1", lines[0])[:200] if lines else "no message")}
        half = len(rows) // 2
        return {**answers(llc, cpu, rows[:half]), **answers(llc, cpu, rows[half:])}
    failed = {m[2]: m[1].strip() for m in re.finditer(r"unable to legalize instruction: (.*?) \(in function: (\w+)\)", run.stderr)}
    found = {}
    for part in run.stdout.split("\n---\n"):
        if m := re.search(r"^name:\s+(\w+)$", part, re.M):
            found[m[1]] = part
    out = {}
    for name, op, form in rows:
        part = found[name]
        if name in failed or re.search(r"^failedISel:\s+true", part, re.M):
            m = re.search(r"\b(G_\w+)", failed.get(name, ""))
            out[name] = "fails", m[1] if m else "no remark"
        else:
            want = next(x for x in body(op, form) if re.search(op + r"\b", x))
            kind = re.escape(want.split(" = ")[0].split(":_")[1]) + r" = " + op if " = " in want else op
            out[name] = ("stays" if re.search(kind + r"\b", part) else "changes"), ""
    return out


def verified(llc, rows):
    """The forms that MachineVerifier accepts before the legalizer, with the first message for each other form."""
    argv = [str(llc), "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-run-pass=none", "-verify-machineinstrs", "-x", "mir",
            "-o", os.devnull, "-"]
    run = subprocess.run(argv, input=source(rows), capture_output=True, text=True)
    if run.returncode == 0:
        return {name: None for name, _, _ in rows}
    if len(rows) == 1:
        said = re.search(r"Bad machine code: (.*?) \*\*\*|error: (.*)", run.stderr)
        return {rows[0][0]: (said[1] or said[2]) if said else run.stderr[-200:]}
    half = len(rows) // 2
    return {**verified(llc, rows[:half]), **verified(llc, rows[half:])}


# The mode of the function selects the action of these forms: (opcode, format, subtarget, mode fields that are false, answer).
IEEE_OFF, FLUSH32 = "ieee", "fp32-input-denormals fp32-output-denormals"
FLUSH16 = "fp64-fp16-input-denormals fp64-fp16-output-denormals"
MODES = [
    ("G_FMAD", "f32", "gfx900", "", "changes"), ("G_FMAD", "f32", "gfx900", FLUSH32, "stays"),
    ("G_FMAD", "f32", "gfx900", FLUSH16, "changes"), ("G_FMAD", "f32", "gfx900", "fp32-input-denormals", "changes"),
    ("G_FMAD", "f32", "gfx1100", FLUSH32, "changes"),
    ("G_FMAD", "f16", "gfx900", "", "changes"), ("G_FMAD", "f16", "gfx900", FLUSH16, "stays"),
    ("G_FMAD", "f16", "gfx900", FLUSH32, "changes"),
    *((op, t, "gfx900", mode, answer) for op in ("G_FMINNUM", "G_FMAXNUM", "G_FMINIMUMNUM", "G_FMAXIMUMNUM")
      for t in ("f16", "f32", "f64") for mode, answer in (("", "changes"), (IEEE_OFF, "stays"))),
]


def moded(llc):
    """The answers of the legalizer for `MODES`."""
    out = []
    for op, t, cpu, off, _ in MODES:
        form = {"dst": t, "lanes": 1}
        mode = "".join(f"    {x}: false\n" for x in off.split())
        text = source([("f", op, form)]).replace("name: f\n", "name: f\nmachineFunctionInfo:\n  mode:\n" + mode if mode else "name: f\n")
        run = legalize(llc, cpu, text)
        want = re.escape(f"({t}) = {op}") + r"\b"
        out.append("fails" if run.returncode or "unable to legalize" in run.stderr else "stays" if re.search(want, run.stdout) else "changes")
    return out


# The mode fields that a function with this attribute prints as false. LLVM prints no field that is true. So the text of the
# mode shows preservesign only: positivezero and dynamic look the same as ieee.
INPUT32, OUTPUT32, INPUT, OUTPUT = (*FLUSH32.split(), *FLUSH16.split())
ATTRIBUTES = [
    ("", ()), ("denormal_fpenv(ieee)", ()), ("denormal_fpenv(preservesign)", (INPUT32, OUTPUT32, INPUT, OUTPUT)),
    ("denormal_fpenv(preservesign|ieee)", (OUTPUT32, OUTPUT)), ("denormal_fpenv(ieee|preservesign)", (INPUT32, INPUT)),
    ("denormal_fpenv(float: preservesign)", (INPUT32, OUTPUT32)),
    ("denormal_fpenv(preservesign, float: ieee)", (INPUT, OUTPUT)),
    ("denormal_fpenv(ieee|preservesign, float: preservesign|ieee)", (OUTPUT32, INPUT)),
    ("denormal_fpenv(positivezero)", ()), ("denormal_fpenv(dynamic)", ()), ('"amdgpu-ieee"="false"', (IEEE_OFF,)),
]


def printed_modes(llc):
    """The mode fields that are false in the output of the compiler, for each function of `ATTRIBUTES`."""
    text = "".join(f"define float @f{k}(float %x) {attribute} {{\n  ret float %x\n}}\n" for k, (attribute, _) in enumerate(ATTRIBUTES))
    argv = [str(llc), "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx900", "-global-isel", "-stop-after=ir-translator", "-o", "-", "-"]
    run = subprocess.run(argv, input=text, capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(run.stderr[-2000:])
    out = {}
    for part in run.stdout.split("\n---\n"):
        if m := re.search(r"^name:\s+f(\d+)$", part, re.M):
            out[int(m[1])] = set(re.findall(r"^    ([\w-]+):\s+false$", part.partition("\n  mode:\n")[2].partition("\nbody:")[0], re.M))
    return [out[k] for k in range(len(ATTRIBUTES))]


def pass_log(llc, text, name):
    """(before, after, log): the MIR before and after a pass, and the machine code that the pass printed."""
    argv = [str(llc), "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-x", "mir", "-o", "-", "-"]
    out = []
    for own in ("-run-pass=none", f"-run-pass={name}"):
        run = subprocess.run([*argv, own, f"-print-before={name}", f"-print-after={name}"], input=text, capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(run.stderr[:4000])
        out.append(run)
    return out[0].stdout, out[1].stdout, out[1].stderr


# LLVM IR for each opcode that the IR translator makes. The MIR of the pass shows which type token identifies the format.
CALLS = {"G_FCANONICALIZE": "canonicalize", "G_FSQRT": "sqrt", "G_FABS": "fabs", "G_FCOPYSIGN": "copysign", "G_FMA": "fma",
         "G_FMINNUM": "minnum", "G_FMAXNUM": "maxnum", "G_FMINIMUM": "minimum", "G_FMAXIMUM": "maximum",
         "G_FMINIMUMNUM": "minimumnum", "G_FMAXIMUMNUM": "maximumnum"}
PLAIN = {"G_FADD": "fadd", "G_FSUB": "fsub", "G_FMUL": "fmul", "G_FDIV": "fdiv"}
CASTS = {"G_FPEXT": "fpext", "G_FPTRUNC": "fptrunc", "G_FPTOSI": "fptosi", "G_FPTOUI": "fptoui", "G_SITOFP": "sitofp",
         "G_UITOFP": "uitofp"}
# No IR operation becomes one of these opcodes in the translator.
NO_IR = {"G_FMAD", "G_FMINNUM_IEEE", "G_FMAXNUM_IEEE", "G_FPEXTLOAD", "G_FPTRUNCSTORE"}


def ir_function(name, op, form, flags=""):
    """A function that loads its operands, does one operation and stores the result, or None."""
    n = form["lanes"]

    def ir(t):
        t = KEYWORD.get(t, t)
        return t if n == 1 else f"<{n} x {t}>"
    dst, src = ir(form["dst"]), ir(form.get("src") or form["dst"])
    count = 3 if op == "G_FMA" else 2 if op in PLAIN or op == "G_FCOPYSIGN" or op.startswith(("G_FMIN", "G_FMAX")) or op == "G_FCMP" else 1
    loads = [f"  %{x} = load {src}, ptr addrspace(1) %p{x}, align 64" for x in "abc"[:count]]
    both = ", ".join(f"{src} %{x}" for x in "abc"[:count])
    suffix = ("" if n == 1 else f"v{n}") + (form.get("src") or form["dst"])
    flags = flags and flags + " "
    declare = ""
    if op in NO_IR or op == "G_FCMP" and form["dst"] != "i1" or op == "G_FCOPYSIGN" and form["src"] != form["dst"]:
        return None
    if op == "G_FCONSTANT":
        loads, line = [], None
    elif op in PLAIN:
        line = f"{PLAIN[op]} {flags}{src} %a, %b"
    elif op == "G_FNEG":
        line = f"fneg {flags}{src} %a"
    elif op == "G_FCMP":
        line = f"fcmp {flags}oeq {src} %a, %b"
    elif op in CASTS:
        line = f"{CASTS[op]} {flags}{src} %a to {dst}"
    else:
        call = {"G_IS_FPCLASS": "is.fpclass", "G_FPTOSI_SAT": "fptosi.sat", "G_FPTOUI_SAT": "fptoui.sat"}.get(op) or CALLS[op]
        if op.endswith("_SAT"):
            suffix = ("" if n == 1 else f"v{n}") + form["dst"] + "." + suffix
        mask = ", i32 3" if op == "G_IS_FPCLASS" else ""
        line = f"call {flags}{dst} @llvm.{call}.{suffix}({both}{mask})"
        declare = f"declare {dst} @llvm.{call}.{suffix}({', '.join([src] * count)}{', i32' if mask else ''})\n"
    value = "%r" if line else "1.0"
    return declare, "\n".join([f"define void @{name}(ptr addrspace(1) %pa, ptr addrspace(1) %pb, ptr addrspace(1) %pc, "
                               "ptr addrspace(1) %out) {", *loads, *([f"  %r = {line}"] if line else []),
                               f"  store {dst} {value}, ptr addrspace(1) %out, align 64", "  ret void", "}"])


def translated(llc, rows):
    """{form: the lines with its opcode in the output of the real IR translator}."""
    made = {name: ir_function(name, op, f) for name, op, f in rows}
    text = "".join(sorted({x[0] for x in made.values() if x})) + "\n".join(x[1] for x in made.values() if x)
    argv = [str(llc), "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-global-isel", "-stop-after=ir-translator", "-o", "-", "-"]
    run = subprocess.run(argv, input=text, capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(run.stderr[-2000:])
    parts = {m[1]: part for part in run.stdout.split("\n---\n") if (m := re.search(r"^name:\s+(\w+)$", part, re.M))}
    return {name: [x.strip() for x in parts[name].splitlines() if re.search(rf"\b{op}\b", x)] for name, op, _ in rows if made[name]}


def flags_kept(llc, doc):
    """{opcode: the accepted flags that the IR translator does not print}, for each opcode that it makes.

    LLVM IR does not accept `nneg` together with a fast-math flag, so `nneg` has its own function.
    """
    out = {}
    for op, entry in doc["opcodes"].items():
        form = next(f for _, o, f in forms(doc) if o == op)
        accepted = sorted(entry["flags"]["accepted"])
        for flags in ([x for x in accepted if x != "nneg"], [x for x in accepted if x == "nneg"]):
            made = ir_function("f", op, form, " ".join(flags))
            if not (made and flags):
                continue
            argv = [str(llc), "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-global-isel", "-stop-after=ir-translator", "-o", "-", "-"]
            run = subprocess.run(argv, input="".join(made), capture_output=True, text=True)
            if run.returncode:
                raise RuntimeError(run.stderr[-2000:])
            line = next(x for x in run.stdout.splitlines() if re.search(rf"\b{op}\b", x))
            out.setdefault(op, []).extend(x for x in flags if x not in line.split())
    return out


def compact(seen):
    """One letter for each subtarget in the order of `CPUS`."""
    return {name: "".join({"stays": "s", "changes": "c", "fails": "f", "stops": "x"}[row[c][0]] for c in CPUS) for name, row in seen.items()}


def record(llc, doc):
    """The content of docs/phase29/captures.json that comes from the compiler."""
    seen = observe(llc, doc)
    return {"llcSha256": identity(llc), "version": subprocess.run([str(llc), "--version"], capture_output=True, text=True).stdout.splitlines()[1].strip(),
            "subtargets": list(CPUS), "letters": {"s": "stays", "c": "changes", "f": "fails", "x": "stops"},
            "modes": [[*m[:4], got] for m, got in zip(MODES, moded(llc))],
            "attributes": [[a, [x for x in off if x in got] + sorted(got - set(off))] for (a, off), got in zip(ATTRIBUTES, printed_modes(llc))],
            "answers": compact(seen)}, seen


def expected(form, features):
    a = action(form, features)
    return "fails" if a["end"] in ("unsupported", "fails") else "stays" if a["action"] == "legal" else "completes"


def agrees(want, got):
    return want == got or want == "completes" and got in ("stays", "changes") or want == "fails" and got == "stops"


def observe(llc, doc, cpus=CPUS):
    """{form: {cpu: answer}} for each form of the document."""
    rows = list(forms(doc))
    # G_FCOPYSIGN with f16 and bf16 stops the compiler. These forms run alone, so the others need no search for them.
    alone = [r for r in rows if r[1] == "G_FCOPYSIGN" and not r[2]["legalizes"]]
    rest = [r for r in rows if r not in alone]

    def run(cpu):
        return {k: v for part in (rest, *([r] for r in alone)) for k, v in answers(llc, cpu, part).items()}
    found = dict(zip(cpus, each(run, cpus)))
    return {name: {c: found[c][name] for c in cpus} for name, _, _ in rows}


def differences(doc, seen):
    return [(name, cpu, expected(form, CPUS[cpu]), *got) for name, _, form in forms(doc) for cpu, got in seen[name].items()
            if not agrees(expected(form, CPUS[cpu]), got[0])]


def identity(llc):
    with open(llc, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("llc", type=Path)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--mir", choices=CPUS)
    a = ap.parse_args()
    doc = json.loads(FORMS.read_text())
    if a.mir:
        print(source(list(forms(doc))), end="")
        return 0
    found, seen = record(a.llc, doc)
    wrong = differences(doc, seen)
    if a.output:
        a.output.write_text(json.dumps(found, indent=1) + "\n")
    for w in wrong:
        print(*w)
    print(f"forms {len(seen)}, subtargets {len(CPUS)}, captures {len(seen) * len(CPUS)}, differences {len(wrong)}")
    return bool(wrong)


if __name__ == "__main__":
    os.environ.pop("PYTHONPATH", None)
    sys.exit(main())
