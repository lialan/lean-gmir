"""Snapshots of the case tables in the form that MachineVerifier of the LLVM pin accepts.

The case tables have the short form: a block can read a physical register that it does not declare, and a 2-bit value can
come from a 32-bit register. LLVM accepts neither. `valid` changes only the way in which the inputs arrive:

- each physical register that the function reads is a live-in register of the entry block;
- a COPY from or to a physical register has the width of the register. A G_TRUNC gives a narrower value, and a G_ANYEXT extends one;
- a table entry without an end returns its output registers.

`module` writes a snapshot before the legalizer, because AMDGPU has no legal operation on 2 or 8 bits there, and it turns
the liveness of the physical registers on. `declared` does the same for bodies that have full copies already, and each function
declares the registers that it reads: the product and MachineVerifier get the same text. `errors` runs MachineVerifier, and `unnoticed` shows that this check has an effect.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

import region_fixtures as fx

READ = re.compile(r"(%\w+)(:\w+)\((i\d+)\) = COPY (\$\w+)")
WRITE = re.compile(r"(\$[a-z]+\d+(?:_[a-z]+\d+)*) = COPY (%\w+)\((i\d+)\)")


def width(register):
    """The number of bits of `$vgpr3` or `$vgpr0_vgpr1`."""
    return 32 * len(register.split("_"))


def wide(lines, extend="G_ANYEXT"):
    """The same function with full copies from and to its physical registers. `extend` fills the register of a narrow result."""
    out, new = [], 1 + max((int(n) for s in lines for n in re.findall(r"%(\d+)\b", s)), default=-1)
    for s in lines:
        m = READ.fullmatch(s)
        if m and int(m[3][1:]) != width(m[4]):
            full = f"i{width(m[4])}"
            out += [f"%{new}{m[2]}({full}) = COPY {m[4]}", f"{m[1]}{m[2]}({m[3]}) = G_TRUNC %{new}({full})"]
            new += 1
        elif (m := WRITE.fullmatch(s)) and int(m[3][1:]) < width(m[1]):
            full = f"i{width(m[1])}"
            out += [f"%{new}:_({full}) = {extend} {m[2]}({m[3]})", f"{m[1]} = COPY %{new}({full})"]
            new += 1
        else:
            out.append(s)
    return out


def valid(lines):
    out = wide(lines)
    if not out[0].startswith("bb."):
        out.insert(0, "bb.0:")
    if not any(s.startswith(("S_ENDPGM", "SI_RETURN")) for s in out):
        written = dict.fromkeys(m[1] for s in out if (m := re.match(r"(\$\w+) = COPY ", s)))
        out.append("S_ENDPGM 0" + "".join(f", implicit {r}" for r in written))
    inputs = dict.fromkeys(m[4] for s in out if (m := READ.fullmatch(s)))
    if inputs:
        out.insert(2 if out[1].startswith("successors") else 1, "liveins: " + ", ".join(inputs))
    return out


def readable(lines):
    """The body of `valid` for the interpreters of the tests. They know no list of live-in registers."""
    return [s for s in valid(lines) if not s.startswith("liveins")]


def module(functions):
    return fx.module({n: valid(lines) for n, lines in functions.items()}, legalized=False)


def declared(functions):
    """A snapshot before the legalizer. The function and its entry block declare the same live-in registers, as after instruction selection
    of the arguments. A list of the entry block in the table is replaced. A later block has its own list in the table."""
    bodies, inputs = {}, []
    for name, lines in functions.items():
        lines = [s.strip() for s in lines]
        if not lines[0].startswith("bb."):
            lines.insert(0, "bb.0:")
        end = next((k for k, s in enumerate(lines) if k and s.startswith("bb.")), len(lines))
        entry = [s for s in lines[1:end] if not s.startswith("liveins:")]
        used = fx.read_first(lines)
        if used:
            entry.insert(int(entry[0].startswith("successors:")), "liveins: " + ", ".join(used))
        bodies[name] = [lines[0], *entry, *lines[end:]]
        inputs.append("liveins:\n" + "".join(f"  - {{ reg: '{r}' }}\n" for r in used) if used else "liveins:         []\n")
    rows = iter(inputs)
    text = re.sub("(?m)^tracksRegLiveness: true\n", lambda m: m[0] + next(rows), fx.module(bodies, legalized=False))
    assert next(rows, None) is None, "a function without its live-in registers"
    return text


def errors(llc, text):
    """What MachineVerifier says about a MIR file, or None if it accepts each function.

    A snapshot names its target. A test input without a module has the target options in its RUN line.
    """
    target = [] if "target triple" in text else re.findall(r"-m(?:triple|cpu|attr)=\S+", next((s for s in text.splitlines() if "RUN:" in s), ""))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.mir"
        path.write_text(text)
        run = subprocess.run([llc, *target, "-run-pass=none", "-verify-machineinstrs", "-o", os.devnull, str(path)],
                             capture_output=True, text=True)
    return None if run.returncode == 0 else run.stderr or f"exit code {run.returncode}"


def unnoticed(llc):
    """The names of the illegal functions that MachineVerifier does not reject for their own reason. An empty list is good."""
    text = module({"f": ["%0:_(i2) = COPY $vgpr0", "%1:_(i2) = G_FREEZE %0", "S_ENDPGM 0, implicit %1(i2)"]})
    legal = "    %2:_(i32) = COPY $vgpr0\n    %0:_(i2) = G_TRUNC %2(i32)\n"
    assert "    liveins: $vgpr0\n" in text and legal in text, text
    if errors(llc, text):
        return ["the legal function"]
    illegal = dict(no_live_in=(text.replace("    liveins: $vgpr0\n", ""), "undefined physical register"),
                   narrow_copy=(text.replace(legal, "    %0:_(i2) = COPY $vgpr0\n"), "Copy Instruction is illegal with mismatching sizes"))
    return [name for name, (changed, reason) in illegal.items() if reason not in (errors(llc, changed) or "")]
