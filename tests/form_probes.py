#!/usr/bin/env python3
"""One small input for each opcode of each legal form in docs/phase26/coverage.json (Phase 2.7, F0), and what the product says.

A probe is one instruction with its operands. It becomes two inputs of the product:
- a function, for `gmir diff`. The probed instruction is the same on both sides and its results are outputs. The two
  sides differ in an independent calculation, `(n & 255) & 15` against `n & 15`. So PROVED says that the function
  path has a meaning for the instruction and gives a function theorem about it. It is no proof about a rewrite of the
  instruction. In a third snapshot the mask is wrong, so no answer may be PROVED.
- a rewrite with the instruction on both sides, for `gmir verify`. PROVED says that the local path accepts the form.

Make the output of the product first. tests/verdicts.py runs the commands, also strict replay of each output:

    python3 -B -S tests/form_probes.py inputs IN                        IN must not exist
    lake env python3 -B -S tests/verdicts.py record . IN OUT --replay
    python3 -B -S tests/form_probes.py verifier --llc LLC > VERIFIER    what MachineVerifier says about each function

Then read it. These commands start no command of the product, and they write nothing into the output:

    python3 -B -S tests/form_probes.py check IN OUT READ --verifier VERIFIER     compare it with the inventory
    python3 -B -S tests/form_probes.py record IN OUT READ --verifier VERIFIER    write it to the inventory

`check` and `record` fail if a claim has no evidence of its own that strict replay accepted (`verdicts.faults`), if an
answer is not the answer to its probe, or if MachineVerifier does not agree with `Probe.illegal`. READ gets verdicts.json.

    lake env python3 -B -S tests/form_probes.py domains                 compare the types that the two readers accept
    python3 -B -S tests/form_probes.py table                            make docs/phase27/forms.md from the inventory
    python3 -B -S tests/form_probes.py scan [--llc LLC]                 only the function reader and MachineVerifier, as text

Nothing here is evidence for an acceptance case of Phase 2.7.
"""
import argparse
from collections import Counter, namedtuple
from concurrent.futures import ThreadPoolExecutor
import copy
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from unittest.mock import patch

import form_index
import region_fixtures as fx
from region_graph import Invalid, Unsupported
import region_program
from region_replay import project
import mir
import verdict
import verdicts
from worker import exchange

INVENTORY = fx.ROOT / "docs/phase26/coverage.json"
TABLE = fx.ROOT / "docs/phase27/forms.md"
WIDTHS = (1, 7, 8, 16, 24, 32, 64, 128, 256)
LANES = (2, 3, 4, 8, 16)
ELEMENTS = (1, 7, 8, 16, 32, 64, 128)
# How many functions one `gmir diff` gets, and how many rewrites one `gmir verify` gets.
FUNCTIONS, REWRITES = 110, 60
MEASUREMENT = dict(
    tool="tests/form_probes.py", record="docs/phase27/g0-f0.md",
    environment="amdgcn-amd-amdhsa, gfx1250, +wavefrontsize32, little-endian",
    fields="`measured` in each form has the answers to its probes. `function`: `gmir diff --forward` for a function that has the instruction on both "
           "sides, with a correct change of another instruction. `mutant`: the same with a wrong change. `rewrite`: `gmir verify` for the rewrite with "
           "the instruction on both sides, or for the text of the probe. `verifier`: the error of MachineVerifier, for the forms that are not legal.",
    domains="Which types the two readers accept, without a proof. `widths`: the function reader, for each scalar opcode with operands of one width, of "
            + ", ".join(map(str, WIDTHS)) + " bits. `rewriteWidths`: the rewrite reader for the same instructions. A division has the line `undefined "
            "division` there. `shapes`: the rewrite reader for each vector opcode, as `lanes x element bits`, of " + ", ".join(map(str, LANES)) +
            " lanes and " + ", ".join(map(str, ELEMENTS)) + " bits. `shaped` in the tool has the meaning of the two numbers for each form.",
    meaning="PROVED in `function` and REFUTED in `mutant` are claims about the function. REGIONS_PROVED and REGIONS_REFUTED are about the other "
            "instruction only. An accepted type is no proof. No answer here discharges an acceptance case.")
# form       the family in coverage.json
# name       unique, for example G_ADD or G_ADD-nuw
# inputs     the types of %x, %y, %z, %w
# body       the definitions. The operands have no type
# outputs    (register, type) of each result
# text       the rewrite, if it is not made from the body. None: a rewrite cannot have the form
# illegal    the error of MachineVerifier, if the form is not legal in the pin
Probe = namedtuple("Probe", "form name inputs body outputs text illegal blocks", defaults=("", "", False))
NOW = "`now` in each form, and `now` of the inventory with the accepted types, are the answers of the last measurement (stage D of Phase 2.7). " \
      "`measured` and the tables `widths`, `rewriteWidths` and `shapes` stay the baseline F0, so the two denominators are the same."


def bits(ty):
    """(lanes, element width) of a type. A scalar has one lane."""
    m = re.fullmatch(r"<(\d+) x [a-z]+(\d+)>|[a-z]+(\d+)", ty)
    return (int(m[1]), int(m[2])) if m[1] else (1, int(m[3]))


def vector(n, w):
    return f"<{n} x i{w}>" if n > 1 else f"i{w}"


def register(at, width):
    """The VGPR tuple of this size from $vgpr<at>."""
    return "$" + "_".join(f"vgpr{at + k}" for k in range(max(width // 32, 1)))


def entry(name, ty, at):
    """Read an input. A type without a register of its size is a truncation or a merge of 32-bit parts."""
    n, w = bits(ty)
    if ty.startswith("p") or ty.startswith("f") and w >= 32:
        return [f"%{name}:_({ty}) = COPY {register(at, 64 if ty in ('p0', 'p1') else w)}"], at + (2 if ty in ("p0", "p1") else w // 32)
    if ty.startswith("f"):
        return [f"%{name}i:_(i32) = COPY {register(at, 32)}", f"%{name}t:_(i{w}) = G_TRUNC %{name}i",
                f"%{name}:_({ty}) = G_BITCAST %{name}t"], at + 1
    if n * w > 256 or w > 64 and w % 32 or 32 < w < 64:
        full = (w + 31) // 32 * 32
        parts = [f"%{name}{k}:_(i32) = COPY {register(at + k, 32)}" for k in range(full // 32)]
        whole = name if full == w else name + "m"
        parts.append(f"%{whole}:_(i{full}) = G_MERGE_VALUES " + ", ".join(f"%{name}{k}" for k in range(full // 32)))
        return parts + ([] if full == w else [f"%{name}:_(i{w}) = G_TRUNC %{whole}"]), at + full // 32
    if w < 32:
        return [f"%{name}i:_({vector(n, 32)}) = COPY {register(at, 32 * n)}", f"%{name}:_({ty}) = G_TRUNC %{name}i"], at + n
    return [f"%{name}:_({ty}) = COPY {register(at, n * w)}"], at + n * w // 32


def leave(name, ty, at):
    """Write an output. A small one is extended, and one without a register of its size goes to parts of 32 bits."""
    n, w = bits(ty)
    if ty.startswith("p"):
        return [f"{register(at, 64)} = COPY %{name}({ty})"], at + 2
    if ty.startswith("f") and w < 32:
        return [f"%{name}b:_(i{w}) = G_BITCAST %{name}({ty})", f"%{name}o:_(i32) = G_ZEXT %{name}b",
                f"{register(at, 32)} = COPY %{name}o(i32)"], at + 1
    if w < 32:
        return [f"%{name}o:_({vector(n, 32)}) = G_ZEXT %{name}", f"{register(at, 32 * n)} = COPY %{name}o({vector(n, 32)})"], at + n
    if n * w > 256 or n == 1 and (w > 64 and w % 32 or 32 < w < 64):
        full = (w + 31) // 32 * 32
        rows = [] if full == w else [f"%{name}e:_(i{full}) = G_ZEXT %{name}"]
        parts = [f"%{name}{k}" for k in range(full // 32)]
        rows.append(", ".join(f"{p}:_(i32)" for p in parts) + f" = G_UNMERGE_VALUES %{name}{'' if full == w else 'e'}")
        return rows + [f"{register(at + k, 32)} = COPY {p}(i32)" for k, p in enumerate(parts)], at + full // 32
    return [f"{register(at, n * w)} = COPY %{name}({ty})"], at + n * w // 32


SIDES = dict(before="%n1:_(i32) = G_AND %n, #255\n%n2:_(i32) = G_AND %n1, #15", after="%n2:_(i32) = G_AND %n, #15",
             wrong="%n2:_(i32) = G_AND %n, #14")


def function(probe, side):
    """The lines of one side."""
    lines, at = [], 0
    for name, ty in zip("xyzw", probe.inputs):
        rows, at = entry(name, ty, at)
        lines += rows
    lines.append("%n:_(i32) = COPY $vgpr40")
    change = SIDES[side].splitlines()
    done, at = [], 48
    for name, ty in probe.outputs:
        rows, at = leave(name, ty, at)
        done += rows
    done.append("$vgpr41 = COPY %n2(i32)")
    code = [s.strip() for s in probe.body.splitlines() if s.strip()]
    if probe.blocks:       # The body has its own blocks. The independent calculation is in the entry block.
        first = next(k for k, s in enumerate(code) if s == "ENTRY")
        head, tail = code[:first], code[first + 1:]
        return fx.number(["bb.0:", *head, *lines, *change, *tail, *done])
    return fx.number([*lines, *change, *code, *done])


def rewrite(probe):
    """The standalone rewrite with the probed instruction on both sides, or None."""
    if probe.text is None or probe.blocks:
        return None
    if probe.text and not probe.body:
        return probe.text
    head = probe.text + "\n" if probe.text else "inputs " + ", ".join(f"%{n}:_({t})" for n, t in zip("xyzw", probe.inputs)) + "\n" if probe.inputs else ""
    side = "\n".join(s.strip() for s in probe.body.splitlines() if s.strip()) + "\nret " + ", ".join(f"%{n}" for n, _ in probe.outputs)
    return f"{head}{side}\n=>\n{side}\n"


BINARY = {"S.WRAP": "ADD SUB MUL", "S.LOGIC": "AND XOR", "S.OR": "OR", "S.MINMAX": "SMIN SMAX UMIN UMAX", "S.ABD": "ABDS ABDU",
          "S.AVG": "UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL", "S.MULH": "UMULH SMULH", "S.UDIV": "UDIV", "S.SDIV": "SDIV",
          "S.UREM": "UREM", "S.SREM": "SREM", "S.ADDSUB_SAT": "UADDSAT SADDSAT USUBSAT SSUBSAT", "S.CLMUL": "CLMUL CLMULH CLMULR"}
UNARY = {"S.ABS": "ABS", "S.BITREVERSE": "BITREVERSE", "S.BSWAP": "BSWAP", "S.FREEZE": "FREEZE", "S.BARRIER": "CONSTANT_FOLD_BARRIER"}
SHIFT = {"S.SHL": "SHL", "S.SHR": "LSHR ASHR", "S.ROTATE": "ROTL ROTR", "S.SHL_SAT": "USHLSAT SSHLSAT"}
COUNTS = {"S.COUNT": "CTPOP CTLZ CTTZ", "S.CTLS": "CTLS", "S.COUNT_ZP": "CTLZ_ZERO_POISON CTTZ_ZERO_POISON"}
FLAGGED = (("S.WRAP", "ADD SUB MUL", "nuw nsw"), ("S.OR", "OR", "disjoint"), ("S.SHL", "SHL", "nuw nsw"),
           ("S.SHR", "LSHR ASHR", "exact"), ("S.UDIV", "UDIV", "exact"), ("S.SDIV", "SDIV", "exact"))
OVERFLOW = "UADDO SADDO USUBO SSUBO UMULO SMULO"
CARRY = "UADDE SADDE USUBE SSUBE"
REDUCE = "ADD MUL AND OR XOR SMAX SMIN UMAX UMIN"
ATOMICS = """XCHG ADD SUB AND NAND OR XOR MAX MIN UMAX UMIN UINC_WRAP UDEC_WRAP USUB_COND USUB_SAT""".split()
ATOMIC_FP = "FADD FSUB FMAX FMIN FMAXIMUM FMINIMUM FMAXIMUMNUM FMINIMUMNUM".split()


def scalar(form, op, w):
    """The probe of a scalar opcode whose value operands have one width."""
    t = f"i{w}"
    if form in BINARY:
        return Probe(form, f"G_{op}", (t, t), f"%r:_({t}) = G_{op} %x, %y", (("r", t),))
    if form in UNARY:
        return Probe(form, f"G_{op}", (t,), f"%r:_({t}) = G_{op} %x", (("r", t),))
    if form in SHIFT:
        return Probe(form, f"G_{op}", (t, "i32"), f"%r:_({t}) = G_{op} %x, %y", (("r", t),))
    if form in COUNTS:
        return Probe(form, f"G_{op}", (t,), f"%r:_(i32) = G_{op} %x", (("r", "i32"),))
    if form == "S.FUNNEL":
        return Probe(form, f"G_{op}", (t, t, "i32"), f"%r:_({t}) = G_{op} %x, %y, %z", (("r", t),))
    if form == "S.ICMP.s1":
        return Probe(form, f"G_{op}", (t, t), f"%r:_(i1) = G_{op} intpred(slt), %x, %y", (("r", "i1"),))
    if form == "S.CMP3":
        return Probe(form, f"G_{op}", (t, t), f"%r:_(i32) = G_{op} %x, %y", (("r", "i32"),))
    if form == "S.SELECT.s1":
        return Probe(form, f"G_{op}", (t, t, "i1"), f"%r:_({t}) = G_{op} %z, %x, %y", (("r", t),))
    if form in ("S.OVERFLOW", "S.UDIVREM", "S.SDIVREM"):
        second = "i1" if form == "S.OVERFLOW" else t
        return Probe(form, f"G_{op}", (t, t), f"%r:_({t}), %s:_({second}) = G_{op} %x, %y", (("r", t), ("s", second)))
    if form == "S.CARRY":
        return Probe(form, f"G_{op}", (t, t, "i1"), f"%r:_({t}), %s:_(i1) = G_{op} %x, %y, %z", (("r", t), ("s", "i1")))
    if form == "S.CONSTANT":
        value = "true" if w == 1 else 1
        return Probe(form, f"G_{op}", (t,), f"%k:_({t}) = G_CONSTANT {t} {value}\n%r:_({t}) = G_XOR %x, %k", (("r", t),))
    if form == "S.IMPLICIT_DEF":
        return Probe(form, f"G_{op}", (t,), f"%r:_({t}) = G_IMPLICIT_DEF", (("r", t),))
    raise KeyError(form)


SCALAR = {**BINARY, **UNARY, **SHIFT, **COUNTS, "S.FUNNEL": "FSHL FSHR", "S.ICMP.s1": "ICMP", "S.CMP3": "SCMP UCMP",
          "S.SELECT.s1": "SELECT", "S.OVERFLOW": OVERFLOW, "S.UDIVREM": "UDIVREM", "S.SDIVREM": "SDIVREM", "S.CARRY": CARRY,
          "S.CONSTANT": "CONSTANT", "S.IMPLICIT_DEF": "IMPLICIT_DEF"}


def build():
    """Name to probe. A name is the form and the opcode."""
    found = {}

    def add(form, name, inputs, body, outputs, **more):
        put(Probe(form, name, tuple(inputs), body, tuple(outputs), **more))

    def put(p):
        key = f"{p.form}/{p.name}"
        assert key not in found, key
        found[key] = p
    r32, x32, xy = (("r", "i32"),), ("i32",), ("i32", "i32")
    v2, v4 = "<2 x i32>", "<4 x i16>"
    rv = (("r", v2),)
    for form, ops in SCALAR.items():
        for op in ops.split():
            put(scalar(form, op, 32))
    for form, ops, flags in FLAGGED:
        for op in ops.split():
            for flag in flags.split():
                p = scalar(form, op, 32)
                put(p._replace(name=f"{p.name}-{flag}", body=p.body.replace("= ", f"= {flag} ")))
    # Scalar forms with several widths or an immediate.
    for op, flags in (("ZEXT", "nneg"), ("SEXT", "")):
        for flag in ("", *flags.split()):
            add(f"S.{op}", f"G_{op}" + (flag and "-" + flag), ("i8",), f"%r:_(i32) = {flag} G_{op} %x".replace("  ", " "), r32)
    add("S.ANYEXT", "G_ANYEXT", ("i8",), "%r:_(i32) = G_ANYEXT %x", r32)
    # In a rewrite the extension must be inside, because the reader accepts it only below an operation that ignores the high bits.
    add("S.ANYEXT", "G_ANYEXT-masked", ("i8",), "%a:_(i32) = G_ANYEXT %x\n%k:_(i32) = G_CONSTANT i32 255\n%r:_(i32) = G_AND %a, %k", r32)
    add("S.ANYEXT", "G_ANYEXT-ignored", ("i8",), "%a:_(i32) = G_ANYEXT %x\n%r:_(i32) = G_SEXT_INREG %a, 8", r32)

    def text(form, name, rewrite):
        add(form, name, (), "", (), text=rewrite)

    def example(name):
        return (fx.ROOT / f"examples/{name}.mir").read_text()
    # One extension at the end of each side: the reader compares the low bits only (`terminal` in integration/fixed.py).
    ends = "inputs %x:_(i8)\n%a:_(i16) = G_ANYEXT %x\nret %a\n=>\n%b:_(i8) = G_XOR %x, i8 {}\n%c:_(i16) = G_ANYEXT %b\nret %c\n"
    text("S.ANYEXT", "G_ANYEXT-terminal", ends.format(0))
    text("S.ANYEXT", "G_ANYEXT-terminal-wrong", ends.format(1))
    text("S.ANYEXT", "G_ANYEXT-terminal-one-side", ends.format(0).replace("G_ANYEXT", "G_ZEXT", 1))
    # These shapes have their own models (integration/models.py), before the general reader.
    text("S.ANYEXT", "G_ANYEXT-widen-rotate", example("widen-rotr"))
    text("S.ANYEXT", "G_ANYEXT-pack", example("pack-bf16"))
    for flag in ("", "nuw", "nsw"):
        add("S.TRUNC", "G_TRUNC" + (flag and "-" + flag), x32, f"%r:_(i8) = {flag} G_TRUNC %x".replace("  ", " "), [("r", "i8")])
    for op in ("SSAT_S", "SSAT_U", "USAT_U"):
        add("S.TRUNC_SAT", f"G_TRUNC_{op}", x32, f"%r:_(i8) = G_TRUNC_{op} %x", [("r", "i8")])
    # A freeze in a rewrite has its own decoder (integration/frozen.py). It accepts no calculation.
    side = "%a:_(i32) = G_ADD %x, i32 1\n%r:_(i32) = G_FREEZE %a\nret %r\n"
    text("S.FREEZE", "G_FREEZE-computed", f"inputs %x:_(i32)\n{side}=>\n{side}")
    text("S.FREEZE", "G_FREEZE-truncated", example("freeze-trunc"))
    add("S.SEXT_INREG", "G_SEXT_INREG", x32, "%r:_(i32) = G_SEXT_INREG %x, 8", r32)
    for op in ("SEXT", "ZEXT"):
        add("S.ASSERT_EXT", f"G_ASSERT_{op}", x32, f"%r:_(i32) = G_ASSERT_{op} %x, 8", r32)
    add("S.ASSERT_ALIGN.int", "G_ASSERT_ALIGN", x32, "%r:_(i32) = G_ASSERT_ALIGN %x, 8", r32)
    add("S.ICMP.s1", "G_ICMP-samesign", xy, "%r:_(i1) = samesign G_ICMP intpred(slt), %x, %y", [("r", "i1")])
    add("S.ICMP.wide", "G_ICMP", xy, "%r:_(i32) = G_ICMP intpred(slt), %x, %y", r32)
    add("S.SELECT.s1", "G_SELECT-unpredictable", ("i32", "i32", "i1"), "%r:_(i32) = unpredictable G_SELECT %z, %x, %y", r32)
    add("S.SELECT.wide", "G_SELECT", ("i32", "i32", "i32"), "%r:_(i32) = G_SELECT %z, %x, %y", r32)
    for op in OVERFLOW.split():
        add("S.OVERFLOW.wide", f"G_{op}", xy, f"%r:_(i32), %s:_(i32) = G_{op} %x, %y", [("r", "i32"), ("s", "i32")])
    for op in CARRY.split():
        add("S.CARRY.wide", f"G_{op}", ("i32",) * 3, f"%r:_(i32), %s:_(i32) = G_{op} %x, %y, %z", [("r", "i32"), ("s", "i32")])
    constant = "%a:_(i32) = G_CONSTANT i32 {}\n%b:_(i32) = G_CONSTANT i32 {}\n%r:_(i32) = G_{} %x, %a, %b"
    for op in ("UBFX", "SBFX"):
        add("S.BFX", f"G_{op}-constant", x32, constant.format(4, 4, op), r32)
        add("S.BFX", f"G_{op}-register", ("i32",) * 3, f"%r:_(i32) = G_{op} %x, %y, %z", r32)
        add("S.BFX", f"G_{op}-register-offset", xy, f"%b:_(i32) = G_CONSTANT i32 4\n%r:_(i32) = G_{op} %x, %y, %b", r32)
        add("S.BFX", f"G_{op}-register-size", xy, f"%a:_(i32) = G_CONSTANT i32 4\n%r:_(i32) = G_{op} %x, %a, %y", r32)
        # Outside the range that the pin promises. No path must give an answer.
        add("AMB.BFX_RANGE", f"G_{op}-beyond", x32, constant.format(31, 2, op), r32)
        add("AMB.BFX_RANGE", f"G_{op}-empty", x32, constant.format(0, 0, op), r32)
        add("AMB.BFX_VECTOR_RANGE", f"G_{op}", ("i32", v2, v2), f"%r:_(i32) = G_{op} %x, %y, %z", r32)
        add("INAPP.BFX.vector", f"G_{op}", (v2, "i32", "i32"), f"%r:_({v2}) = G_{op} %x, %y, %z", rv, illegal="Bitfield extraction is not supported on vectors")
    add("S.EXTRACT", "G_EXTRACT", x32, "%r:_(i8) = G_EXTRACT %x, 8", [("r", "i8")])
    add("S.INSERT", "G_INSERT", ("i32", "i8"), "%r:_(i32) = G_INSERT %x, %y, 8", r32)
    for form, ops in COUNTS.items():
        for op in ops.split():
            # The largest count of a 32-bit source is 32, and 31 for the opcodes that are not in S.COUNT.
            fit = 6 if form == "S.COUNT" else 5
            for kind, note, w in ((form, "tight", fit), ("AMB.COUNT_NARROW", "narrow", fit - 1)):
                add(kind, f"G_{op}-{note}", x32, f"%r:_(i{w}) = G_{op} %x", [("r", f"i{w}")])
    for op in "SMULFIX UMULFIX SMULFIXSAT UMULFIXSAT SDIVFIX UDIVFIX SDIVFIXSAT UDIVFIXSAT".split():
        form = "S." + op[1:]
        add(form, f"G_{op}", xy, f"%r:_(i32) = G_{op} %x, %y, 2", r32)
        add("DEF.FIX.vector", f"G_{op}", (v2, v2), f"%r:_({v2}) = G_{op} %x, %y, 2", rv)
    for count in (2, 4, 8, 9, 16):
        w = 32 if count <= 4 else 8
        parts = [f"%p{k}" for k in range(count)]
        names = ", ".join(f"{p}:_(i{w})" for p in parts)
        total = f"i{count * w}"
        add("S.UNMERGE", f"G_UNMERGE_VALUES-{count}", (total,), f"{names} = G_UNMERGE_VALUES %x", [(p[1:], f"i{w}") for p in parts])
        same = "\n".join(f"%p{k}:_(i{w}) = G_ADD %x, %x" for k in range(count))
        add("S.MERGE", f"G_MERGE_VALUES-{count}", (f"i{w}",), f"{same}\n%r:_({total}) = G_MERGE_VALUES " + ", ".join(parts), [("r", total)])
    add("S.BITCAST", "G_BITCAST", x32, "%s:_(s32) = G_BITCAST %x\n%r:_(i32) = G_BITCAST %s", r32)
    add("BRIDGE.COPY", "COPY", x32, "%r:_(i32) = COPY %x", r32)
    add("BRIDGE.COPY", "COPY-vector", (v2,), f"%r:_({v2}) = COPY %x", rv)
    # A type that is smaller than the register. The register class of the target permits it.
    add("BRIDGE.COPY.class", "COPY", (), "%r:_(i16) = COPY $vgpr0", [("r", "i16")], text=None)
    add("AMB.CLASS_OPERAND", "COPY-subregister", (), "%q:vreg_64 = COPY $vgpr0_vgpr1\n%r:_(i32) = COPY %q.sub0", r32, text=None)

    # Control flow.
    diamond = ("bb.0:\nsuccessors: %bb.1, %bb.2\nENTRY\nG_BRCOND %z, %bb.1\nG_BR %bb.2\nbb.1:\nsuccessors: %bb.2\n"
               "%u:_({0}) = G_XOR %x, %y\nG_BR %bb.2\nbb.2:\n%r:_({0}) = G_PHI %x, %bb.0, %u, %bb.1")
    diamond = diamond.removeprefix("bb.0:\n")
    add("PRES.PHI.scalar", "G_PHI", ("i32", "i32", "i1"), diamond.format("i32"), r32, blocks=True)
    add("PRES.BRANCH.s1", "G_BRCOND", ("i32", "i32", "i1"), diamond.format("i32"), r32, blocks=True)
    add("PRES.BRANCH.s1", "G_BR", xy, "successors: %bb.1\nENTRY\nG_BR %bb.1\nbb.1:\n%r:_(i32) = G_XOR %x, %y", r32, blocks=True)
    add("S.BRCOND.wide", "G_BRCOND", ("i32", "i32", "i32"), diamond.format("i32"), r32, blocks=True)
    add("V.PHI", "G_PHI", (v2, v2, "i1"), diamond.format(v2), rv, blocks=True)

    # Vectors.
    add("V.BUILD", "G_BUILD_VECTOR", xy, f"%r:_({v2}) = G_BUILD_VECTOR %x, %y", rv)
    add("V.BUILD_TRUNC", "G_BUILD_VECTOR_TRUNC", xy, "%r:_(<2 x i16>) = G_BUILD_VECTOR_TRUNC %x, %y", [("r", "<2 x i16>")])
    add("V.CONCAT", "G_CONCAT_VECTORS", ("<2 x i16>",) * 2, f"%r:_({v4}) = G_CONCAT_VECTORS %x, %y", [("r", v4)])
    add("V.SPLAT", "G_SPLAT_VECTOR", x32, f"%r:_({v2}) = G_SPLAT_VECTOR %x", rv)
    add("V.INSERT_SUBVECTOR", "G_INSERT_SUBVECTOR", (v4, "<2 x i16>"), f"%r:_({v4}) = G_INSERT_SUBVECTOR %x, %y, 2", [("r", v4)])
    add("V.EXTRACT_SUBVECTOR", "G_EXTRACT_SUBVECTOR", (v4,), "%r:_(<2 x i16>) = G_EXTRACT_SUBVECTOR %x, 2", [("r", "<2 x i16>")])
    index = "%k:_(i32) = G_CONSTANT i32 1\n"
    add("V.INSERT_ELT", "G_INSERT_VECTOR_ELT-constant", (v2, "i32"), index + f"%r:_({v2}) = G_INSERT_VECTOR_ELT %x, %y, %k", rv)
    add("V.INSERT_ELT", "G_INSERT_VECTOR_ELT-register", (v2, "i32", "i32"), f"%r:_({v2}) = G_INSERT_VECTOR_ELT %x, %y, %z", rv)
    add("V.EXTRACT_ELT", "G_EXTRACT_VECTOR_ELT-constant", (v2,), index + "%r:_(i32) = G_EXTRACT_VECTOR_ELT %x, %k", r32)
    add("V.EXTRACT_ELT", "G_EXTRACT_VECTOR_ELT-register", (v2, "i32"), "%r:_(i32) = G_EXTRACT_VECTOR_ELT %x, %y", r32)
    add("V.EXTRACT_ELT", "G_EXTRACT_VECTOR_ELT-bounded", (v2, "i32"),
        "%k:_(i32) = G_CONSTANT i32 1\n%i:_(i32) = G_AND %y, %k\n%r:_(i32) = G_EXTRACT_VECTOR_ELT %x, %i", r32)
    add("V.SHUFFLE", "G_SHUFFLE_VECTOR", (v2, v2), f"%r:_({v2}) = G_SHUFFLE_VECTOR %x, %y, shufflemask(0, 3)", rv)
    add("V.SHUFFLE", "G_SHUFFLE_VECTOR-undef", (v2, v2), f"%r:_({v2}) = G_SHUFFLE_VECTOR %x, %y, shufflemask(0, undef)", rv)
    add("V.BITCAST", "G_BITCAST-regroup", (v2,), f"%r:_({v4}) = G_BITCAST %x", [("r", v4)])
    add("V.BITCAST", "G_BITCAST-scalar", (v2,), "%r:_(i64) = G_BITCAST %x", [("r", "i64")])
    add("V.BITCAST", "G_BITCAST-unaligned", ("<2 x i24>",), "%r:_(<3 x i16>) = G_BITCAST %x", [("r", "<3 x i16>")])
    add("V.UNMERGE", "G_UNMERGE_VALUES-lanes", (v2,), "%r:_(i32), %s:_(i32) = G_UNMERGE_VALUES %x", [("r", "i32"), ("s", "i32")])
    add("V.UNMERGE", "G_UNMERGE_VALUES-vectors", (v4,), "%r:_(<2 x i16>), %s:_(<2 x i16>) = G_UNMERGE_VALUES %x",
        [("r", "<2 x i16>"), ("s", "<2 x i16>")])
    add("V.UNMERGE.regroup", "G_UNMERGE_VALUES", (v4,), "%r:_(i32), %s:_(i32) = G_UNMERGE_VALUES %x", [("r", "i32"), ("s", "i32")])
    add("V.FREEZE", "G_FREEZE", (v2,), f"%r:_({v2}) = G_FREEZE %x", rv)
    # Lanes of 1024 bits: only the decoder for freezes accepts this width.
    text("V.FREEZE", "G_FREEZE-s1024", example("freeze-lanes"))
    text("V.FREEZE", "G_FREEZE-s1024-wrong", example("freeze-lanes").replace("ret %a, %b, %a", "ret %a, %b, %b", 1))
    text("V.FREEZE", "G_FREEZE-shuffle", example("freeze-shuffle"))
    # The groups of a vector opcode with operands of one type, by operand count.
    for form, ops, flags in (("V.WRAP", "ADD SUB MUL", "nuw nsw"), ("V.LOGIC", "AND OR XOR", ""),
                             ("V.MINMAX", "SMIN SMAX UMIN UMAX", ""), ("V.SHIFT", "SHL LSHR ASHR", ""),
                             ("PRES.VECTOR.elementwise", "ABDS ABDU UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL UADDSAT SADDSAT USUBSAT "
                              "SSUBSAT USHLSAT SSHLSAT UMULH SMULH CLMUL CLMULH CLMULR ROTL ROTR SCMP UCMP", "")):
        for op in ops.split():
            for flag in ("", *flags.split()):
                add(form, f"G_{op}" + (flag and "-" + flag), (v2, v2), f"%r:_({v2}) = {flag} G_{op} %x, %y".replace("  ", " "), rv)
    for op, flag in (("OR", "disjoint"), ("SHL", "nuw"), ("SHL", "nsw"), ("LSHR", "exact"), ("ASHR", "exact")):
        add("V.LOGIC" if op == "OR" else "V.SHIFT", f"G_{op}-{flag}", (v2, v2), f"%r:_({v2}) = {flag} G_{op} %x, %y", rv)
    for op in ("ABS BSWAP BITREVERSE CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON CONSTANT_FOLD_BARRIER").split():
        add("PRES.VECTOR.elementwise", f"G_{op}", (v2,), f"%r:_({v2}) = G_{op} %x", rv)
    for op in ("FSHL", "FSHR"):
        add("PRES.VECTOR.elementwise", f"G_{op}", (v2,) * 3, f"%r:_({v2}) = G_{op} %x, %y, %z", rv)
    for op in ("SEXT_INREG", "ASSERT_SEXT", "ASSERT_ZEXT"):
        add("PRES.VECTOR.elementwise", f"G_{op}", (v2,), f"%r:_({v2}) = G_{op} %x, 8", rv)
    for op in ("SSAT_S", "SSAT_U", "USAT_U"):
        add("PRES.VECTOR.elementwise", f"G_TRUNC_{op}", (v2,), f"%r:_(<2 x i16>) = G_TRUNC_{op} %x", [("r", "<2 x i16>")])
    add("PRES.ASSERT_ALIGN.vector", "G_ASSERT_ALIGN", (v2,), f"%r:_({v2}) = G_ASSERT_ALIGN %x, 8", rv)
    for op, flags in (("TRUNC", "nuw nsw"), ("ZEXT", "nneg"), ("SEXT", ""), ("ANYEXT", "")):
        a, b = ("<2 x i16>", v2) if op != "TRUNC" else (v2, "<2 x i16>")
        for flag in ("", *flags.split()):
            add(f"V.{op}", f"G_{op}" + (flag and "-" + flag), (a,), f"%r:_({b}) = {flag} G_{op} %x".replace("  ", " "), [("r", b)])
    add("V.ANYEXT", "G_ANYEXT-truncated", ("<2 x i16>",), f"%a:_({v2}) = G_ANYEXT %x\n%r:_(<2 x i16>) = G_TRUNC %a", [("r", "<2 x i16>")])
    add("V.ANYEXT", "G_ANYEXT-bit", ("<2 x i1>",), f"%a:_({v2}) = G_ANYEXT %x\n%r:_({v2}) = G_SEXT_INREG %a, 1", rv)
    for name, ty in (("", "<2 x i1>"), ("-wide", v2)):
        add("V.ICMP", "G_ICMP" + name, (v2, v2), f"%r:_({ty}) = G_ICMP intpred(slt), %x, %y", [("r", ty)])
    for form, ty in (("lane", "<2 x i1>"), ("lane.wide", v2), ("whole", "i1"), ("whole.wide", "i32")):
        add(f"V.SELECT.{form}", "G_SELECT", (v2, v2, ty), f"%r:_({v2}) = G_SELECT %z, %x, %y", rv)
    for op in REDUCE.split():
        add("V.REDUCE.same", f"G_VECREDUCE_{op}", (v4,), f"%r:_(i16) = G_VECREDUCE_{op} %x", [("r", "i16")])
        add("V.REDUCE.wide", f"G_VECREDUCE_{op}", (v4,), f"%r:_(i32) = G_VECREDUCE_{op} %x", r32)
    # Vector division needs a divisor that cannot trap in any lane: a constant or a guard.
    for op in "SDIV UDIV SREM UREM SDIVREM UDIVREM".split():
        lhs, outs = (f"%r:_({v2}), %s:_({v2})", [("r", v2), ("s", v2)]) if op.endswith("DIVREM") else (f"%r:_({v2})", rv)
        divisors = {"": (3, 3), "-lanes": (3, 7), "-zero-lane": (3, 0)} | ({"-minus-one-lane": (3, -1)} if op[0] == "S" else {})
        for note, lanes in divisors.items():
            made = "\n".join(f"%k{k}:_(i32) = G_CONSTANT i32 {c}" for k, c in enumerate(lanes))
            add("PRES.VECTOR.division", f"G_{op}{note}", (v2,), f"{made}\n%d:_({v2}) = G_BUILD_VECTOR %k0, %k1\n{lhs} = G_{op} %x, %d", outs)
        add("PRES.VECTOR.division", f"G_{op}-register", (v2, v2), f"{lhs} = G_{op} %x, %y", outs)
        side = f"{lhs} = G_{op} %x, %y\nret " + ", ".join(f"%{n}" for n, _ in outs) + "\n"
        types = f"inputs %x:_({v2}), %y:_({v2})\n"
        text("PRES.VECTOR.division", f"G_{op}-guarded", f"{types}pre {op[0].lower()}divfits(%x, %y, 32)\n{side}=>\n{side}")
        text("PRES.VECTOR.division", f"G_{op}-undefined", f"{mir.UNDEFINED}\n{types}{side}=>\n{side}")
    for op in OVERFLOW.split():
        add("PRES.VECTOR.multi", f"G_{op}", (v2, v2), f"%r:_({v2}), %s:_(<2 x i1>) = G_{op} %x, %y", [("r", v2), ("s", "<2 x i1>")])
        add("AMB.CARRY_WIDE", f"G_{op}", (v2, v2), f"%r:_({v2}), %s:_({v2}) = G_{op} %x, %y", [("r", v2), ("s", v2)])
    for op in CARRY.split():
        add("PRES.VECTOR.carry", f"G_{op}", (v2, v2, "<2 x i1>"), f"%r:_({v2}), %s:_(<2 x i1>) = G_{op} %x, %y, %z",
            [("r", v2), ("s", "<2 x i1>")])
        add("AMB.CARRY_WIDE", f"G_{op}", (v2,) * 3, f"%r:_({v2}), %s:_({v2}) = G_{op} %x, %y, %z", [("r", v2), ("s", v2)])
    add("PRES.IMPLICIT_DEF.vector", "G_IMPLICIT_DEF-frozen", (), f"%u:_({v2}) = G_IMPLICIT_DEF\n%r:_({v2}) = G_FREEZE %u", rv)
    add("DEF.IMPLICIT_DEF.vector", "G_IMPLICIT_DEF", (), f"%r:_({v2}) = G_IMPLICIT_DEF", rv)
    add("DEF.VECTOR_COMPRESS", "G_VECTOR_COMPRESS", (v2, "<2 x i1>", v2), f"%r:_({v2}) = G_VECTOR_COMPRESS %x, %y, %z", rv)

    # Floating point, pointers and intrinsics that only the rewrite reader accepts.
    f32, rf = ("f32",), (("r", "f32"),)
    for op in ("FNEG", "FABS"):
        add("PRES.FP", f"G_{op}", f32, f"%r:_(f32) = G_{op} %x", rf)
    add("PRES.FP", "G_FCOPYSIGN", ("f32", "f32"), "%r:_(f32) = G_FCOPYSIGN %x, %y", rf)
    add("PRES.FP", "G_FPEXT", f32, "%r:_(f64) = G_FPEXT %x", [("r", "f64")])
    add("PRES.FP", "G_FPTRUNC", f32, "%r:_(f16) = G_FPTRUNC %x", [("r", "f16")])
    for op in ("FPTOSI", "FPTOUI", "FPTOSI_SAT", "FPTOUI_SAT"):
        add("PRES.FP", f"G_{op}", f32, f"%r:_(i32) = G_{op} %x", r32)
    for op in ("SITOFP", "UITOFP"):
        add("PRES.FP", f"G_{op}", x32, f"%r:_(f32) = G_{op} %x", rf)
    add("PRES.FP", "G_FCMP", ("f32", "f32"), "%r:_(i1) = G_FCMP floatpred(olt), %x, %y", [("r", "i1")])
    add("PRES.FP", "G_IS_FPCLASS", f32, "%r:_(i1) = G_IS_FPCLASS %x, 3", [("r", "i1")])
    for name in ("ldexp-sext", "frexp-sext"):
        add("PRES.FP.models", "G_FLDEXP" if name[0] == "l" else "G_FFREXP", (), "", (), text=example(name))
    add("PRES.POINTER", "G_INTTOPTR", ("i64",), "%r:_(p0) = G_INTTOPTR %x", [("r", "p0")])
    add("PRES.POINTER", "G_PTRTOINT", ("p0",), "%r:_(i64) = G_PTRTOINT %x", [("r", "i64")])
    add("PRES.POINTER", "G_PTR_ADD", ("p0", "i64"), "%r:_(p0) = G_PTR_ADD %x, %y", [("r", "p0")])
    add("PRES.POINTER", "G_PTRMASK", ("p0", "i64"), "%r:_(p0) = G_PTRMASK %x, %y", [("r", "p0")])

    # Ambiguous shapes that MachineVerifier accepts. The inventory says to reject each of them.
    v3, half = "<3 x i32>", "<2 x i16>"
    add("AMB.TYPE_UNCHECKED", "G_BUILD_VECTOR_TRUNC", ("i32",) * 3, f"%r:_({half}) = G_BUILD_VECTOR_TRUNC %x, %y, %z", [("r", half)])
    add("AMB.TYPE_UNCHECKED", "G_CONCAT_VECTORS", (half, half), "%r:_(<4 x i32>) = G_CONCAT_VECTORS %x, %y", [("r", "<4 x i32>")])
    add("AMB.TYPE_UNCHECKED", "G_INSERT_VECTOR_ELT", (v2, "i16"), index + f"%r:_({v2}) = G_INSERT_VECTOR_ELT %x, %y, %k", rv)
    add("AMB.TYPE_UNCHECKED", "G_EXTRACT_VECTOR_ELT", (v2,), index + "%r:_(i16) = G_EXTRACT_VECTOR_ELT %x, %k", [("r", "i16")])
    for name, align in (("npot", 3), ("large", 512)):
        add(f"AMB.ASSERT_ALIGN.{name}", "G_ASSERT_ALIGN", ("i8",), f"%r:_(i8) = G_ASSERT_ALIGN %x, {align}", [("r", "i8")])
        add(f"AMB.ASSERT_ALIGN.{name}", "G_ASSERT_ALIGN-vector", ("<2 x i8>",), f"%r:_(<2 x i8>) = G_ASSERT_ALIGN %x, {align}", [("r", "<2 x i8>")])
    for op in ("MERGE", "UNMERGE"):
        add("AMB.SINGLE_PIECE", f"G_{op}_VALUES", x32, f"%r:_(i32) = G_{op}_VALUES %x", r32)
    add("AMB.SCALAR_BITCONTAINER.vector", "G_EXTRACT", (v2,), "%r:_(i32) = G_EXTRACT %x, 0", r32)
    add("AMB.SCALAR_BITCONTAINER.vector", "G_INSERT", (v2, "i32"), f"%r:_({v2}) = G_INSERT %x, %y, 0", rv)
    for op in REDUCE.split():
        add("AMB.REDUCE_SHAPE", f"G_VECREDUCE_{op}", (v2,), f"%r:_(i16) = G_VECREDUCE_{op} %x", [("r", "i16")])
        add("AMB.REDUCE_SHAPE", f"G_VECREDUCE_{op}-scalar", x32, f"%r:_(i32) = G_VECREDUCE_{op} %x", r32)
    add("AMB.SHUFFLE_NEGATIVE", "G_SHUFFLE_VECTOR", (v2, v2), f"%r:_({v2}) = G_SHUFFLE_VECTOR %x, %y, shufflemask(0, -2)", rv)
    for op in "SHL LSHR ASHR ROTL ROTR USHLSAT SSHLSAT".split():
        add("AMB.LANE_COUNT_UNCHECKED", f"G_{op}", (v2, v3), f"%r:_({v2}) = G_{op} %x, %y", rv)
    for op in ("FSHL", "FSHR"):
        add("AMB.LANE_COUNT_UNCHECKED", f"G_{op}", (v2, v2, v3), f"%r:_({v2}) = G_{op} %x, %y, %z", rv)
    for op in OVERFLOW.split():
        add("AMB.LANE_COUNT_UNCHECKED", f"G_{op}", (v2, v2), f"%r:_({v2}), %s:_(<3 x i1>) = G_{op} %x, %y", [("r", v2), ("s", "<3 x i1>")])
    for op in "CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON".split():
        add("AMB.LANE_COUNT_UNCHECKED", f"G_{op}", (v2,), f"%r:_({v3}) = G_{op} %x", [("r", v3)])
        add("AMB.LANE_COUNT_UNCHECKED", f"G_{op}-scalar", (v2,), f"%r:_(i32) = G_{op} %x", r32)
    add("AMB.NEGATIVE_OFFSET", "G_EXTRACT", x32, "%r:_(i8) = G_EXTRACT %x, -8", [("r", "i8")])
    add("AMB.NEGATIVE_OFFSET", "G_INSERT", ("i32", "i8"), "%r:_(i32) = G_INSERT %x, %y, -8", r32)
    for flag, op in (("nuw", "AND"), ("exact", "ADD"), ("disjoint", "XOR"), ("nneg", "SMAX"), ("samesign", "UMIN")):
        add("AMB.FLAG_ON_OTHER_OPCODE", f"G_{op}-{flag}", xy, f"%r:_(i32) = {flag} G_{op} %x, %y", r32)

    # Deferred forms. Each of them must stay without a verdict.
    order = ":: (load store monotonic (s32), addrspace 1)"
    for op in ATOMICS:
        add("DEF.ATOMIC", f"G_ATOMICRMW_{op}", ("i32", "p1"), f"%r:_(i32) = G_ATOMICRMW_{op} %y(p1), %x {order}", r32, text=None)
    for op in ATOMIC_FP:
        add("DEF.ATOMIC", f"G_ATOMICRMW_{op}", ("f32", "p1"), f"%r:_(f32) = G_ATOMICRMW_{op} %y(p1), %x {order}", rf, text=None)
    both = ":: (load store monotonic monotonic (s32), addrspace 1)"
    add("DEF.ATOMIC", "G_ATOMIC_CMPXCHG", ("i32", "i32", "p1"), f"%r:_(i32) = G_ATOMIC_CMPXCHG %z(p1), %x, %y {both}", r32, text=None)
    add("DEF.ATOMIC", "G_ATOMIC_CMPXCHG_WITH_SUCCESS", ("i32", "i32", "p1"),
        f"%r:_(i32), %s:_(i1) = G_ATOMIC_CMPXCHG_WITH_SUCCESS %z(p1), %x, %y {both}", [("r", "i32"), ("s", "i1")], text=None)
    add("DEF.ATOMIC", "G_FENCE", x32, "G_FENCE 5, 2\n%r:_(i32) = COPY %x", r32, text=None)
    add("DEF.MEMORY", "G_LOAD", ("p1",), "%r:_(i32) = G_LOAD %x(p1) :: (load (s32), addrspace 1)", r32, text=None)
    add("DEF.MEMORY", "G_STORE", ("i32", "p1"), "G_STORE %x(i32), %y(p1) :: (store (s32), addrspace 1)\n%r:_(i32) = COPY %x", r32, text=None)
    # Volatile accesses, and atomic accesses that have an ordinary opcode.
    for note, before, order in (("volatile", "volatile ", ""), ("atomic", "", "monotonic ")):
        for op, size in (("LOAD", 32), ("SEXTLOAD", 8), ("ZEXTLOAD", 8)):
            add("DEF.MEMORY.ordered", f"G_{op}-{note}", ("p1",), f"%r:_(i32) = G_{op} %x(p1) :: ({before}load {order}(s{size}), addrspace 1)",
                r32, text=None)
        add("DEF.MEMORY.ordered", f"G_STORE-{note}", ("i32", "p1"),
            f"G_STORE %x(i32), %y(p1) :: ({before}store {order}(s32), addrspace 1)\n%r:_(i32) = COPY %x", r32, text=None)
    add("DEF.EFFECT", "G_READCYCLECOUNTER", (), "%r:_(i64) = G_READCYCLECOUNTER", [("r", "i64")], text=None)
    for p in [p for p in found.values() if p.form in ("PRES.VECTOR.elementwise", "PRES.VECTOR.multi", "PRES.VECTOR.carry")]:
        put(shaped(p.form, p.name.removeprefix("G_"), 3, 16)._replace(name=f"{p.name}-3x16"))
    return found


UNARY_LANES = "ABS BSWAP BITREVERSE CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON CONSTANT_FOLD_BARRIER FREEZE".split()


def shaped(form, op, n, w):
    """The probe of a vector opcode. `n` lanes of `w` bits are the type of the first vector operand, or of the result if no
    operand is a vector. A cast goes to elements of 2w or w/2 bits. G_CONCAT_VECTORS and the subvectors have 2n lanes on the
    other side. None: the opcode has no such shape."""
    v, t, b = vector(n, w), f"i{w}", vector(n, 1)
    double, half, twice = vector(n, 2 * w), vector(n, w // 2), vector(2 * n, w)
    name = f"G_{op}"

    def one(inputs, args, result=v, before=""):
        return Probe(form, name, inputs, f"{before}%r:_({result}) = {name} {args}", (("r", result),))
    if form in ("PRES.VECTOR.multi", "PRES.VECTOR.carry"):
        carry = form.endswith("carry")
        return Probe(form, name, (v, v, b) if carry else (v, v), f"%r:_({v}), %s:_({b}) = {name} %x, %y" + (", %z" if carry else ""),
                     (("r", v), ("s", b)))
    if form == "PRES.VECTOR.division":
        both = op.endswith("DIVREM")
        # The divisor must be a constant of its type: `i1 3` is no legal text.
        made = f"%k:_({t}) = G_CONSTANT {t} {3 if w > 1 else 'true'}\n%d:_({v}) = G_BUILD_VECTOR " + ", ".join(["%k"] * n) + "\n"
        return Probe(form, name, (v,), f"{made}%r:_({v})" + (f", %s:_({v})" if both else "") + f" = {name} %x, %d",
                     (("r", v), ("s", v)) if both else (("r", v),))
    if op in ("SEXT_INREG", "ASSERT_SEXT", "ASSERT_ZEXT"):
        return one((v,), f"%x, {w // 2}")
    if op == "ASSERT_ALIGN":
        return one((v,), "%x, 2")
    if op == "TRUNC" or op.startswith("TRUNC_"):
        return one((v,), "%x", half) if w > 1 else None
    if op in ("ZEXT", "SEXT", "ANYEXT"):
        return one((v,), "%x", double)
    if op in ("FSHL", "FSHR"):
        return one((v, v, v), "%x, %y, %z")
    if form == "V.ICMP":
        return one((v, v), "intpred(slt), %x, %y", b)
    if form.startswith("V.SELECT"):
        kind = {"lane": b, "lane.wide": double, "whole": "i1", "whole.wide": "i32"}[form.removeprefix("V.SELECT.")]
        return one((v, v, kind), "%z, %x, %y")
    if form.startswith("V.REDUCE"):
        return one((v,), "%x", t if form == "V.REDUCE.same" else f"i{2 * w}")
    if op in ("BUILD_VECTOR", "BUILD_VECTOR_TRUNC"):
        part = t if op == "BUILD_VECTOR" else f"i{2 * w}"
        return Probe(form, name, (), f"%r:_({v}) = {name} " + ", ".join(f"%p{k}" for k in range(n)), (("r", v),),
                     "inputs " + ", ".join(f"%p{k}:_({part})" for k in range(n)))
    if op == "SPLAT_VECTOR":
        return one((t,), "%x")
    if op == "CONCAT_VECTORS":
        return one((v, v), "%x, %y", twice)
    if op == "INSERT_SUBVECTOR":
        return one((twice, v), f"%x, %y, {n}", twice)
    if op == "EXTRACT_SUBVECTOR":
        return one((twice,), f"%x, {n}")
    last = f"%k:_(i32) = G_CONSTANT i32 {n - 1}\n"
    if op == "INSERT_VECTOR_ELT":
        return one((v, t), "%x, %y, %k", before=last)
    if op == "EXTRACT_VECTOR_ELT":
        return one((v,), "%x, %k", t, before=last)
    if op == "SHUFFLE_VECTOR":
        return one((v, v), "%x, %y, shufflemask(" + ", ".join(str(2 * n - 1 - k) for k in range(n)) + ")")
    if op == "BITCAST":
        return one((v,), "%x", f"i{n * w}")
    if op == "UNMERGE_VALUES":
        regroup = form == "V.UNMERGE.regroup"
        if regroup and (n % 2 or n < 4):
            return None
        k, part = (n // 2, f"i{2 * w}") if regroup else (n, t)
        return Probe(form, name, (v,), ", ".join(f"%p{j}:_({part})" for j in range(k)) + f" = {name} %x",
                     tuple((f"p{j}", part) for j in range(k)))
    if op in UNARY_LANES:
        return one((v,), "%x")
    return one((v, v), "%x, %y")


def module(probes, side):
    return fx.module({identifier(k): function(p, side) for k, p in probes.items()}, legalized=False)


def identifier(name):
    return re.sub(r"\W", "_", name)


def reader(probe):
    """What the reader and the program model of the function path say, without Lean: None, or the reason of the refusal."""
    texts = {s: module({"probe": probe}, s) for s in ("before", "after")}
    try:
        graphs = {k: project(texts[s], "probe", k)[2] for k, s in (("old", "before"), ("new", "after"))}
        kinds = sorted({u["kind"] for g in graphs.values() for u in g.doc["unknowns"]})
        effects = sorted({k for g in graphs.values() for i in g.doc["instrs"] for k in (i["effects"] or {}).get("unknowns", [])}
                         | {e["kind"] for g in graphs.values() for i in g.doc["instrs"] for e in (i["effects"] or {}).get("events", [])})
        effects = [k for k in effects if k != "nondeterministic-value"]
        if kinds or effects:
            return ", ".join(kinds + effects)
        region_program.programs({k: g.doc for k, g in graphs.items()})
    except (Unsupported, Invalid, region_program.Unsupported) as error:
        return str(error)
    return None


def rejected(probe):
    """True if the product rejects the complete file and not only the function. Such a probe needs a file of its own."""
    try:
        project(module({"probe": probe}, "before"), "probe", "old")
    except Invalid:
        return True
    except Unsupported:
        pass
    return False


def accepted(texts):
    """The texts that the rewrite reader accepts. Lean checks the types of each graph, in batches. No proof runs."""
    graphs, good = [], set()
    for text in texts:
        try:
            # `mir.read_rewrite` gives each graph to `mir.evaluate`, which starts one process. An answer with a diagnostic is a rejection.
            with patch.object(mir, "evaluate", lambda dag, samples: graphs.append((text, copy.deepcopy(dag)))):
                mir.read_rewrite(text)
            good.add(text)
        except (mir.Unsupported, mir.Invalid):
            pass
    for start in range(0, len(graphs), 200):
        part = graphs[start:start + 200]
        for (text, _), (row,) in zip(part, exchange([("evalBatch", [dict(dag=dag, samples=[])]) for _, dag in part]), strict=True):
            if "diagnostic" in row:
                good.discard(text)
    return good


def folded(rows):
    """{lanes: element widths} as text. Lane counts with the same widths are together: `2 3 4 x 8 16; 8 x 8`."""
    groups = {}
    for n, row in rows.items():
        if row:
            groups.setdefault(" ".join(map(str, row)), []).append(str(n))
    return "; ".join(f"{' '.join(ns)} x {row}" for row, ns in groups.items())


def unfolded(text):
    """The pairs (lanes, element width) of a text of `folded`."""
    parts = [part.partition(" x ") for part in text.split("; ") if part]
    return {(int(n), int(w)) for ns, _, ws in parts for n in ns.split() for w in ws.split()}


# A rewrite cannot have the first form, and the second one has no production path.
UNSHAPED = {"V.PHI", "PRES.VECTOR_COMPRESS.adapter"}


def domains(doc):
    """The types that the two readers accept, in the form of the inventory."""
    widths, texts, shapes = {}, {}, {}
    for form, ops in SCALAR.items():
        header = mir.UNDEFINED + "\n" if form in ("S.UDIV", "S.SDIV", "S.UREM", "S.SREM", "S.UDIVREM", "S.SDIVREM") else ""
        for op in ops.split():
            made = {w: scalar(form, op, w) for w in WIDTHS}
            widths.setdefault(form, {})[f"G_{op}"] = [w for w in WIDTHS if reader(made[w]) is None]
            texts.setdefault(form, {})[f"G_{op}"] = {w: header + rewrite(p) for w, p in made.items()}
    for f in doc["forms"]:
        if f["id"].startswith(("V.", "PRES.VECTOR", "PRES.ASSERT_ALIGN.vector")) and f["id"] not in UNSHAPED:
            for op in f["opcodes"]:
                made = {(n, w): shaped(f["id"], op.removeprefix("G_"), n, w) for n in LANES for w in ELEMENTS}
                shapes.setdefault(f["id"], {})[op] = {k: rewrite(p) for k, p in made.items() if p}
    good = accepted(dict.fromkeys(t for table in (texts, shapes) for row in table.values() for ts in row.values() for t in ts.values()))
    return dict(
        widths=widths,
        rewriteWidths={f: {op: " ".join(str(w) for w in WIDTHS if ts[w] in good) for op, ts in row.items()} for f, row in texts.items()},
        shapes={f: {op: folded({n: [w for w in ELEMENTS if ts.get((n, w)) in good] for n in LANES}) for op, ts in row.items()}
                for f, row in shapes.items()})


def tracked(text):
    """The same function with liveness. Without it MachineVerifier has no live-out sets and reports each G_PHI."""
    assert "tracksRegLiveness: true\n" in text and ("= COPY $" not in text or "    liveins: $" in text), text
    return text


def compiler(llc):
    """The version line and the digest of a compiler."""
    done = subprocess.run([llc, "--version"], capture_output=True, text=True, check=True)
    version = next(x.strip() for x in done.stdout.splitlines() if "LLVM version" in x)
    with open(llc, "rb") as f:
        return dict(version=version, sha256=hashlib.file_digest(f, "sha256").hexdigest())


def verified(llc, probes):
    """The exit code and the errors of `llc -run-pass=none -verify-machineinstrs` for each probe. `disagreements` judges them."""
    with tempfile.TemporaryDirectory() as tmp:
        def one(name, side):
            path = Path(tmp) / f"{identifier(name)}.mir"
            path.write_text(tracked(module({"probe": probes[name]}, side)))
            done = subprocess.run([llc, "-run-pass=none", "-verify-machineinstrs", str(path), "-o", "/dev/null"],
                                  capture_output=True, text=True)
            errors = re.findall(r"^\*\*\* Bad machine code: (.*?) \*\*\*$", done.stderr, re.M)
            errors += ["parser: " + x for x in re.findall(r"error: (.*)$", done.stderr, re.M)]
            return dict(code=done.returncode, errors=sorted(set(errors)), log=done.stderr[-600:].replace(tmp, "TMP") if done.returncode else "")
        def check(name):
            results = {side: one(name, side) for side in SIDES}
            for side, row in results.items():
                if list(disagreements({name: dict(illegal=probes[name].illegal)}, dict(probes={name: row}))):
                    row["log"] = f"{side}: " + row["log"]
                    return row
            return results["before"]

        with ThreadPoolExecutor(8) as pool:
            return dict(compiler=compiler(llc), probes=dict(zip(probes, pool.map(check, probes))))


def disagreements(places, found):
    """Each probe for which the compiler does not agree with `Probe.illegal`, with the kind of the failure."""
    rows = found["probes"]
    want = {k: p["illegal"] for k, p in places.items() if "illegal" in p}
    for k in sorted(want.keys() ^ rows.keys()):
        yield f"verifier {k}: " + ("not measured" if k in want else "no such probe")
    for k in sorted(want.keys() & rows.keys()):
        code, errors = rows[k]["code"], rows[k]["errors"]
        # The verifier ends with exit code 1, or with an abort (-6) in a compiler with assertions. Another signal is a crash.
        if code < 0 and code != -6 or code and not errors:
            yield f"verifier {k}: the tool failed with code {code} and gave no error about the input: {rows[k]['log'][-300:]}"
        elif not code and errors:
            yield f"verifier {k}: the tool accepted the input and gave errors: {errors}"
        elif want[k] and not code:
            yield f"verifier {k}: the form is not legal, and MachineVerifier accepts it. Expected: {want[k]}"
        elif want[k] and errors != [want[k]]:
            yield f"verifier {k}: expected the error {want[k]!r}, got {errors}"
        elif errors and not want[k]:
            yield f"verifier {k}: a legal input is rejected: {errors}"


def make_inputs(out):
    """Write the inputs with jobs.json for tests/verdicts.py, and probes.json: the place of each answer."""
    probes = build()
    out.mkdir(parents=True)
    functions = {k: p for k, p in probes.items() if p.body}
    places, jobs = {k: dict(illegal=p.illegal) if p.body else {} for k, p in probes.items()}, {}
    alone = [k for k, p in functions.items() if rejected(p)]
    rest = [k for k in functions if k not in alone]
    groups = [(f"part{k // FUNCTIONS}", rest[k:k + FUNCTIONS]) for k in range(0, len(rest), FUNCTIONS)] + [(identifier(k), [k]) for k in alone]
    for group, names in groups:
        (out / group).mkdir()
        for side in SIDES:
            (out / group / f"{side}.mir").write_text(module({k: functions[k] for k in names}, side))
        for side, key in (("after", "function"), ("wrong", "mutant")):
            jobs[f"{group}-{side}"] = dict(command=["diff", f"{group}/before.mir", f"{group}/{side}.mir", "--forward"])
            for k in names:
                places[k][key] = [f"{group}-{side}", identifier(k)]
    texts = [(k, t) for k, p in probes.items() if (t := rewrite(p))]
    (out / "rewrites").mkdir()
    for start in range(0, len(texts), REWRITES):
        name, files = f"rewrites{start // REWRITES}", []
        for n, (k, t) in enumerate(texts[start:start + REWRITES]):
            files.append(f"rewrites/{identifier(k)}.mir")
            (out / files[-1]).write_text(t)
            places[k]["rewrite"] = [name, n]
        jobs[name] = dict(command=["verify", *files])
    (out / "probes.json").write_text(json.dumps(places, indent=1) + "\n")
    (out / "jobs.json").write_text(json.dumps(jobs, indent=1) + "\n")
    print(len(probes), "probes,", len(texts), "rewrites,", len(jobs), "commands")


def answers(places, rows):
    """The answer to each probe as text, and each fault. `rows` is verdicts.json of `verdicts.read`."""
    found, wrong, seen = {}, [], set()
    for name, row in rows.items():
        status = row["answer"].get("status")
        # integration/cli.py: a report has exit code 0 if its own status is no rejection.
        want = verdict.EXIT[status] if status in ("INVALID_INPUT", "UNSUPPORTED", "PATCH_CONFLICT") else 0
        if row["code"] != want:
            wrong.append(f"{name}: exit code {row['code']} for the status {status}")
    for probe, place in places.items():
        for key in ("function", "mutant", "rewrite"):
            if key not in place:
                continue
            job, at = place[key]
            table = rows.get(job, {}).get("answer", {}).get("results" if key == "rewrite" else "functions")
            if table is None or (at not in table if isinstance(table, dict) else not at < len(table)):
                wrong.append(f"{probe}: no answer for `{key}`")
                continue
            row = table[at]
            seen.add((job, at))
            if row.get("direction") != "new_refines_old":
                wrong.append(f"{probe}: `{key}` has the direction {row.get('direction')}")
            # The sides of a function probe are equal but for a correct or a wrong mask, so each of these claims is false.
            if (key, row["status"]) in (("function", "REFUTED"), ("function", "REGIONS_REFUTED"), ("mutant", "PROVED"), ("mutant", "REGIONS_PROVED")):
                wrong.append(f"{probe}: a wrong claim, {row['status']} for `{key}`")
            reason = row.get("reason")
            found.setdefault(probe, {})[key] = row["status"] + (f" ({reason})" if reason else "")
    for name, row in rows.items():
        table = row["answer"].get("functions", row["answer"].get("results", ()))
        for at in table if isinstance(table, dict) else range(len(table)):
            if (name, at) not in seen:
                wrong.append(f"{name}: the answer {at} belongs to no probe")
    return found, wrong


def measurement(args):
    """Read the output of the product and of MachineVerifier. Return the answers, the faults and the compiler."""
    places, found = (json.loads(p.read_text()) for p in (args.inputs / "probes.json", args.verifier))
    if verdicts.read(argparse.Namespace(inputs=args.inputs, outputs=args.outputs, out=args.out, only="", replay=True, checkout=fx.ROOT)):
        return {}, ["an output is not complete, or a claim in it has no evidence that strict replay accepted"], found["compiler"]
    result, wrong = answers(places, json.loads((args.out / "verdicts.json").read_text()))
    wrong += disagreements(places, found)
    for k, row in found["probes"].items():
        if row["errors"] and k in result:
            result[k]["verifier"] = "; ".join(row["errors"])
    return result, wrong, found["compiler"]


VECTOR_FIELDS = {"AMB.SCALAR_BITCONTAINER.vector/G_EXTRACT", "AMB.SCALAR_BITCONTAINER.vector/G_INSERT"}


def expected(name, row):
    """Keep the archived measurement and the standalone rewrite answer intact.

    LegalizerHelper.cpp:9986-10110 at the pin selects or replaces lane zero in both
    probes. The function can now prove the independent mask fold and refute its mutant.
    """
    if name in VECTOR_FIELDS and (row["function"], row["mutant"]) == ("UNSUPPORTED (unmodeled-type)", "REGIONS_REFUTED"):
        return dict(row, function="PROVED", mutant="REFUTED")
    return row


def compare(doc, found, *, historical=False):
    """Differences from current expectations, or from the raw archive for the change log."""
    saved = {f"{f['id']}/{name}": row for f in doc["forms"] for name, row in f.get("now", {}).items()}
    if not historical:
        saved = {name: expected(name, row) for name, row in saved.items()}
    for name in sorted(saved.keys() | found.keys()):
        if saved.get(name) != found.get(name):
            yield f"{name}: the inventory has {saved.get(name)}, the measurement has {found.get(name)}"


def compare_domains(doc, found):
    saved = doc["now"]
    for what, table in found.items():
        for form in sorted(saved[what].keys() | table.keys()):
            for op in sorted(saved[what].get(form, {}).keys() | table.get(form, {}).keys()):
                x, y = saved[what].get(form, {}).get(op), table.get(form, {}).get(op)
                if x != y:
                    yield f"{what} {form}/{op}: the inventory has {x}, the reader has {y}"


def record(doc, found, tool):
    """Write a measurement without a fault to the inventory. `measured` and the tables beside it are the baseline F0, which nobody changes."""
    doc["measurement"]["now"] = NOW
    for f in doc["forms"]:
        f.pop("now", None)
        if own := {k.partition("/")[2]: row for k, row in found.items() if k.partition("/")[0] == f["id"]}:
            f["now"] = own
    if lost := {k.partition("/")[0] for k in found} - {f["id"] for f in doc["forms"]}:
        raise SystemExit(f"the inventory has no form {sorted(lost)}")
    doc["now"] = dict(compiler=tool, **domains(doc))
    form_index.write(doc)
    TABLE.write_text(table(doc))


TITLES = {"mandatory": "Mandatory forms: the denominator", "preserved": "Preserved support", "deferred": "Deferred forms",
          "version-inapplicable": "Version-inapplicable forms", "ambiguous": "Ambiguous forms"}


def summary(form, path, when="measured"):
    """The number of probes for each status, for example `4 PROVED, 2 UNSUPPORTED`. A probe of no path has none."""
    found = Counter(row[path].partition(" ")[0] for row in form.get(when, {}).values() if path in row)
    return ", ".join(f"{n} {status}" for status, n in sorted(found.items())) or "-"


def table(doc):
    """The view of the inventory that people read. Nobody edits it."""
    out = ["# F0 forms of Phase 2.7", "",
           "`python3 -B -S tests/form_probes.py table` makes this file from [coverage.json](../phase26/coverage.json), and",
           "[test_forms.py](../../tests/test_forms.py) compares the two. [g0-f0.md](g0-f0.md) explains the classes and the columns.",
           "`F0` is the baseline of the phase, and `F1` is the measurement of stage D. An answer about a probe is no acceptance of a form.", "",
           "| Class | Forms | Opcodes with this first class |", "| --- | --- | --- |"]
    order = list(TITLES)
    first = {}
    for f in doc["forms"]:
        for op in f["opcodes"]:
            first[op] = min(first.get(op, 9), order.index(f["classification"]))
    for k, kind in enumerate(order):
        out.append(f"| {kind} | {sum(f['classification'] == kind for f in doc['forms'])} | {sum(v == k for v in first.values())} |")
    out.append(f"| Total | {len(doc['forms'])} | {len(first)} |")
    for kind, title in TITLES.items():
        forms = [f for f in doc["forms"] if f["classification"] == kind]
        mandatory = kind == "mandatory"
        out += ["", f"## {title}", "", "| Form | Opcodes | " + ("Package | Acceptance" if mandatory else "Reason") + " | Function, F0 | Function, F1 | Rewrite, F0 | Rewrite, F1 |",
                "| --- | --- | --- | --- | --- | --- | --- |" + (" --- |" if mandatory else "")]
        for f in forms:
            ops = " ".join(op.removeprefix("G_") for op in f["opcodes"]) or f["scope"]
            why = f"{f['package']} | {', '.join(f['acceptance'])}" if mandatory else f["reason"].replace("|", "\\|")
            out.append(f"| `{f['id']}` | {ops} | {why} | " + " | ".join(summary(f, path, when) for path in ("function", "rewrite") for when in ("measured", "now")) + " |")
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("inputs").add_argument("inputs", type=Path)
    for name in ("check", "record"):
        p = sub.add_parser(name)
        for x in ("inputs", "outputs", "out"):
            p.add_argument(x, type=Path)
        p.add_argument("--verifier", type=Path, required=True)
        p.add_argument("--inventory", type=Path, default=INVENTORY)
    sub.add_parser("verifier").add_argument("--llc", required=True)
    sub.add_parser("scan").add_argument("--llc", default=fx.LLC)
    for name in ("domains", "table"):
        sub.add_parser(name)
    args = ap.parse_args()
    if args.command == "inputs":
        return make_inputs(args.inputs)
    if args.command in ("check", "record"):
        found, wrong, tool = measurement(args)
        doc = json.loads(args.inventory.read_text())
        if args.command == "record" and not wrong:
            return record(doc, found, tool)
        if tool != (old := doc["measurement"].get("compiler")):
            print(f"note: the compiler is {tool}, and the inventory has {old}. A difference of MachineVerifier can come from the version.")
        wrong += [] if wrong else compare(doc, found)
        print(*wrong, f"{len(found)} probes, {len(wrong)} differences", sep="\n")
        return bool(wrong or not found)
    if args.command in ("domains", "table"):
        doc = json.loads(INVENTORY.read_text())
        if args.command == "table":
            TABLE.write_text(table(doc))
            return
        wrong = list(compare_domains(doc, domains(doc)))
        print(*wrong, f"{len(wrong)} differences", sep="\n")
        return bool(wrong)
    functions = {k: p for k, p in build().items() if p.body}
    if args.command == "verifier":
        print(json.dumps(verified(args.llc, functions), indent=1))
        return
    rows = verified(args.llc, functions)["probes"] if args.llc else {}
    for k, p in functions.items():
        print(k, "|", reader(p), "|", rows.get(k, {}).get("errors"))


if __name__ == "__main__":
    sys.exit(main())
