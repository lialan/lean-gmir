"""Build small YAML MIR snapshots for the region tests."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

if __package__:  # loaded as tests.region_fixtures
    from .library_isolation import COMMAND_LIMIT, real_library_check, real_library_checks  # noqa: F401 (used as fx.<name>)
else:
    from library_isolation import COMMAND_LIMIT, real_library_check, real_library_checks  # noqa: F401 (used as fx.<name>)

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/gmir"
# The compiler for the tests that run one. A check script sets LLC, because llc is often not on PATH.
LLC = os.environ.get("LLC") or shutil.which("llc")

BIG_ENDIAN = "the data layout of the file contradicts the target triple amdgcn-amd-amdhsa: the byte order"
LAYOUT = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"


REGISTER = re.compile(r"\$([a-z]+\d+(?:_[a-z]+\d+)*)\b")


def uses(line):
    """(registers that the line reads, registers that it writes), one name for each part of a tuple."""
    left, equal, code = line.partition(" = ")
    if line.startswith(("liveins:", "successors:", ";")):
        return [], []
    # The registers that a call or a return defines are no inputs.
    read = re.sub(r"\b(?:implicit-def|def)(?: dead)? \$\w+", "", code if equal else line)
    # A half such as $vgpr0_lo16 needs the complete register.
    return ([f"${x}" for name in REGISTER.findall(text) for x in name.split("_") if x not in ("lo16", "hi16")] for text in (read, left if equal else ""))


def live_ins(lines):
    """The registers that each block of a function needs from its predecessors or from the caller: label -> list."""
    blocks, order = {}, []
    for s in (x.strip() for x in lines):
        if m := re.match(r"(bb\.\d+)[^:]*:$", s):
            order.append(m[1])
            blocks[m[1]] = []
        else:
            blocks[order[-1]].append(s)
    reads, writes, after = {}, {}, {}
    for k, name in enumerate(order):
        found, done = {}, set()
        for s in blocks[name]:
            read, written = uses(s)
            found.update(dict.fromkeys(x for x in read if x not in done))
            done.update(written)
        reads[name], writes[name] = found, done
        code = [s for s in blocks[name] if not s.startswith(("liveins:", "successors:", ";"))]
        after[name] = [x for s in blocks[name] if s.startswith(("successors:", "G_BR")) for x in re.findall(r"%(bb\.\d+)", s)]
        if not (code and code[-1].startswith(("G_BR ", "S_ENDPGM", "SI_RETURN"))) and k + 1 < len(order):
            after[name].append(order[k + 1])
    while True:
        size = sum(map(len, reads.values()))
        for name in reversed(order):
            for x in after[name]:
                reads[name].update(dict.fromkeys(r for r in reads.get(x, ()) if r not in writes[name]))
        if sum(map(len, reads.values())) == size:
            return {name: list(x) for name, x in reads.items()}


def read_first(lines):
    """The registers that a function reads before it writes them on some path."""
    return next(iter(live_ins(lines if lines[0].strip().startswith("bb.") else ["bb.0:", *lines]).values()))


def with_inputs(lines):
    """Complete each block's live-ins, preserving explicit registers and their order."""
    lines, lists, out = [s.strip() for s in lines], live_ins(lines), []
    starts = [k for k, s in enumerate(lines) if s.startswith("bb.")]
    for a, b in zip(starts, [*starts[1:], len(lines)]):
        head, own = lines[a], lines[a + 1:b]
        used = lists[re.match(r"bb\.\d+", head)[0]]
        declared = next((k for k, s in enumerate(own) if s.startswith("liveins:")), None)
        if declared is not None:
            present = {"$" + r for name in REGISTER.findall(own[declared]) for r in name.split("_")}
            missing = [r for r in used if r not in present]
            if missing:
                own[declared] += (", " if present else " ") + ", ".join(missing)
        elif used:
            own.insert(int(bool(own) and own[0].startswith("successors:")), "liveins: " + ", ".join(used))
        out += [head, *own]
    return out


def module(functions, *, cpu="gfx1250", features="+wavefrontsize32", triple="amdgcn-amd-amdhsa", banked=False,
           legalized=False, inputs=True):
    """`functions` maps a name to body lines. The printed form equals llc.

    `legalized` says that the snapshot comes from after the legalizer, so AMDGPU has each operation in its legal form. The
    tables have narrow additions and integer divisions, which the legalizer does not keep, so the default is a snapshot before it.
    The entry block declares each physical register that the function reads. `inputs=False` leaves this list out: such a
    text is no legal MIR, and only a test of the reader uses it.
    """
    ir = "".join(f"  define void @{n}() #0 {{\n    unreachable\n  }}\n" for n in functions)
    text = (f'--- |\n  target datalayout = "{LAYOUT}"\n  target triple = "{triple}"\n{ir}'
            f'  attributes #0 = {{ "target-cpu"="{cpu}" "target-features"="{features}" }}\n...\n')
    for name, lines in functions.items():
        lines = lines.strip("\n").splitlines() if isinstance(lines, str) else lines
        if not lines[0].lstrip().startswith("bb."):
            lines = ["bb.0:", *lines]
        if inputs:
            lines = with_inputs(lines)
        body = "".join(("  " if s.lstrip().startswith("bb.") else "    ") + s.strip() + "\n" for s in lines)
        text += (f"---\nname:            {name}\nlegalized:       {str(legalized).lower()}\nregBankSelected: {str(banked).lower()}\n"
                 f"selected:        false\nfailedISel:      false\nisSSA:           true\n{'tracksRegLiveness: true' + chr(10) if inputs else ''}"
                 f"body:             |\n{body}...\n")
    return text


ENTRY = re.compile(r"^    liveins: (.*)\n", re.M)
LISTED = re.compile(r"^liveins:\n((?:  - \{.*\}\n)+)", re.M)


def same_inputs(old, new):
    """The two texts of a comparison, where each function has one list of live-in registers for both sides.

    A pass can delete the COPY of an argument without a use, and the entry block keeps the register in its list. The
    amdgpu-prelegalizer-combiner does this. So a side that does not read a register of the other side also declares it."""
    halves = [re.split(r"(?m)^(?=---\nname:)", text) for text in (old, new)]
    for k, parts in enumerate(zip(*halves, strict=True)):
        if not k:
            continue
        entries = [part.partition("\n  bb.1")[0] for part in parts]
        used = list(dict.fromkeys(r for entry in entries for found in ENTRY.findall(entry) for r in found.split(", ")))
        rows = list(dict.fromkeys(r for part in parts for found in LISTED.findall(part) for r in found.splitlines(True)))
        for side, (part, entry) in enumerate(zip(parts, entries, strict=True)):
            if rows:
                part = LISTED.sub("", part).replace("\nbody:", "\nliveins:\n" + "".join(rows) + "body:", 1)
            if used:
                line = f"    liveins: {', '.join(used)}\n"
                if ENTRY.search(entry):
                    part = ENTRY.sub(lambda _: line, part, count=1)
                else:
                    part = re.sub(r"(?m)(^  bb\.0.*:\n(?:    successors: .*\n)?)", lambda m: m[1] + line, part, count=1)
            halves[side][k] = part
    return tuple("".join(parts) for parts in halves)


def block(text, outputs="", entry=2, ty="i32"):
    """One block: entry copies to %x and %y, the code, then output copies."""
    names = "xyzwuv" if entry <= 6 else [f"x{k}" for k in range(entry)]
    lines = [f"%{names[k]}:_({ty}) = COPY $vgpr{k}" for k in range(entry)]
    lines += [s.strip() for s in text.strip("\n").splitlines() if s.strip()]
    lines += [f"$vgpr{k} = COPY {v}({ty})" for k, v in enumerate(outputs.split())]
    return number(lines)


def number(lines, ty="i32"):
    """Turn `%a = G_X %b, 3` shorthand to numbered typed MIR."""
    out, ids, consts = [], {}, {}

    def name(x):
        return ids.setdefault(x, f"%{len(ids)}")
    for s in lines:
        m = re.match(r"(%\w+)(:\w+\([^)]*\))? = (.*)$", s)
        if m and not s.startswith("$"):
            typ = m[2] or f":_({ty})"
            rest = m[3]
            for lit in re.findall(r"(?<=[ ,])#-?\d+", " " + rest):
                key = lit
                if key not in consts:
                    consts[key] = f"%const{len(consts)}"
                    out.append(f"{name(consts[key])}:_({ty}) = G_CONSTANT {ty} {lit[1:]}")
                rest = re.sub(re.escape(lit) + r"(?!\d)", consts[key], rest)
            rest = re.sub(r"%(?!bb\b)\w+", lambda k: name(k[0]), rest)
            out.append(f"{name(m[1])}{typ} = {rest}")
        else:
            out.append(re.sub(r"%(?!bb\b)\w+", lambda k: name(k[0]), s))
    return out


def renumber(text, rename):
    """Apply a register renaming to every body and register list."""
    return re.sub(r"%(\d+)\b", lambda m: f"%{rename(int(m[1]))}", text)


def permutation(text, *, reverse=True):
    ids = sorted({int(x) for x in re.findall(r"%(\d+)\b", text)})
    to = reversed(ids) if reverse else ids[1:] + ids[:1]
    return dict(zip(ids, to)).__getitem__


MASK = "%a = G_AND {x}, #255\n%b = G_AND %a, #15\n%c = G_ADD %b, #0\n"


def pairs():
    """Fixture name to (old body, new body). Names follow the plan."""
    p = {}

    def add(name, old, new, out="%r", new_out=None, entry=2, **kw):
        p[name] = block(old, out, entry, **kw), block(new, new_out or out, entry, **kw)
    add("two_independent", """%a = G_AND %x, #255\n%b = G_AND %a, #15\n%c = G_ADD %b, #0\n%r = G_XOR %c, %x
        %d = G_AND %y, #255\n%e = G_AND %d, #15\n%f = G_ADD %e, #0\n%s = G_XOR %f, %y""",
        """%b = G_AND %x, #15\n%r = G_XOR %b, %x\n%e = G_AND %y, #15\n%s = G_XOR %e, %y""", "%r %s")
    add("two_sequential", """%a = G_AND %x, #255\n%b = G_AND %a, #15\n%c = G_ADD %b, #0\n%m = G_XOR %c, %y
        %d = G_AND %m, #255\n%e = G_AND %d, #15\n%f = G_ADD %e, #0\n%r = G_XOR %f, %y""",
        """%b = G_AND %x, #15\n%m = G_XOR %b, %y\n%e = G_AND %m, #15\n%r = G_XOR %e, %y""")
    add("two_adjacent", """%a = G_AND %x, #255\n%b = G_AND %a, #15\n%c = G_ADD %b, #0\n%r = G_XOR %c, %y""",
        """%b = G_AND %x, #15\n%r = G_XOR %b, %y""")
    args = " ".join(f"%x{k}" for k in range(17)).split()
    total = "%s0 = G_ADD %x0, %x1\n" + "\n".join(f"%s{k} = G_ADD %s{k-1}, %x{k+1}" for k in range(1, 16))
    back = "%t0 = G_ADD %x16, %x15\n" + "\n".join(f"%t{k} = G_ADD %t{k-1}, %x{15-k}" for k in range(1, 16))
    add("seventeen_live_ins", total, back, "%s15", "%t15", entry=len(args))
    two = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %y\n%s = G_XOR %a, %y"
    add("two_consumers_wrong", two, "%a = G_AND %x, #15\n%r = G_XOR %a, %y\n%s = G_XOR %a, %y", "%r %s")
    add("two_consumers_ok", two,
        "%b = G_AND %x, #15\n%a = G_AND %x, #255\n%r = G_XOR %b, %y\n%s = G_XOR %a, %y", "%r %s")
    add("add_nuw", "%a = G_ADD %x, #1\n%r = G_XOR %a, %y", "%a = nuw G_ADD %x, #1\n%r = G_XOR %a, %y")
    add("drop_nuw", "%a = nuw G_ADD %x, #1\n%r = G_XOR %a, %y", "%a = G_ADD %x, #1\n%r = G_XOR %a, %y")
    # The function model states `samesign` since Phase 2.7.
    less = "%c:_(i1) = {}G_ICMP intpred(ult), %x(i32), %y\n%a = G_ZEXT %c(i1)\n%r = G_XOR %a, %y"
    add("add_samesign", less.format(""), less.format("samesign "))
    add("drop_samesign", less.format("samesign "), less.format(""))
    add("dup_input", "%a = G_ADD %x, %x\n%r = G_XOR %a, %y", "%a = G_SHL %x, #1\n%r = G_XOR %a, %y")
    swap = "%t = G_ADD %x, #0\n%a = G_AND %t, #255\n%b = G_AND %t, #15\n%r = G_SUB %b, %a"
    add("swapped_outputs_same", swap, "%a = G_AND %x, #255\n%b = G_AND %x, #15\n%r = G_SUB %b, %a")
    add("swapped_outputs_crossed", swap, "%a = G_AND %x, #255\n%b = G_AND %x, #15\n%r = G_SUB %a, %b")
    halves = "%a:_(i16), %b:_(i16) = G_UNMERGE_VALUES %x(i32)\n%r = G_ZEXT {}(i16)"
    add("multi_result_wrong_slot", halves.format("%a"), halves.format("%b"))
    add("same_name_different_source", "%a = G_SUB %x, %y\n%r = G_XOR %a, %y", "%r = G_XOR #0, %y")
    add("suffix_mask", "%a = G_AND %x, #255\n%r = G_AND %a, #15", "%a = G_AND %x, #15\n%r = G_AND %a, #15")
    add("and_zero_forward", "%a = G_AND %x, #0\n%r = G_XOR %a, %y", "%r = G_XOR #0, %y")
    poison = "%p = nsw G_ADD %x, #1\n"
    add("and_zero_exchanged", poison + "%r = G_XOR #0, %y", poison + "%a = G_AND %p, #0\n%r = G_XOR %a, %y")
    for count in (48, 70):
        steps = ["%n0 = G_ADD %x, #1"] + [f"%n{k} = G_ADD %n{k-1}, #1" for k in range(1, count)]
        add(f"changed_{count}", "\n".join(steps) + f"\n%r = G_XOR %n{count-1}, %y",
            f"%n = G_ADD %x, #{count}\n%r = G_XOR %n, %y")
    return p


DIAMOND = """bb.0:
successors: %bb.1, %bb.2
%0:_(i32) = COPY $vgpr0
%1:_(i32) = COPY $vgpr1
%2:_(i32) = G_CONSTANT i32 0
%9:_(i32) = G_CONSTANT i32 255
%10:_(i32) = G_CONSTANT i32 15
%3:_(i1) = G_ICMP intpred(ult), %0(i32), %1
G_BRCOND %3(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.3
%4:_(i32) = G_AND %0, %9
%5:_(i32) = G_AND %4, %10
G_BR %bb.3
bb.2:
successors: %bb.3
%6:_(i32) = G_XOR %1, %0
G_BR %bb.3
bb.3:
%7:_(i32) = G_PHI %5(i32), %bb.1, %6(i32), %bb.2
$vgpr0 = COPY %7(i32)
S_ENDPGM 0, implicit $vgpr0"""

IRREDUCIBLE = """bb.0:
successors: %bb.1, %bb.2
%0:_(i32) = COPY $vgpr0
%1:_(i32) = G_CONSTANT i32 0
%2:_(i1) = G_ICMP intpred(eq), %0(i32), %1
G_BRCOND %2(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.2
%3:_(i32) = G_ADD %0, %1
G_BR %bb.2
bb.2:
successors: %bb.1, %bb.3
%4:_(i1) = G_ICMP intpred(ne), %0(i32), %1
G_BRCOND %4(i1), %bb.3
G_BR %bb.1
bb.3:
$vgpr0 = COPY %0(i32)
S_ENDPGM 0, implicit $vgpr0"""


def special():
    """Pairs with control flow or effects outside the straight pure profile."""
    old, new = (block(code, "%r") for code in (MASK.format(x="%x") + "%r = G_XOR %c, %y",
                                               "%c = G_AND %x, #15\n%r = G_XOR %c, %y"))
    p = {}

    def extra(name, line, right=True):
        # The added line sits before the output copy of one side or of both.
        a, b = list(old), list(new)
        b.insert(-1, line.replace("%v", b[2].partition(":")[0]))
        if right:
            a.insert(-1, line.replace("%v", a[2].partition(":")[0]))
        p[name] = a, b
    extra("extra_store", "G_STORE %0(i32), %50(p1) :: (store (i32), addrspace 1)", False)
    for side in p["extra_store"]:
        side.insert(0, "%50:_(p1) = COPY $vgpr2_vgpr3")
    extra("volatile_op", "%51:_(i32) = G_LOAD %50(p1) :: (volatile load (i32), addrspace 1)", False)
    extra("volatile_same", "%51:_(i32) = G_LOAD %50(p1) :: (volatile load (i32), addrspace 1)")
    for side in (*p["volatile_op"], *p["volatile_same"]):
        side.insert(0, "%50:_(p1) = COPY $vgpr2_vgpr3")
    extra("unknown_implicit_write", "INLINEASM &nop, 1, implicit-def $vgpr5")
    choice = "%a = G_AND %x, #255\n%b = G_AND {}, #15\n%u = G_IMPLICIT_DEF\n%r = G_XOR %b, %u"
    p["nondeterministic_value"] = (block(choice.format("%a"), "%r"),
                                   block(choice.format("%x").partition("\n")[2], "%r"))
    p["irreducible_loop"] = (IRREDUCIBLE, IRREDUCIBLE.replace("%3:_(i32) = G_ADD %0, %1", "%3:_(i32) = COPY %0(i32)"))
    p["diamond"] = (DIAMOND, DIAMOND.replace("%4:_(i32) = G_AND %0, %9\n", "").replace("G_AND %4, %10", "G_AND %0, %10"))
    join = DIAMOND.replace("%5(i32), %bb.1, %6(i32), %bb.2", "%0(i32), %bb.1, %1(i32), %bb.2")
    p["diamond_swapped"] = (join, join.replace("%0(i32), %bb.1, %1(i32), %bb.2", "%1(i32), %bb.1, %0(i32), %bb.2"))
    p["no_observation"] = (["S_ENDPGM 0"], ["%0:_(i32) = COPY $vgpr0", "S_ENDPGM 0"])
    body = block("%a = G_ADD %x, #0", "", 1)
    p["virtual_output"] = ([*body, "S_ENDPGM 0, implicit " + body[-1].partition(":")[0]],
                           ["%0:_(i32) = COPY $vgpr0", "S_ENDPGM 0, implicit %0"])
    short = [("%a = G_AND {}, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %y", 1), ("%b = G_AND {}, #15\n%r = G_XOR %b, %y", 0)]
    p["chain_i16"] = tuple(number([s.replace("i32", "i16") for s in (
        "%x:_(i32) = COPY $vgpr0_lo16", "%y:_(i32) = COPY $vgpr1_lo16",
        *code.format("%x").splitlines(), "$vgpr0_lo16 = COPY %r(i32)")], "i16") for code, _ in short)
    return p


FROZEN = ROOT / "tests/gmir/fixtures/24.0.0git"
PASS = "amdgpu-postlegalizer-combiner"
# The commit of LLVM that the model states.
PIN = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"


def offline(directory, sides, *, patch=None, untrusted=(), occurrence=0, head=None, name=PASS, compiler=None, argv=()):
    """Write a saved directory: the files, their digests and the record Capture/v1 that `gmir offline` reads. The record decides
    nothing: the driver compares the snapshots with the log.

    `sides` maps base or patched to raw texts. `compiler` replaces the identity of the frozen llc: it is a statement of the test, no
    compiler wrote the texts. `untrusted` are the paths of a patch that changed the compiler or the capture, so the capture has no trust.
    `argv` has the recorded compiler commands.
    """
    directory.mkdir(parents=True)
    snapshots = {f"{side}.{kind}": dict(missing="not captured") for side in ("base", "patched") for kind in ("before", "after")}
    logs = {}
    for side, texts in sides.items():
        for kind, text in texts.items():
            file = f"{side}.{kind}" + (".mir" if kind != "log" else "")
            if text is None:
                snapshots[f"{side}.{kind}"] = dict(missing="compilation failed")
                continue
            (directory / file).write_text(text)
            entry = dict(file=file, sha256=hashlib.sha256(text.encode()).hexdigest())
            if kind == "log":
                logs[side] = entry
            else:
                snapshots[f"{side}.{kind}"] = entry
    identity = json.loads((FROZEN / "identity.json").read_text())["llc"]
    pairing = dict(build=None, input=directory.name, pipeline=None, passName=None, occurrence=occurrence, function=None, log=None,
                   head=head, logFiles=logs, **{"pass": name})
    capture = dict(
        schema="Capture/v1", revision=1, pairing=pairing, source="paired-replay" if logs else "supplied", argv=list(argv),
        captureCompiler=compiler or identity, modelPin=PIN, passManager="legacy", snapshots=snapshots,
        pairCheck=dict(status="not-run", checks={}), structuralChecks={}, changedList=[],
        limits=dict(wallSeconds=30, addressSpaceBytes=32 << 30, outputBytes=512 << 20, testFiles=256, functions=4096),
        trust=dict(capture="pr-modified-format-or-opcodes", paths=list(untrusted)) if untrusted else dict(capture="local-files"))
    (directory / "capture.json").write_text(json.dumps(capture))
    if patch is not None:
        (directory / "patch.diff").write_text(patch)
    return directory


def saved(name):
    """Texts of one frozen capture."""
    return {k: (FROZEN / name / f).read_text() for k, f in
            (("before", "before.mir"), ("after", "after.mir"), ("log", "pass.log"))}


def lean(path):
    """Run one test file against the built library, with bounded error output."""
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                         env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
    if run.returncode:
        raise AssertionError(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
    return run.stdout
