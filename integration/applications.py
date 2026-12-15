"""Independent whole-body checks for the pinned AMDGPU pilot fixtures only."""
from functools import partial
from hashlib import sha256
import json
from math import isfinite
import os
from pathlib import Path
import re
import subprocess
import time

from worker import load

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".build/mir"
OUT.mkdir(parents=True, exist_ok=True)
LLC = ROOT / ".build/pilot/bin/llc"
BASELINE = ROOT / ".build/plugin/bin/llc"
TEST = ROOT / ".consumer/test"
CASES = ROOT / "tests/mir"
JOINT = TEST / "Joint/joint-rules-measured-amdgpu.mir"
XOR = CASES / "xor.before.mir"
SHARED = CASES / "xor.shared.mir"
SHARING_PROOF = ROOT / "integration/XorSharing.lean"
ORD = TEST / "AMDGPU/synth-combines.mir"
J = "gisynth-joint-combiner"
O = "gisynth-amdgpu-combiner"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def capture(tag, src, passes, prefix=None, binary=LLC, *, check=False):
    triple = "amdgpu11.00" if src == JOINT or src.name.startswith("joint.") else "amdgcn"
    flags = ["-mcpu=gfx1100"]
    if "uaddo" in src.name:
        triple, flags = "amdgpu9.00", ["-gisel-egraph-mode=rewrite"]
    dst = OUT / (tag + ".mir")
    cmd = [binary, "-mtriple=" + triple + "-amd-amdhsa", *flags,
           "-verify-machineinstrs", "-run-pass=" + passes, src, "-o", dst]
    start = time.monotonic()
    if check:
        fresh = subprocess.check_output([*cmd[:-1], "-"], timeout=30)
        require(fresh == dst.read_bytes(), "changed MIR capture " + tag)
    else:
        subprocess.run(cmd, check=True, timeout=30)
    meta = dict(command=list(map(str, cmd)), seconds=time.monotonic() - start,
                binary=digest(binary), source=digest(src), result=digest(dst))
    path = OUT / (tag + ".json")
    if check:
        saved = load(path)
        seconds = saved["seconds"]
        require(type(seconds) is float and isfinite(seconds) and seconds > 0 and
                dict(saved, seconds=meta["seconds"]) == meta,
                "changed capture identity " + tag)
    else:
        path.write_text(json.dumps(meta))
    if prefix:
        fc = Path(os.environ["LLVM_BUILD_DIR"]) / "bin/FileCheck"
        subprocess.run([fc, src, "--check-prefix=" + prefix, "--input-file=" + str(dst)],
                       check=True)
    bodies = re.findall(r"^name: +(\w+)\n.*?^body: +\|\n(.*?)^\.\.\.", dst.read_text(), re.M | re.S)
    require(bodies and len(dict(bodies)) == len(bodies), tag)
    return {k: [s.strip() for s in b.splitlines() if s.strip()] for k, b in bodies}


def joint(before, after, fn):
    mask = "%3, %2" if fn == "commuted" else "%2, %3"
    prefix = ["bb.0:", "liveins: $vgpr0, $vgpr1", "%0:_(i32) = COPY $vgpr0",
              "%1:_(i32) = COPY $vgpr1", "%2:_(i64) = G_MERGE_VALUES %0(i32), %1(i32)",
              "%3:_(i64) = G_CONSTANT i64 15", "%4:_(i64) = G_AND " + mask]

    def observers(replacement):
        first, second = ("%4", replacement) if fn != "swapped_users" else (replacement, "%4")
        return [f"%6:_(i32), %7:_(i32) = G_UNMERGE_VALUES {first}(i64)",
                f"%8:_(i32), %9:_(i32) = G_UNMERGE_VALUES {second}(i64)",
                *[f"$vgpr{i} = COPY %{6+i}(i32)" for i in range(4)],
                "SI_RETURN implicit $vgpr0, implicit $vgpr1, implicit $vgpr2, implicit $vgpr3"]

    old = "%5:_(i64) = " + ("nsw " if fn == "flag" else "") + "G_SUB %2, %4"
    require(before[fn] == prefix + [old] + observers("%5"), fn + " pre-state or observers")
    require(after[fn] == prefix + ["%10:_(i64) = G_XOR %2, %4"] + observers("%10"),
            fn + " operand, frame or outside use")


def carry_returns(original, result):
    inputs = ["bb.0:", "liveins: $vgpr0, $vgpr1", "%a:_(s32) = COPY $vgpr0", "%b:_(s32) = COPY $vgpr1"]
    ret = "SI_RETURN implicit $vgpr0, implicit $vgpr1"
    require(original == [*inputs, "%s:_(s32) = G_ADD %a, %b",
            "%c:_(s1) = G_ICMP intpred(ult), %s(s32), %a", "%z:_(s32) = G_ZEXT %c(s1)",
            "$vgpr0 = COPY %s(s32)", "$vgpr1 = COPY %z(s32)", ret], "wrong carry source")
    require(result == [*inputs, "%5:_(s32), %6:_(s1) = G_UADDO %a, %b",
            "%7:_(s32) = G_ZEXT %6(s1)", "$vgpr0 = COPY %5(s32)",
            "$vgpr1 = COPY %7(s32)", ret], "lost sum or carry")


def shifted_xor(src, result, w, reverse, original=False, shared=False, frozen=False):
    # Match the complete input slice used by GMIR.Pilot.wide or .narrow.
    # In particular, an ANYEXT with another observer cannot use this proof.
    regs = (["$vgpr0_vgpr1", "$vgpr2_vgpr3", "$vgpr4_vgpr5"] if w == 64
            else ["$vgpr0", "$vgpr1", "$vgpr2"])
    expected = ["bb.0:", "liveins: " + ", ".join(regs)]
    width = max(32, w)
    full = [f"%{n}" + ("full" if w < 32 and not original else "") for n in "abc"]
    a, b, c = ["%x", "%b16", "%c16"] if original else ["%a", "%b", "%c"]
    copies = [f"{n}:_(s{width}) = COPY {r}" for n,r in zip(full,regs)]
    if w < 32:
        truncs = [f"{t}:_(s{w}) = G_TRUNC {n}(s32)" for t,n in zip([a,b,c],full)]
        expected.extend(copies + truncs if original else [s for p in zip(copies,truncs) for s in p])
    else:
        expected.extend(copies)
    args = f"%z, {a}" if reverse else f"{a}, %z"
    expected.extend([f"%k:_(s{w}) = G_CONSTANT i{w} {w // 2}",
                     f"%p:_(s{w}) = G_SHL {b}, %k(s{w})",
                     f"%q:_(s{w}) = G_LSHR {c}, %k(s{w})",
                     f"%z:_(s{w}) = G_AND %p, %q",
                     f"%r:_(s{w}) = G_XOR {args}"])
    out = "%r"
    if w < 32:
        out = "%r32" if original else "%res"
        expected.append(f"{out}:_(s32) = G_ANYEXT %r(s{w})")
    ret = f"SI_RETURN implicit {regs[0]}"
    expected.extend([f"{regs[0]} = COPY {out}(s{width})", ret])
    replacement = [*expected[:3], f"{regs[0]} = COPY {full[0]}(s{width})", ret]
    if shared:
        require(w == 32 and not original, "unsupported shared fixture")
        for body, value in [(expected, "%r"), (replacement, "%a")]:
            body[-1:] = [f"$vgpr1 = COPY {value}(s32)", ret + ", implicit $vgpr1"]
            body[:] = [line.replace("(s32)", "(i32)") for line in body]
            if frozen:
                body[2:3] = ["%input:_(i32) = COPY $vgpr0", "%a:_(i32) = G_FREEZE %input"]
                body[-1:] = ["$vgpr2 = COPY %a(i32)", body[-1] + ", implicit $vgpr2"]
    require(w in (8,16,32,64) and src == expected, "wrong XOR source or observer")
    require(result == replacement, "wrong XOR replacement")


def frozen_reads(body):
    # The body check fixes the input, mask and instructions. Follow each
    # physical return through either XOR orientation to its freeze site.
    sites, reads = {}, []
    for line in body:
        if match := re.fullmatch(r"(%\w+):_\(i32\) = G_FREEZE %input", line):
            name = match[1]
            require(name not in sites, "duplicate freeze")
            sites[name] = len(sites)
        elif match := re.fullmatch(r"%r:_\(i32\) = G_XOR (%\w+), (%\w+)", line):
            retained = match[2] if match[1] == "%z" else match[1]
            require(retained in sites and "%z" in match.groups(), "missing frozen operand")
            sites["%r"] = sites[retained]
        elif match := re.fullmatch(r"\$vgpr(\d+) = COPY (%\w+)\(i32\)", line):
            require(match[1] == str(len(reads)) and match[2] in sites, "wrong freeze observer")
            reads.append(sites[match[2]])
    require(len(reads) == 3, "missing freeze observer")
    return reads


def check_sharing(before, after, split):
    source = frozen_reads(before)
    good = list(zip(source, frozen_reads(after), strict=True))
    bad = list(zip(source, frozen_reads(split), strict=True))
    # Only numeric site pairs enter Lean. The rejected edit has passed
    # MachineVerifier and differs solely at the second return.
    env = dict(os.environ, GMIR_XOR_SITES=json.dumps([good, bad]))
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", SHARING_PROOF],
                   cwd=ROOT, env=env, check=True, timeout=30)
    return dict(applied=good, rejected=bad)


def ordinary(before, after):
    require(before.keys() == after.keys() and len(before) == 15, "changed function set")
    for w in (8, 16, 24, 32, 64):
        for kind in ("fwd", "rev", "overlap"):
            fn = f"xor_{w}_{kind}"
            src = before[fn]
            args = "%z, %a" if kind == "rev" else "%a, %z"
            require(f"%r:_(s{w}) = G_XOR {args}" in src, fn)
            if w == 24 or kind == "overlap":
                require(src == after[fn], fn + " unexpected fold")
                continue
            shifted_xor(src, after[fn], w, kind == "rev")


def rejected(check, *args):
    try:
        check(*args)
    except ValueError as err:
        print("rejected", err)
        return
    raise ValueError("accepted corrupted application")


def pilot(check=False):
    run = partial(capture, check=check)
    if not check:
        (OUT / "instances.json").unlink(missing_ok=True)
    pre = "amdgpu-prelegalizer-combiner"
    run("off", ORD, pre, "OFF", BASELINE)
    run("on", ORD, pre + "," + O, "ON", BASELINE)
    run("baseline-joint", JOINT, J, "CHECK", BASELINE)
    fn = "xor_known_zero_s16"
    original = run("original-pre", ORD, pre, "OFF")[fn]
    updated = run("original", ORD, pre + "," + O)[fn]
    shifted_xor(original, updated, 16, False, original=True)
    before = run("joint-pre", JOINT, "none")
    after = run("joint", JOINT, J)
    require(before.keys() == after.keys() and all(before[k] == after[k] for k in before
            if k != "and_sub"), "unexpected joint transformation")
    joint(before, after, "and_sub")
    neg = "and_sub_not_noundef"
    require(before[neg] == after[neg], neg)
    extra = CASES / "joint.before.mir"
    b, a = run("extra-pre", extra, "none"), run("extra", extra, J)
    for fn in ("commuted", "flag", "swapped_users"):
        joint(b, a, fn)
    for fn in ("literal14", "cross", "reversed"):
        require(a[fn] == b[fn], fn)
    rejected(joint, before, {"and_sub": a["swapped_users"]}, "and_sub")
    for old, new in [("G_XOR", "G_OR"), ("%2, %4", "%2, %2"), ("%10(i64)", "%4(i64)")]:
        bad = [s.replace(old, new) for s in after["and_sub"]]
        rejected(joint, before, {"and_sub": bad}, "and_sub")
    bx = run("xor-pre", XOR, "none")
    ax = run("xor", XOR, O)
    ordinary(bx, ax)
    bs = run("shared-pre", SHARED, "none")
    updated = run("shared", SHARED, O)
    functions = {"xor_shared", "xor_shared_rev", "xor_frozen", "xor_frozen_rev"}
    require(bs.keys() == updated.keys() == functions, "shared functions")
    sharing = {}
    for fn in bs:
        rev = fn.endswith("_rev")
        frozen = fn.startswith("xor_frozen")
        validate = partial(shifted_xor, shared=True, frozen=frozen)
        validate(bs[fn], updated[fn], 32, rev)
        bad = list(updated[fn])
        bad[-2] = "$vgpr2 = COPY %input(i32)" if frozen else "$vgpr1 = COPY %b(i32)"
        rejected(validate, bs[fn], bad, 32, rev)
        if frozen:
            # A separate freeze is well-formed but can split the choice.
            split = list(updated[fn])
            split[-3:-2] = ["%other:_(i32) = G_FREEZE %input", "$vgpr1 = COPY %other(i32)"]
            mir = "---\nname: split\ntracksRegLiveness: true\nbody: |\n  " + split[0] + "\n"
            mir += "".join("    " + line + "\n" for line in split[1:]) + "...\n"
            subprocess.run([LLC, "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1100",
                            "-verify-machineinstrs", "-run-pass=machineverifier", "-x", "mir",
                            "-", "-o", "/dev/null"], text=True, input=mir, check=True, timeout=30)
            sharing[fn] = check_sharing(bs[fn], updated[fn], split)
            rejected(validate, bs[fn], split, 32, rev)
    for old, new in [("G_LSHR", "G_ASHR"), ("G_AND", "G_OR"), ("i8 4", "i8 3"),
                     ("G_SHL", "nuw G_SHL"), ("G_TRUNC %afull", "G_TRUNC %bfull")]:
        bad = [s.replace(old, new) for s in bx["xor_8_rev"]]
        rejected(shifted_xor, bad, ax["xor_8_rev"], 8, True)
    rejected(shifted_xor, bx["xor_8_rev"] + ["$vgpr1 = COPY %res(s32)"],
             ax["xor_8_rev"], 8, True)
    for old, new in [("%a(s32)", "%b(s32)"), ("COPY %a", "COPY %z")]:
        bad = dict(ax, xor_32_rev=[s.replace(old,new) for s in ax["xor_32_rev"]])
        rejected(ordinary, bx, bad)
    source = TEST / "AMDGPU/egraph-combiner-uaddo.mir"
    original = run("uaddo-pre", source, "none")["add_cmp_both"]
    u = run("uaddo", source, "gisel-egraph-combiner,machineverifier", "CHECK")["add_cmp_both"]
    carry_returns(original, u)
    for old, new in [("COPY %7", "COPY %5"), ("G_ZEXT", "G_SEXT"), ("COPY %5", "COPY %7")]:
        rejected(carry_returns, original, [s.replace(old, new) for s in u])
    if "MUTANT_DIR" in os.environ:
        for tag in ("plan_op", "plan_output", "wrong_binding", "wrong_commute"):
            binary = Path(os.environ["MUTANT_DIR"]) / tag / "llc"
            if tag == "wrong_commute":
                rejected(ordinary, bx, run(tag, XOR, O, binary=binary))
            else:
                rejected(joint, before, run(tag, JOINT, J, binary=binary), "and_sub")
    return sharing
