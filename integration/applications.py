"""Independent whole-body checks for the pinned AMDGPU pilot fixtures only."""
from functools import partial
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".build/mir"
OUT.mkdir(parents=True, exist_ok=True)
LLC = ROOT / ".build/pilot/bin/llc"
BASELINE = ROOT / ".build/plugin/bin/llc"
TEST = ROOT / ".consumer/test"
CASES = ROOT / "tests/mir"
JOINT = TEST / "Joint/joint-rules-measured-amdgpu.mir"
XOR = CASES / "xor.before.mir"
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
        saved = json.loads(path.read_text())
        require(saved["seconds"] > 0 and dict(saved, seconds=meta["seconds"]) == meta,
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
    expected = list(before[fn])
    old = "%5:_(i64) = " + ("nsw " if fn == "flag" else "") + "G_SUB %2, %4"
    require(expected.count(old) == 1 and "%3:_(i64) = G_CONSTANT i64 15" in expected
            and sum(s.startswith("bb.") for s in expected) == 1
            and sum("G_UNMERGE_VALUES" in s for s in expected) == 2
            and sum("%5" in s for s in expected) == 2, fn + " pre-state")
    require(expected[4:7] == ["%2:_(i64) = G_MERGE_VALUES %0(i32), %1(i32)",
            "%3:_(i64) = G_CONSTANT i64 15", "%4:_(i64) = G_AND " +
            ("%3, %2" if fn == "commuted" else "%2, %3")], fn + " inputs")
    require(len(expected) == 15 and expected[7] == old, fn + " extra observer")
    expected[expected.index(old)] = "%10:_(i64) = G_XOR %2, %4"
    expected = [s.replace("G_UNMERGE_VALUES %5(", "G_UNMERGE_VALUES %10(") for s in expected]
    require(expected == after[fn], fn + " operand, frame or outside use")


def ordinary(before, after):
    for w in (8, 16, 24, 32, 64):
        for kind in ("fwd", "rev", "overlap"):
            fn = f"xor_{w}_{kind}"
            src = before[fn]
            args = "%z, %a" if kind == "rev" else "%a, %z"
            require(f"%r:_(s{w}) = G_XOR {args}" in src, fn)
            if w == 24 or kind == "overlap":
                require(src == after[fn], fn + " unexpected fold")
                continue
            require(f"%k:_(s{w}) = G_CONSTANT i{w} {w // 2}" in src, fn)
            a, ty = ("%afull", 32) if w < 32 else ("%a", w)
            dst = src[-2].split()[0]
            require(after[fn] == [*src[:3], f"{dst} = COPY {a}(s{ty})", src[-1]],
                    fn + " wrong replacement")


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
    require(original[-4:-2] == ["%r:_(s16) = G_XOR %x, %z", "%r32:_(s32) = G_ANYEXT %r(s16)"]
            and updated == [*original[:3], "$vgpr0 = COPY %a(s32)", original[-1]], fn)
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
    for old, new in [("%a(s32)", "%b(s32)"), ("COPY %a", "COPY %z")]:
        bad = dict(ax, xor_32_rev=[s.replace(old,new) for s in ax["xor_32_rev"]])
        rejected(ordinary, bx, bad)
    source = TEST / "AMDGPU/egraph-combiner-uaddo.mir"
    original = run("uaddo-pre", source, "none")["add_cmp_both"]
    u = run("uaddo", source, "gisel-egraph-combiner,machineverifier", "CHECK")["add_cmp_both"]
    require(original[4:-1] == ["%s:_(s32) = G_ADD %a, %b",
            "%c:_(s1) = G_ICMP intpred(ult), %s(s32), %a", "%z:_(s32) = G_ZEXT %c(s1)",
            "$vgpr0 = COPY %s(s32)", "$vgpr1 = COPY %z(s32)"], "wrong carry source")
    expected = [*original[:4], "%5:_(s32), %6:_(s1) = G_UADDO %a, %b",
                "%7:_(s32) = G_ZEXT %6(s1)", "$vgpr0 = COPY %5(s32)",
                "$vgpr1 = COPY %7(s32)", original[-1]]
    require(u == expected, "lost sum or carry")
    if "MUTANT_DIR" in os.environ:
        for tag in ("plan_op", "plan_output", "wrong_binding", "wrong_commute"):
            binary = Path(os.environ["MUTANT_DIR"]) / tag / "llc"
            if tag == "wrong_commute":
                rejected(ordinary, bx, run(tag, XOR, O, binary=binary))
            else:
                rejected(joint, before, run(tag, JOINT, J, binary=binary), "and_sub")
