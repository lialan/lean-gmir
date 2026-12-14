"""Independent whole-body checks for the pinned AMDGPU pilot fixtures only."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".build/mir"
OUT.mkdir(exist_ok=True)
LLC = ROOT / ".build/plugin/bin/llc"
TEST = ROOT / ".consumer/test"
CASES = ROOT / "tests/mir"
FC = Path(os.environ["LLVM_BUILD_DIR"]) / "bin/FileCheck"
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


def run(tag, src, passes, prefix=None, binary=LLC):
    triple = "amdgpu11.00" if src == JOINT or src.name.startswith("joint.") else "amdgcn"
    flags = ["-mcpu=gfx1100"]
    if "uaddo" in src.name:
        triple, flags = "amdgpu9.00", ["-gisel-egraph-mode=rewrite"]
    dst = OUT / (tag + ".mir")
    cmd = [binary, "-mtriple=" + triple + "-amd-amdhsa", *flags,
           "-verify-machineinstrs", "-run-pass=" + passes, src, "-o", dst]
    start = time.monotonic()
    subprocess.run(cmd, check=True, timeout=30)
    meta = dict(command=list(map(str, cmd)), seconds=time.monotonic() - start,
                binary=digest(binary), source=digest(src), result=digest(dst))
    (OUT / (tag + ".json")).write_text(json.dumps(meta))
    if prefix:
        subprocess.run([FC, src, "--check-prefix=" + prefix, "--input-file=" + str(dst)],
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


if __name__ == "__main__":
    pre = "amdgpu-prelegalizer-combiner"
    run("off", ORD, pre, "OFF")
    run("on", ORD, pre + "," + O, "ON")
    before = run("joint-pre", JOINT, "none")
    after = run("joint", JOINT, J, "CHECK")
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
    ordinary(bx, run("xor", XOR, O))
    u = run("uaddo", TEST / "AMDGPU/egraph-combiner-uaddo.mir",
            "gisel-egraph-combiner,machineverifier", "CHECK")["add_cmp_both"]
    require(u[-5:-1] == ["%5:_(s32), %6:_(s1) = G_UADDO %a, %b", "%7:_(s32) = G_ZEXT %6(s1)",
                         "$vgpr0 = COPY %5(s32)", "$vgpr1 = COPY %7(s32)"], "lost sum or carry")
    if "MUTANT_DIR" in os.environ:
        for tag in ("plan_op", "plan_output", "wrong_binding", "wrong_commute"):
            binary = Path(os.environ["MUTANT_DIR"]) / tag / "llc"
            if tag == "wrong_commute":
                rejected(ordinary, bx, run(tag, XOR, O, binary=binary))
            else:
                rejected(joint, before, run(tag, JOINT, J, binary=binary), "and_sub")
    print("MIR pilot passed")
