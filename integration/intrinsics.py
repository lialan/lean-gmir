"""Check the target-only sampling adapter against LLVM using fixed and random inputs."""
import os
from pathlib import Path
import random
import re
import subprocess

from applications import digest as file_digest
from catalog import bits
from worker import ROOT, HEADER, call, canonical, identity, require

TARGET = "amdgcn-amd-amdhsa"
FLAGS = ["-mtriple=" + TARGET, "-mcpu=gfx1100"]
FP = {16:"half", 32:"float", 64:"double"}


def signatures():
    for w in (32,64):
        for op in ("mul.u24","mul.i24"):
            yield op, w, [32,32], ""
        for op in ("ubfe","sbfe"):
            yield op, w, [w,32,32], f".i{w}"
    for w in FP:
        yield "class", 1, [w,32], f".f{w}"
        yield "frexp.mant", w, [w], f".f{w}"
        yield "frexp.exp", min(w,32), [w], f".i{min(w,32)}.f{w}"
    yield "cvt.off.f32.i4", 32, [32], ""


def known(llc, name, w, samples):
    lines = ["---", "name: f", "tracksRegLiveness: false", "body: |", "  bb.0:"]
    for i,(a,b) in enumerate(samples):
        r = 3*i
        lines += [f"    %{r}:_(i32) = G_CONSTANT i32 {a}",
                  f"    %{r+1}:_(i32) = G_CONSTANT i32 {b}",
                  f"    %{r+2}:_(i{w}) = G_INTRINSIC intrinsic(@{name}), %{r}, %{r+1}"]
    p = subprocess.run([llc,*FLAGS,"-x","mir","-passes=print<gisel-value-tracking>",
                        "-filetype=null","-"], input="\n".join(lines)+"\n...\n",
                       capture_output=True, text=True, check=True, timeout=30)
    masks = dict(re.findall(r"%(\d+):_ KnownBits:([01?]+)", p.stderr))
    return [int(masks[str(3*i+2)],2) for i in range(len(samples))]


def fold(opt, op, name, w, ws, samples):
    rt = FP[w] if op in ("frexp.mant","cvt.off.f32.i4") else f"i{w}"
    types = [f"i{k}" for k in ws]
    if op.startswith("frexp") or op == "class":
        types[0] = FP[ws[0]]
    lines = [f"declare {rt} @{name}({', '.join(types)})"]
    for i,xs in enumerate(samples):
        args = ", ".join(f"{t} {x}" if t.startswith("i") else f"{t} bitcast (i{k} {x} to {t})"
                         for t,k,x in zip(types,ws,xs,strict=True))
        lines += [f"define i{w} @f{i}() {{", f"  %a = call {rt} @{name}({args})"]
        if rt.startswith("i"):
            lines += [f"  ret {rt} %a", "}"]
        else:
            lines += [f"  %b = bitcast {rt} %a to i{w}", f"  ret i{w} %b", "}"]
    out = subprocess.check_output([opt,*FLAGS,"-passes=instcombine","-S","-o","-","-"],
                                  text=True, input="\n".join(lines)+"\n", timeout=30)
    results = dict(re.findall(r"define i\d+ @f(\d+)\(\)[^{]*\{\s+ret i\d+ (-?\d+|true|false)\s+\}", out))
    return [int({"true":"1","false":"0"}.get(v,v)) % (1<<w)
            for i in range(len(samples)) for v in [results[str(i)]]]


def run():
    out = ROOT / ".build/intrinsics.json"
    out.unlink(missing_ok=True)
    llvm = Path(os.environ["LLVM_BUILD_DIR"])
    require(HEADER["llvm"] in (llvm/"include/llvm/Support/VCSRevision.h").read_text(), "LLVM pin")
    llc = ROOT / ".build/plugin/bin/llc"
    opt = llvm / "bin/opt"
    rng = random.Random(17)
    records = []
    require(set(call("capabilities",[])["gfx1100IEEE"]) == {s[0] for s in signatures()}, "operators")
    for op,w,ws,suffix in signatures():
        name = "llvm.amdgcn." + op
        samples = [[rng.getrandbits(k) for k in ws] for _ in range(64)]
        samples += [[v % (1<<k) for k in ws] for v in [0,1,-1,*range(2,16),31,32,63,64]]
        if op.startswith("frexp") or op == "class":
            f = {16:10,32:23,64:52}[ws[0]]
            sign = 1 << (ws[0]-1)
            inf = sign - (1<<f)
            samples += [[s+x] + ([1<<bit] if op == "class" else []) for s in (0,sign)
                        for bit,x in enumerate([0,1,(1<<f)-1,1<<f,inf-1,inf,inf+1,inf+(1<<(f-1))])]
        jobs = [dict(target=TARGET,cpu="gfx1100",mode="ieee-preserve",op=name,width=w,inputs=ws,
                     values=[bits(k,x) for k,x in zip(ws,xs,strict=True)]) for xs in samples]
        refs = (known(llc,name,w,samples) if op.startswith("mul.") else
                fold(opt,op,name+suffix,w,ws,samples))
        for job,ref,reply in zip(jobs,refs,call("evalIntrinsic",jobs),strict=True):
            require(reply["value"] == bits(w,ref), f"{job} got {reply} expected {bits(w,ref)}")
            records.append([job,reply])
    print(len(records), "AMDGPU samples across 8 intrinsics")
    out.write_bytes(canonical(dict(checker=identity(),llc=file_digest(llc),opt=file_digest(opt),
                                   records=records)))


if __name__ == "__main__":
    run()
