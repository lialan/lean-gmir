"""Build only the three reviewed matcher records, from the pinned consumer tree."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from applications import BASELINE, digest as file_digest
from catalog import CONSUMER, PIN, TOOL, XOR, JOINT, obligations, pinned
from emit import ordinary, joint
from replay import run
from worker import ROOT, HEADER, canonical, digest, load, require

OUT = ROOT / ".build"
SOURCE = OUT / "pilot-src"
BUILD = OUT / "pilot"
BINARY = BUILD / "bin/llc"
MANIFEST = OUT / "pilot.json"
CERTS = OUT / "certificates.json"
DISCOVERY = OUT / "discovery.json"
INC = "include/GISelEGraphSynth/"


def selection(certs):
    rows = []
    for (name, widths, role, dag), c in zip(obligations(), certs[:-4], strict=True):
        if name not in (XOR, JOINT):
            continue
        require(c["status"] == "proved" and canonical(c["dag"]) == canonical(dag),
                "missing pilot replay")
        rows.append([name, widths, role, c])
    require([r[:3] for r in rows] == [[XOR, [[8,w]], k] for w in (8,16,32,64)
            for k in ("dnf","commuted")] + [[JOINT, [[64,64]], "joint"]], "pilot domain")
    profile = pinned(TOOL / "targets/AMDGPU.json")["baseline"]
    require(profile["order"].count(XOR) == 1, "target selection")
    return dict(records=rows, target="amdgcn-amd-amdhsa", cpu="gfx1100",
                revision=profile["revisions"][XOR], stage="pre-legalizer",
                assurance="research fixtures only", consumer=PIN, llvm=HEADER["llvm"])


def files(selected):
    rules, guard = ordinary(selected["records"][:-1])
    joint_rule, descriptor = joint(selected["records"][-1])
    paths = subprocess.check_output(["git","-C",CONSUMER,"ls-tree","-r","--name-only",
                                     PIN,"CMakeLists.txt","lib","include","td"], text=True)
    data = {p:subprocess.check_output(["git","-C",CONSUMER,"show",PIN+":"+p], text=True)
            for p in paths.splitlines()}

    def section(path, start, end):
        s = data[path]
        require(s.count(start) == 1, "ambiguous descriptor")
        i = s.index(start)
        return s[i:s.index(end,i)] + "\n"

    td = "td/GISynthCombines.td"
    pred = INC + "GISynthGeneratedPredicates.inc"
    jt = "td/GISynthJointCombines.td"
    ji = INC + "GISynthJointRules.inc"
    require(rules == section(td, "def "+XOR+" :", "\n\n") and
            guard == section(pred, "inline bool guard_"+XOR+"(", "\n\n") and
            joint_rule == section(jt, "def "+JOINT+" :", "\n\n") and
            descriptor == section(ji, "static const NodeDesc "+JOINT+"_Src", "\n} // end namespace rules"),
            "generated descriptor differs from pinned compiler")
    data[td] = (rules +
                "def gi_synth_combines_aarch64 : GICombineGroup<[]>;\n"
                f"def gi_synth_combines_amdgpu : GICombineGroup<[{XOR}, {XOR}_c1]>;\n")
    data[pred] = guard
    data[jt] = (joint_rule +
                f"def gi_synth_joint_combines : GICombineGroup<[{JOINT}]>;\n")
    data[ji] = ("namespace llvm::gisynth::joint::rules {\n" +
                descriptor +
                "} // namespace llvm::gisynth::joint::rules\n")
    return data


def check_sources(root, data):
    found = {str(p.relative_to(root)):p.read_text() for p in root.rglob("*") if p.is_file()}
    require(canonical(found) == canonical(data), "pilot source mismatch")


def check_selection(selected, records, compiler):
    recovered = []
    for record in records.values():
        require(record["compiler"] == compiler, "stale extractor")
        recovered.extend(map(canonical,record["retained"]))
    expected = [canonical(c["dag"]) for _,_,_,c in selected["records"]]
    require(len(records) == 13 and sorted(recovered) == sorted(expected), "selection mismatch")


def identity(data, selected):
    check_sources(SOURCE, data)
    check_selection(selected, load(DISCOVERY), file_digest(BASELINE))
    llvm = Path(os.environ["LLVM_BUILD_DIR"]).resolve()
    require(HEADER["llvm"] in (llvm/"include/llvm/Support/VCSRevision.h").read_text(), "LLVM pin")
    paths = [BUILD/"build.ninja", BUILD/"CMakeCache.txt", llvm/"bin/llvm-tblgen", BINARY,
             *(BUILD/f"lib/GISynth{k}Combiner.inc" for k in ("AMDGPU","Joint","AArch64"))]
    return dict(selected=selected, discovery=file_digest(DISCOVERY),
                sources=digest(data), evidence=file_digest(CERTS),
                artifacts={str(p):file_digest(p) for p in paths})


def check_build(certs):
    selected = selection(certs)
    expected = identity(files(selected), selected)
    require(canonical(load(MANIFEST)) == canonical(expected), "stale pilot build")
    return digest(expected)


def build():
    from discover import run as discover

    MANIFEST.unlink(missing_ok=True)
    # Re-extract the windows and replay every search result before generation.
    discovery = file_digest(DISCOVERY)
    discover(resume=True)
    require(file_digest(DISCOVERY) == discovery, "discovery changed during replay")
    selected = selection(run(CERTS, False))
    check_selection(selected, load(DISCOVERY), file_digest(BASELINE))
    data = files(selected)
    # Refuse local changes in an existing tree before invoking CMake.
    if SOURCE.exists():
        check_sources(SOURCE, data)
    else:
        with TemporaryDirectory(dir=OUT) as tmp:
            for p, text in data.items():
                path = Path(tmp)/p
                path.parent.mkdir(parents=True,exist_ok=True)
                path.write_text(text)
            Path(tmp).rename(SOURCE)
    llvm = Path(os.environ["LLVM_BUILD_DIR"]).resolve()
    require(HEADER["llvm"] in (llvm/"include/llvm/Support/VCSRevision.h").read_text(), "LLVM pin")
    subprocess.run(["cmake","-G","Ninja","-S",SOURCE,"-B",BUILD,"-DCMAKE_BUILD_TYPE=Release",
                    "-DLLVM_DIR="+str(llvm/"lib/cmake/llvm"),"-DCMAKE_C_COMPILER=clang",
                    "-DCMAKE_CXX_COMPILER=clang++","-DLLVM_USE_LINKER=lld",
                    "-DGISELEGRAPHSYNTH_INCLUDE_TESTS=OFF"], check=True)
    # Never bless a modified binary or TableGen output from an incremental build.
    subprocess.run(["cmake","--build",BUILD,"--clean-first","-j8",
                    "--target","gisel-egraph-synth-llc"], check=True)
    manifest = identity(data,selected)
    require(manifest["discovery"] == discovery, "discovery changed during build")
    MANIFEST.write_bytes(canonical(manifest))


if __name__ == "__main__":
    build()
