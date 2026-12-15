"""Check the six IRTranslator address calculations from LLVM PR 249683."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from gisel import computation, functions, verify
from worker import require

# Inputs are numbered in physical register order. The i32 index arrives in
# the low half of each i64 lane. The struct has size 20 and field offset 4.
PTR = "<vscale x 2 x p0>"
I64 = "<vscale x 2 x i64>"
BASE = [("$x0", "p0"), ("$z0", I64)]
VECTORS = [("$z0", PTR), ("$z1", I64)]
REFERENCES = {
    "scalar_base_vec_idx": (BASE, f"""%b:_({PTR}) = G_SPLAT_VECTOR %in0
%k:_({I64}) = G_SPLAT_VECTOR i64 4
%o:_({I64}) = nuw nsw G_MUL %in1, %k
%r:_({PTR}) = nuw nusw inbounds G_PTR_ADD %b, %o"""),
    "vec_base_vec_idx_stride_1": (VECTORS, f"""%b:_({I64}) = G_PTRTOINT %in0
%a:_({I64}) = G_ADD %b, %in1
%r:_({PTR}) = G_INTTOPTR %a"""),
    "vec_base_narrow_vec_idx": (VECTORS, f"""%i:_(<vscale x 2 x i32>) = G_TRUNC %in1
%j:_({I64}) = G_SEXT %i
%k:_({I64}) = G_SPLAT_VECTOR i64 4
%o:_({I64}) = G_MUL %j, %k
%b:_({I64}) = G_PTRTOINT %in0
%a:_({I64}) = G_ADD %b, %o
%r:_({PTR}) = G_INTTOPTR %a"""),
    "vec_base_scalar_idx": ([("$x0", "i64"), ("$z0", PTR)], f"""%o:_(i64) = G_MUL %in0, i64 4
%d:_({I64}) = G_SPLAT_VECTOR %o
%r:_({PTR}) = G_PTR_ADD %in1, %d"""),
    "vec_base_const_idx": ([("$z0", PTR)], f"""%o:_(i64) = G_MUL i64 3, i64 4
%d:_({I64}) = G_SPLAT_VECTOR %o
%r:_({PTR}) = G_PTR_ADD %in0, %d"""),
    "struct_prefix": (BASE, f"""%k:_({I64}) = G_SPLAT_VECTOR i64 4
%o:_({I64}) = G_MUL %in1, %k
%c:_({I64}) = G_SPLAT_VECTOR i64 24
%d:_({I64}) = G_ADD %c, %o
%b:_({PTR}) = G_SPLAT_VECTOR %in0
%r:_({PTR}) = G_PTR_ADD %b, %d"""),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dump", type=Path)
    parser.add_argument("output", type=Path, help="new directory for rewrites and certificates")
    args = parser.parse_args()
    data = args.dump.read_bytes()
    require(b'  target triple = "aarch64"' in data.splitlines(), "expected -mtriple=aarch64")
    bodies = functions(data.decode(), "ir-translator")
    require(bodies.keys() == REFERENCES.keys(), "expected all six PR test functions")
    args.output.mkdir(parents=True)
    results, cache = {}, {}
    for name, (live, ref) in REFERENCES.items():
        signature, inputs, actual = computation(bodies[name])
        require(signature == ("RET_ReallyLR implicit $z0", live, [("$z0", PTR)]),
                "unexpected register boundary for " + name)
        expected = ref + "\nret %r\n"
        results[name] = {
            "forward": verify(args.output, inputs + expected + "=>\n" + actual, cache),
            "reverse": verify(args.output, inputs + actual + "=>\n" + expected, cache),
        }
        print(name, *(item["status"] for item in results[name].values()), flush=True)
    report = dict(dumpSHA256=hashlib.sha256(data).hexdigest(), functions=results)
    (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return int(any(item["status"] != "PROVED" for pair in results.values() for item in pair.values()))


if __name__ == "__main__":
    sys.exit(main())
