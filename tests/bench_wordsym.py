"""Freeze byte-identical WordSym inputs and measure matching builds."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

EX = Path(__file__).resolve().parents[1] / "examples"


def cases():
    for name in ("wordsym-pair", "unknown", "weak", "commute", "reassociate",
                 "knownbits", "drop-nuw", "add-nuw", "wordsym-defined",
                 "wordsym-refine", "wordsym-guard"):
        yield name, (EX / (name + ".mir")).read_text()
    yield "inconclusive", """inputs %x:_(i8)
%a:_(i8) = G_LSHR %x, i8 1
%b:_(i8) = G_AND %a, %x
%c:_(i8) = G_XOR %b, %x
%d:_(i8) = G_AND %c, i8 8
%e:_(i16) = G_ZEXT %d
%f:_(i16) = G_SHL %e, i16 1
ret %f
=>
ret i16 0
"""
    yield "unknown-defined", (EX / "unknown.mir").read_text().replace(
        "\n", "\npre %x defined\n", 1)
    yield "different-poison", """inputs %x:_(i13), %y:_(i13)
%a:_(i13) = G_XOR %x, %x
ret %a
=>
%b:_(i13) = G_XOR %y, %y
ret %b
"""
    r = (EX / "wordsym-refine.mir").read_text()
    inputs, rest = r.split("\n", 1)
    lhs, rhs = rest.split("=>")
    yield "reverse", f"{inputs}\n{rhs.strip()}\n=>\n{lhs.strip()}\n"
    yield "wrong-output", r.replace("%g:_(i13) = G_SUB %u, %v", "%g:_(i13) = G_SUB %v, %u")
    yield "swapped", r.replace("ret %y, %h", "ret %h, %y")
    for op in ("AND", "MUL"):
        for side, args in (("left", "i13 0, %x"), ("right", "%x, i13 0")):
            yield f"zero-{op.lower()}-{side}", r.replace("G_XOR %x, %x", f"G_{op} {args}")
    for w in (32, 64):
        yield f"triple-{w}", (r.replace("i13", f"i{w}").replace("G_MUL", "G_OR")
                              .replace("ret %b, %e", "ret %b, %e, %c")
                              .replace("ret %y, %h", "ret %y, %h, %f"))
    g = (EX / "wordsym-guard.mir").read_text()
    for w in (8, 32, 64):
        yield f"guard-{w}", g.replace("i13", f"i{w}")
    yield "missing", g.replace("pre masks(%x, %y, false)\n", "")
    yield "polarity", g.replace("false", "true")
    yield "wrong-input", g.replace("masks(%x, %y", "masks(%x, %z")
    yield "conjunction", g.replace("pre masks", "pre %v defined\npre masks")
    two = g.replace("G_SUB %u, %v", "G_ADD %u, %v", 1).replace("G_SUB %u, %v", "G_OR %u, %v")
    yield "two-guards", two.replace("pre masks", "pre masks(%u, %v, false)\npre masks")
    yield "missing-second", two
    for name, op, extra in (("defined", "G_XOR %x, %x", ""),
                            ("known", "G_AND %x, i13 15", "pre %x knownbits ?????????0000\n")):
        case = r.replace("G_XOR %x, %x", op).replace(
            "\n", "\npre %x defined\n" + extra, 1)
        head, rest = case.split("%a:", 1)
        lhs, rhs = ("%a:" + rest).split("=>")
        reverse = f"{head}{rhs.strip()}\n=>\n{lhs.strip()}\n"
        yield f"guard-{name}", reverse
        yield f"missing-{name}", reverse.replace("pre %x defined\n", "")


def freeze(directory):
    directory.mkdir()
    for name, text in cases():
        (directory / (name + ".mir")).write_text(text)


def timed(*args):
    start = time.perf_counter()
    result = subprocess.check_output(["gmir", *args], timeout=300)
    return json.loads(result), time.perf_counter() - start


def measure(path):
    with tempfile.TemporaryDirectory() as tmp:
        cert = Path(tmp) / "result.gmir"
        result, prove = timed("prove", path, "--certificate", cert)
        replay = None
        if result["status"] == "UNKNOWN":
            assert not cert.exists()
        else:
            again, replay = timed("replay", cert, "--rewrite", path)
            assert again["replay"] == result["replay"] == "ACCEPTED"
            assert again["status"] == result["status"]
        return dict(name=path.stem, status=result["status"], prove=prove, replay=replay,
                    sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def measure_all(directory):
    paths = sorted(directory.glob("*.mir"))
    with ThreadPoolExecutor(max_workers=4) as pool:
        for iteration in range(6):
            for row in pool.map(measure, paths):
                print(json.dumps(dict(iteration=iteration, **row)), flush=True)


def profile(directory):
    # Profile the current checkout even when the benchmark lives in another tree.
    import cProfile
    sys.path.insert(0, str(Path.cwd() / "integration"))
    import proof
    for path in sorted(directory.glob("wordsym-*.mir")):
        text = path.read_text()
        with cProfile.Profile() as profiler:
            (_, package), = proof.prove_many([(text, *proof.read_rewrite(text))])
        stats = {entry.code: entry for entry in profiler.getstats()}
        row = dict(name=path.stem, status=package["body"]["status"] if package else "UNKNOWN")
        for fn in (proof.search, proof.specialize, proof.call, proof.check_sources):
            entry = stats.get(fn.__code__)
            row[fn.__name__] = dict(count=entry.callcount, seconds=entry.totaltime) if entry else None
        print(json.dumps(row), flush=True)


def report(directory):
    seen = set()
    for row in json.loads((directory / "report.json").read_bytes())["results"]:
        path = Path(row["file"])
        raw = path.read_bytes()
        key = hashlib.sha256(raw).hexdigest()
        assert (directory / row["rewrite"]).read_bytes() == raw
        if key in seen:
            continue
        seen.add(key)
        proof, size = None, 0
        if "certificate" in row:
            cert = (directory / row["certificate"]).read_bytes()
            body = json.loads(cert)["body"]
            assert body["rewrite"].encode() == raw and body["status"] == row["status"]
            assert row["replay"] == "ACCEPTED"
            tag = body["proof"]
            proof = "witness" if "witness" in tag else tag.get("wordSym") or next(iter(tag))
            size = len(cert)
        else:
            assert row["status"] == "UNKNOWN"
        print(json.dumps(dict(name=path.stem, sha256=key, status=row["status"],
                              proof=proof, replay=row.get("replay"), bytes=size,
                              reason=None if proof else row.get("reason", "no successful candidate"))))


if __name__ == "__main__":
    action, path = sys.argv[1:]
    {"freeze": freeze, "measure": measure_all, "report": report, "profile": profile}[action](Path(path))
