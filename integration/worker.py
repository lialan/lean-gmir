"""Local data-only transport. Each exchange has one supervised process."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/gmir"
HEADER = dict(protocol=1, llvm="37a1706d0eac1774701a0a44d9fb4fa542f56fde",
              profile="pure-stable-scalar-v1")


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def exchange(requests, timeout=15, binary=BIN):
    require(0 < len(requests) <= 256, "job count")
    data = bytearray()
    for method, items in requests:
        body = canonical(dict(HEADER, method=method, items=items))
        require(len(body) <= 262144, "request size")
        data.extend(struct.pack(">I", len(body)) + body)
    raw = subprocess.run([binary], input=data, stdout=subprocess.PIPE,
                         timeout=timeout, check=True).stdout
    pos = 0
    results = []
    for method, items in requests:
        require(pos + 4 <= len(raw), "missing response")
        n, = struct.unpack_from(">I", raw, pos)
        pos += 4
        require(0 < n <= 4194304 and pos + n <= len(raw), "response size")
        result = json.loads(raw[pos:pos+n], object_pairs_hook=unique)
        pos += n
        if method == "capabilities":
            require(result["profile"] == HEADER["profile"] and
                    result["llvm"] == HEADER["llvm"], "profile")
        else:
            require(type(result) is list and len(result) == len(items), "batch coverage")
        results.append(result)
    require(pos == len(raw), "extra response")
    return results


def call(method, items):
    return exchange([(method, items)])[0]


def toolchain():
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    require("commit 0b77e12952ad39077d80d8bd6b66d601f225c321," in version, "Lean revision")
    return version


def identity():
    files = [*sorted((ROOT / "GMIR").glob("*.lean")), ROOT / "GMIR.lean", ROOT / "Main.lean", ROOT / "AMDGCN.lean",
             ROOT / "lean-toolchain", ROOT / "lakefile.toml", ROOT / "lake-manifest.json",
             ROOT / "tests/Trust.lean", ROOT / "tests/Registry.lean",
             ROOT / "integration/worker.py", ROOT / "integration/catalog.py",
             ROOT / "integration/discover.py", ROOT / "integration/coverage_report.py",
             ROOT / "integration/replay.py", ROOT / "integration/policy.json", BIN]
    return dict(header=HEADER, lean=toolchain(),
                files={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in files})


def checked_registry():
    toolchain()
    # Replay every GMIR module in the kernel. Interpret the registry separately
    # so a compiled worker cannot introduce its own positive statements.
    subprocess.run(["lake", "env", "leanchecker", "GMIR"], cwd=ROOT, check=True, timeout=180)
    report = subprocess.check_output(["lake", "env", "lean", "tests/Trust.lean"],
                                     cwd=ROOT, timeout=90)
    (ROOT / ".build/trust.log").write_bytes(report)
    raw = subprocess.check_output(["lake", "env", "lean", "--run", "tests/Registry.lean"],
                                  cwd=ROOT, timeout=90)
    pairs = [json.loads(line, object_pairs_hook=unique) for line in raw.splitlines()]
    registry = {canonical(c["dag"]): c["lemma"] for c in pairs}
    require(len(registry) == len(pairs) and list(registry) ==
            list(map(canonical, call("capabilities", [])["checked"])), "registry mismatch")
    return registry


def issue(items):
    certs = call("verifyBatch", items)
    for item, c in zip(items, certs, strict=True):
        require(c.get("status") in ("proved", "refuted") and
                canonical(c["dag"]) == canonical(item["dag"]), "inconclusive")
    body = dict(checker=identity(), requests=items, certificates=certs)
    return dict(body=body, sha256=digest(body))


def replay(items, manifest):
    body = manifest["body"]
    certs = body["certificates"]
    expected = dict(checker=identity(), requests=items, certificates=certs)
    require(canonical(manifest) == canonical(dict(body=expected, sha256=digest(expected))),
            "stale or corrupt evidence")
    jobs = [dict(j, certificate=c) for j, c in zip(items, certs, strict=True)]
    replies = call("replay", jobs)
    for c, r in zip(certs, replies, strict=True):
        require(canonical(r) == canonical(dict(status="replay_accepted", checked=c)),
                "replay rejected")
    return certs
