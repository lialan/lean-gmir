"""Local data-only transport. Each exchange has one supervised process."""
from contextvars import ContextVar
import hashlib
import sys
import json
import os
from pathlib import Path
import signal
import struct
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
# The Lean libraries under GMIR (lakefile.toml): GMIR imports RegionCore. `leanchecker` rechecks only the
# module prefixes that it gets, so each kernel recheck of the library names each one.
LIBRARIES = ("GMIR", "RegionCore")
# Seconds for that recheck. The time depends on the load of the machine: a shared one can need several minutes.
# A recheck that does not finish raises an error and is never a verdict, so the limit does not change what is accepted.
LIBRARY_LIMIT = 1800
# Last resort for a stalled Lean process. Proof search uses deterministic budgets.
LEAN_GUARD = 3600
# GMIR_WORKER names the executable. `gmir-core` is built without a hardware library.
WORKER = os.environ.get("GMIR_WORKER", "gmir")
if WORKER not in ("gmir", "gmir-core"):
    raise ValueError("GMIR_WORKER")
BIN = ROOT / ".lake/build/bin" / WORKER
FEEDBACK = ROOT / "integration/Feedback.lean"
HEADER = dict(protocol=2, llvm="37a1706d0eac1774701a0a44d9fb4fa542f56fde",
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


def descendants(pid):
    """The processes below `pid`, parents first."""
    listed = subprocess.run(["ps", "-A", "-o", "pid=,ppid="], capture_output=True, text=True, check=True).stdout
    children = {}
    for child, parent in (map(int, line.split()) for line in listed.splitlines()):
        children.setdefault(parent, []).append(child)
    found = [pid]
    for parent in found:
        found += children.get(parent, [])
    return found[1:]


def run_tree(command, *, timeout, input=None, **kw):
    """`subprocess.run` that ends all processes of the command if it does not get their answer.

    `lake env lean` starts `lean` as another process. At the time limit, `subprocess.run` stops only
    `lake`, and `lean` keeps its memory and its processor. The process group stays the one of the caller,
    so an interrupt from the terminal still stops each process.
    """
    if input is not None:
        kw["stdin"] = subprocess.PIPE
    with subprocess.Popen(command, **kw) as process:
        try:
            output, errors = process.communicate(input, timeout=timeout)
        except BaseException:
            try:
                below = descendants(process.pid)
            finally:
                process.kill()
            for pid in below:
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            raise
    return subprocess.CompletedProcess(command, process.returncode, output, errors)


def native_run(*argv, text=None):
    """Send test text on stdin so large fixtures do not consume argv space."""
    binary = ROOT / ".build/mir/gmir-native"
    proc = run_tree([binary, *argv], input=text.encode() if text is not None else None,
                    timeout=10, stdout=subprocess.PIPE)
    proc.check_returncode()
    result = json.loads(proc.stdout)
    if "error" in result:
        raise ValueError(result["error"])
    return result


_source = ContextVar("evaluation_source", default=None)
_encoded = ContextVar("evaluation_encoding", default=None)


def evaluate_for(purpose, inputs, action):
    """Bind one user input, model or decoded witness for this synchronous call."""
    require(_source.get() is None, "nested evaluation")
    frame = sys._getframe(1)
    origin = (Path(frame.f_code.co_filename).resolve(), frame.f_code.co_name)
    here = ROOT / "integration"
    allowed = {
        "user-eval": {(here / "cli.py", "dispatch")},
        "check-model": {(here / "proof.py", "model_witness"), (here / "regions.py", "refute"),
                        (here / "symbolic_program.py", "query"), (here / "symbolic_memory.py", "query")},
        "replay-witness": {(here / "proof.py", "restore"), (here / "region_replay.py", "recorded_refutation")},
    }
    require(origin in allowed.get(purpose, ()), "unbound evaluation source")
    data = canonical(inputs)
    sys.audit("gmir.evaluate", purpose, data)
    from dependencies import ensure_region_core
    ensure_region_core()
    from region_core import execution
    token = _source.set((purpose, data))
    entry = execution._entry.set(data)
    try:
        return action()
    finally:
        execution._entry.reset(entry)
        _source.reset(token)


def current_inputs():
    source = _source.get()
    require(source is not None, "unbound execution")
    return json.loads(source[1])


def require_evaluation():
    require(_source.get() is not None, "unbound execution")


def require_source(inputs):
    source = _source.get()
    require(source is not None and source[1] == canonical(inputs), "wrong evaluation inputs")
    return source[0]


def evaluate_encoded(inputs, rows, action):
    """Only the MIR decoder may project the bound input to scalar worker rows."""
    require_source(inputs)
    require(_encoded.get() is None and Path(sys._getframe(1).f_code.co_filename).resolve() == ROOT / "integration/mir.py",
            "unbound encoding")
    token = _encoded.set(tuple(map(canonical, rows)))
    try:
        return action()
    finally:
        _encoded.reset(token)


def evaluation_purpose(row):
    source = _source.get()
    require(source is not None and canonical(row) in (_encoded.get() or (source[1],)), "unbound evaluation")
    return source[0]


def validate_evaluation(item, reply):
    require(type(reply) is dict, "evaluation response")
    if "diagnostic" in reply:
        require(reply.keys() == {"diagnostic","reason"} and
                reply["diagnostic"] in ("malformed","unsupported") and
                type(reply["reason"]) is str, "evaluation diagnostic")
        return
    dag = item["dag"]
    widths = []
    for (kind,i,j), _ in dag["outputs"]:
        if kind == "n":
            widths.append(dag["nodes"][i][1][j])
        elif kind == "in":
            widths.append(dag["inputs"][i])
        else:
            require(kind == "lit", "unexpected output reference")
            widths.append(i)
    row = reply
    require(type(row) is dict and row.keys() == {"guard","refines","outputs"} and
            type(row["guard"]) is bool and type(row["outputs"]) is list and
            len(row["outputs"]) == len(widths), "evaluation row")
    valid = True
    for pair, width in zip(row["outputs"], widths, strict=True):
        require(type(pair) is list and len(pair) == 2, "evaluation pair")
        for value in pair:
            require(value == "poison" or
                    (type(value) is str and len(value) == (width+3)//4 and
                     all(c in "0123456789abcdef" for c in value) and
                     int(value,16) < 1 << width), "evaluation bits")
        valid &= pair[0] == "poison" or pair[0] == pair[1]
    require(row["refines"] is valid, "inconsistent refinement")


def exchange(requests, timeout=15, binary=BIN):
    require(0 < len(requests) <= 256, "job count")
    data = bytearray()
    for method, items in requests:
        if method == "eval":
            for item in items:
                require(item.get("purpose") == evaluation_purpose(item["inputs"]), "wrong evaluation purpose")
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
            if method == "eval":
                for item, reply in zip(items, result, strict=True):
                    validate_evaluation(item, reply)
        results.append(result)
    require(pos == len(raw), "extra response")
    return results


def call(method, items):
    return exchange([(method, items)])[0]


def toolchain():
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    require(version.startswith("Lean (version 4.37.0, ") and
            ", commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d," in version, "Lean revision")
    return version


def identity():
    files = [*sorted((ROOT / "GMIR").glob("*.lean")), ROOT / "GMIR.lean", ROOT / "Main.lean", ROOT / "AMDGCN.lean",
             ROOT / "lean-toolchain", ROOT / "lakefile.toml", ROOT / "lake-manifest.json",
             ROOT / "tests/Trust.lean", ROOT / "tests/Registry.lean",
             ROOT / "integration/worker.py", ROOT / "integration/catalog.py", ROOT / "integration/statement_nodes.py",
             ROOT / "integration/discover.py", ROOT / "integration/coverage_report.py",
             ROOT / "integration/replay.py", ROOT / "integration/policy.json", FEEDBACK, BIN]
    return dict(header=HEADER, lean=toolchain(),
                files={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in files})


def checked_registry():
    toolchain()
    # Replay every GMIR module and the RegionCore modules that it imports in the kernel. Interpret the
    # registry separately so a compiled worker cannot introduce its own positive statements.
    subprocess.run(["lake", "env", "leanchecker", *LIBRARIES], cwd=ROOT, check=True, timeout=LIBRARY_LIMIT)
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
    certs = [None] * len(items)
    for method in ("verifyBatch", "checkWitness"):
        indices = [i for i, item in enumerate(items) if ("witness" in item) == (method == "checkWitness")]
        if indices:
            for i, reply in zip(indices, call(method, [items[i] for i in indices]), strict=True):
                certs[i] = reply
    for item, c in zip(items, certs, strict=True):
        require(c.get("status") in ("proved", "refuted") and
                canonical(c["dag"]) == canonical(item["dag"]), "inconclusive")
    body = dict(checker=identity(), requests=items, certificates=certs)
    return dict(body=body, sha256=digest(body))


def check_refutations(certs):
    jobs = []
    for cert in certs:
        if cert["status"] == "proved":
            continue
        require(cert["status"] == "refuted", "inconclusive feedback")
        row = cert["observed"]
        validate_evaluation(cert, row)
        failures = [i for i, (s, t) in enumerate(row["outputs"]) if s != "poison" and s != t]
        require(row["guard"] is True and row["refines"] is False and failures, "no failing output")
        jobs.append(dict(dag=cert["dag"], witness=cert["witness"], output=failures[0],
                         outputs=row["outputs"]))
    if not jobs:
        return
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "feedback.json"
        path.write_bytes(canonical(jobs))
        lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                            cwd=ROOT, text=True, timeout=15).strip()
        result = subprocess.run(["lean", FEEDBACK], cwd=ROOT, timeout=90, stdout=subprocess.PIPE,
                                env=dict(os.environ, LEAN_PATH=lean_path, GMIR_JOBS=str(path)))
    if result.returncode == 1 and b"error:" in result.stdout:
        raise ValueError("kernel rejected feedback: " + result.stdout.decode()[-1200:])
    result.check_returncode()
    require(result.stdout.splitlines() == list(map(canonical, jobs)), "wrong feedback replay")


def replay(items, manifest):
    body = manifest["body"]
    certs = body["certificates"]
    expected = dict(checker=identity(), requests=items, certificates=certs)
    require(canonical(manifest) == canonical(dict(body=expected, sha256=digest(expected))),
            "stale or corrupt evidence")
    jobs = [dict(dag=j["dag"], certificate=c) for j, c in zip(items, certs, strict=True)]
    replies = call("replay", jobs)
    for item, c, r in zip(items, certs, replies, strict=True):
        require(canonical(item["dag"]) == canonical(c["dag"]), "wrong replay statement")
        require(canonical(r) == canonical(dict(status="replay_accepted", checked=c)),
                "replay rejected")
    check_refutations(certs)
    for item, cert in zip(items, certs, strict=True):
        require(item.get("witness") == cert.get("witness"), "wrong replay witness")
    return certs
