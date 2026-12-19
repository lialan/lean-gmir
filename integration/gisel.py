"""Compare GlobalISel snapshots across builds or pass boundaries."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
from urllib.parse import quote

from mir import REGISTER, TYPE, Invalid, Unsupported
from slices import check_p0_layout, check_vector_indices, lower_instructions, memory_change, project
from target import byte_order, subtargets, target_fields
from worker import BIN, require

# Parse lit data, never execute a RUN string. In particular no plugins, response
# files, arbitrary pass pipelines, redirections or output paths from a PR.
OPTIONS = set("""
global-isel global-isel-abort mtriple mcpu mattr target-abi O0 O1 O2 O3
verify-machineinstrs denormal-fp-math denormal-fp-math-f32 frame-pointer
enable-cse-in-ir-translator enable-machine-outliner enable-misched
amdgpu-enable-delay-alu amdgpu-codegenprepare-idiv-expansion
amdgpu-bypass-slow-div amdgpu-codegenprepare-disable-idiv-expansion
amdgpu-codegenprepare-disable-fdiv-expansion amdgpu-enable-vopd
amdgpu-global-isel-new-legality amdgpu-enable-lower-module-lds
amdgpu-codegenprepare-mul24 amdgpu-load-store-vectorizer
amdgpu-lower-module-lds-strategy disable-promote-alloca-to-vector
disable-promote-alloca-to-lds aarch64-neon-syntax aarch64-enable-gisel-sve
lower-interleaved-accesses aarch64-use-featcpa-codegen aarch64-min-jump-table-entries
aarch64-enable-atomic-cfg-tidy aarch64-enable-sink-fold
""".split())


def github(endpoint, raw=False):
    args = ["gh", "api", "--hostname", "github.com"]
    if raw:
        args.extend(["-H", "Accept: application/vnd.github.raw+json"])
    data = subprocess.check_output([*args, "repos/llvm/llvm-project/" + endpoint], timeout=60)
    return data if raw else json.loads(data)


def pr_files(number, report):
    endpoint = "pulls/" + number
    pr = github(endpoint)
    head, base = pr["head"]["sha"], pr["base"]["sha"]
    require(all(re.fullmatch("[a-f0-9]{40}", s) for s in (head, base)), "invalid SHA")
    report.update(pr=int(number), head=head, base=base)
    files = []
    for page in range(1, 1 + (pr["changed_files"] + 99)//100):
        files.extend(github(f"{endpoint}/files?per_page=100&page={page}"))
    again = github(endpoint)
    require(len(files) == pr["changed_files"] and head == again["head"]["sha"]
            and base == again["base"]["sha"], "incomplete or changing PR file list")
    report["passHints"] = pass_hints(item["filename"] for item in files)
    return files


def inputs(sources, report):
    if len(sources) == 1 and re.fullmatch("[1-9][0-9]*", sources[0]):
        files = pr_files(sources[0], report)
        head = report["head"]
        for item in files:
            name = item["filename"]
            if (item["status"] != "removed" and name.startswith("llvm/test/CodeGen/")
                    and name.endswith((".ll", ".mir"))):
                yield name, github(f"contents/{quote(name)}?ref={head}", raw=True)
    else:
        for name in sources:
            require(name.endswith((".ll", ".mir")), "expected PR number or .ll/.mir tests")
            yield name, Path(name).read_bytes()


def runs(text, mir=False, *, filecheck=False):
    commands = "\n".join(re.findall(r"^[ \t]*[;#][ \t]*RUN:[ \t]*(.*)", text, re.M))
    for line in re.sub(r"\\[ \t]*\n", " ", commands).splitlines():
        pattern = r"run-pass(?==|\s)" if mir else r"global-isel(?:=(?:true|1))?(?=\s|$)"
        if mir and filecheck:
            pattern = r"(?:run-pass|passes)(?==|\s)"
        if re.search(r"(?<!\S)--?" + pattern, line):
            yield line.strip()


def options(line, mir=False):
    tokens = shlex.split(line.split("|", 1)[0].replace("<", " < "))
    require(tokens[0] == "llc" and tokens.count("%s") == 1, "expected llc with one %s")
    out = []
    it = iter(tokens[1:])
    for arg in it:
        # Some lit commands merge stderr into the FileCheck stream. Keep
        # diagnostics separate from the MIR we parse.
        if arg in ("<", "%s", "2>&1"):
            continue
        if arg == "-o":
            require(next(it, None) in ("-", "/dev/null"), "unsupported output")
            continue
        match = re.fullmatch(r"--?([\w.-]+)(?:=([\w.,+*-]+))?", arg)
        require(match, "unsupported RUN argument " + arg)
        key, value = match.groups()
        if key in ("stop-before", "stop-after", "simplify-mir"):
            require(not mir, "unexpected cut on MIR input")
            if key != "simplify-mir":
                value = value or next(it, "")
                require((key, value) in {
                    ("stop-after", "ir-translator"), ("stop-before", "legalizer"),
                    ("stop-after", "legalizer"), ("stop-before", "reg-bank-select"),
                    ("stop-before", "amdgpu-reg-bank-select")}, "unsupported pass boundary " + value)
                require(not any(x.startswith("-stop-") for x in out), "multiple pass boundaries")
                out.append(f"-{key}={value}")
            continue
        if key == "run-pass" and mir:
            value = value or next(it, "")
            require(re.fullmatch(r"[\w-]+(?:,[\w-]+)*", value), "invalid pass list")
            out.append("-run-pass=" + value)
            continue
        if mir and key in ("aarch64postlegalizercombiner-only-enable-rule",
                           "amdgpupostlegalizercombiner-only-enable-rule"):
            require(value == "simplify_demanded_bits", "unsupported combiner rule")
            out.append(arg)
            continue
        if key == "pass-remarks-missed" and value == "gisel*":
            out.append(arg)
            continue
        if not mir and key in ("amdgpu-memcpy-loop-unroll", "mem-intrinsic-expand-size"):
            require(value and value.isdecimal(), "expected integer for " + key)
            out.append(arg)
            continue
        require(key in OPTIONS, "unsupported option " + key)
        if value is None and key in ("mtriple", "mcpu", "mattr", "target-abi"):
            value = next(it, "")
            require(re.fullmatch(r"[\w.,+-]+", value), "invalid " + key)
        if key == "global-isel":
            require(value in (None, "true", "1"), "disabled GlobalISel")
        out.append("-" + key + ("=" + value if value else ""))
    if mir:
        require(sum(a.startswith("-run-pass=") for a in out) == 1, "expected one pass list")
    else:
        require(any(x.split("=")[0] == "-global-isel" for x in out), "missing GlobalISel")
    return out


def pass_hints(paths):
    stages = set()
    for path in paths:
        if not path.startswith("llvm/lib/"):
            continue
        name = Path(path).name.lower()
        if "irtranslator" in name:
            stages.add("ir-translator")
        elif "prelegalizer" in name:
            stages.add("legalizer")
        elif "postlegalizer" in name:
            stages.add("post")
        elif "legalizer" in name:
            stages.update(("legalizer", "after-legalizer"))
        elif "combiner" in name:
            stages.update(("legalizer", "post"))
    return sorted(stages)


def cuts(args, text, hints=()):
    for flag in args:
        if flag.startswith("-stop-before="):
            return [flag.split("=")[1]]
        if flag.startswith("-stop-after="):
            return ["ir-translator" if flag.endswith("ir-translator") else "after-legalizer"]
    if passes := [a for a in args if a.startswith("-run-pass=")]:
        return passes
    match = re.search(r'^target triple = "([^"]+)"', text, re.M)
    triple = next((a.split("=")[1] for a in reversed(args) if a.startswith("-mtriple=")),
                  match[1] if match else "")
    bank = "amdgpu-reg-bank-select" if triple.startswith(("amdgcn", "amdgpu")) else "reg-bank-select"
    if hints:
        return [bank if s == "post" else s for s in
                ("ir-translator", "legalizer", "after-legalizer", "post") if s in hints]
    return ["legalizer", bank]


# Legalized, RegBankSelected, Selected in pipeline order.
STAGES = [("false", "false", "false"), ("true", "false", "false"),
          ("true", "true", "false"), ("true", "true", "true")]


def functions(text, cut, *, forward=False, banked=False):
    result = {}
    for doc in re.split(r"^--- *\n", text, flags=re.M)[1:]:
        name = re.search(r"^name: +(.+?) *$", doc, re.M)
        if not name:
            continue
        require(name[1] not in result, "duplicate MachineFunction")
        flags = dict(re.findall(r"^(\w+): +(true|false) *$", doc, re.M))
        body = re.search(r"^body: *\|\n(.*?)^\.\.\.", doc, re.M | re.S)
        lines = [s.strip() for s in body[1].splitlines() if s.strip()] if body else []
        if forward:
            # Only full llc dumps identify both the SSA and selection stages.
            keys = ("legalized", "regBankSelected", "selected")
            stage = tuple(flags.get(k) for k in keys)
            valid = (flags.get("isSSA") == "true" and flags.get("failedISel") == "false"
                     and stage in STAGES)
            if "legalizer" in cut.partition("=")[2].split(","):
                valid = valid and stage[0] == "true"
            if "instruction-select" in cut.partition("=")[2].split(","):
                valid = valid and stage[2] == "true"
            result[name[1]] = (lines, STAGES.index(stage)) if valid and lines else None
        else:
            expected = dict(failedISel="false", selected="false", regBankSelected="false",
                            legalized="false" if cut in ("ir-translator", "legalizer") else "true")
            if cut == "dump" or cut.startswith("-run-pass="):
                # MIR fixtures need not set legalized before invoking a combiner.
                expected.pop("legalized")
                if "legalizer" in cut.partition("=")[2].split(","):
                    expected["legalized"] = "true"
            if banked:
                expected.update(legalized="true", regBankSelected="true")
            valid = all(flags.get(k, "false" if cut == "dump" else None) == v
                        for k, v in expected.items()) and flags.get("isSSA") != "false"
            result[name[1]] = lines if valid and lines else None
    return result


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def compile_side(binary, args, path, cut, dest, *, forward=False, isolated=False):
    stop = []
    if not cut.startswith("-run-pass=") and not any(x.startswith("-stop-") for x in args):
        after = {"ir-translator": "ir-translator", "after-legalizer": "legalizer"}
        stop = ["-stop-after=" + after[cut] if cut in after else "-stop-before=" + cut]
    argv = [str(binary), *args, *stop, "-o", "-", str(path)]
    if isolated:
        from compilers import invocation
        argv = invocation(binary, path, argv[1:-1])
    info = dict(argv=argv, dump=dest.name)
    if forward:
        from region_capture import CaptureLimit, run_llc
        log = dest.with_suffix(".err")
        try:
            code = run_llc(argv, dest, log, cwd=path.parent)
        except CaptureLimit as exc:
            return dict(info, error="timeout" if str(exc) == "wallSeconds" else "limit " + str(exc)), {}
        errors, output = log.read_bytes()[:1 << 16], dest.read_bytes()
        log.unlink()
    else:
        try:
            proc = subprocess.run(argv, capture_output=True, timeout=30, cwd=path.parent)
        except subprocess.TimeoutExpired:
            return dict(info, error="timeout"), {}
        code, errors, output = proc.returncode, proc.stderr, proc.stdout
        dest.write_bytes(output)
    info.update(sha256=sha(dest), exit=code)
    if code or b"not a recognized" in errors:
        return dict(info, error=errors[:1024].decode(errors="replace") or "llc failed"), {}
    text = output.decode()
    info.update(target_fields(text))
    info["littleEndian"] = byte_order(info["layout"])
    if forward:
        info["subtargets"] = subtargets(text)
    return info, functions(text, cut, forward=forward)


def computation(lines, *, fixture=False):
    if not lines or not re.fullmatch(r"bb\.[^:]+:", lines[0]):
        raise Unsupported("expected a single basic block")
    live, code, outputs = {}, [], {}
    # A single-pass MIR fixture can end with explicit output copies.
    # Keep this boundary distinct from a function with a real return.
    output_copy = re.compile(rf"(\$\w+) = COPY ({REGISTER})\({TYPE}\)")
    ret = None if fixture and output_copy.fullmatch(lines[-1]) else lines[-1]
    for line in (lines[1:] if ret is None else lines[1:-1]):
        if line.startswith("liveins:") and not code and not outputs:
            continue
        src = re.fullmatch(rf"({REGISTER}):_\({TYPE}\) = COPY (\$\w+)", line)
        dst = output_copy.fullmatch(line)
        if src and not code and not outputs and src[3] not in live:
            live[src[3]] = (src[1], src[2])
        elif dst and dst[1] not in outputs:
            outputs[dst[1]] = (dst[2], dst[3])
        elif not outputs and re.fullmatch(rf"{REGISTER}:_\({TYPE}\) = COPY {REGISTER}\({TYPE}\)", line):
            code.append(line)
        elif (not outputs and re.fullmatch(r"%.* = (?:[a-z]+ )*G_\w+ .*", line)
              and not re.search(r"::|\$|\b(?:implicit|undef)\b", line)):
            code.append(line)
        else:
            raise Unsupported("unmodeled instruction " + line)
    if not outputs:
        raise Unsupported("missing output copies")
    if ret is not None and (not re.fullmatch(r"(RET_ReallyLR|PseudoRET|RetRA|SI_RETURN)( implicit \$\w+(, implicit \$\w+)*)?", ret)
            or set(re.findall(r"\$\w+", ret)) not in (set(), set(outputs))):
        raise Unsupported("unmodeled return boundary")
    signature = (ret, sorted((p,t) for p,(_,t) in live.items()),
                 sorted((p,t) for p,(_,t) in outputs.items()))
    decl = ", ".join(f"%in{i}:_({t})" for i,(_,t) in enumerate(signature[1]))
    names = {live[p][0]: f"%in{i}" for i,(p,_) in enumerate(signature[1])}
    if len(names) != len(live):
        raise Unsupported("duplicate live-in")
    code.append("ret " + ", ".join(outputs[p][0] for p in sorted(outputs)))
    body = re.sub(REGISTER, lambda m: names.get(m[0], "%v" + m[0][1:]), "\n".join(code))
    return signature, ("inputs " + decl + "\n" if decl else ""), body + "\n"


def verify(directory, text, cache):
    key = hashlib.sha256(text.encode()).hexdigest()
    if key in cache:
        return cache[key]
    path, cert = directory/(key+".mir"), directory/(key+".gmir")
    path.write_text(text)
    item = dict(rewrite=path.name)
    proc = subprocess.run([BIN, "prove", path, "--certificate", cert],
                          capture_output=True, timeout=300)
    if proc.returncode not in (0, 2, 3):
        raise RuntimeError(proc.stderr.decode()[:1024])
    answer = json.loads(proc.stdout)
    record_answer(item, answer, key, cert)
    cache[key] = item
    return item


def record_answer(item, answer, key, cert):
    status = answer["status"]
    item.update(status=status)
    if "strategy" in answer:
        item["strategy"] = answer["strategy"]
    if "assumptions" in answer:
        item["assumptions"] = answer["assumptions"]
    if status in ("PROVED", "REFUTED"):
        require(answer["replay"] == "ACCEPTED" and answer["rewriteSHA256"] == key,
                "certificate replay failed")
        item.update(certificate=cert.name, replay=answer["replay"], axioms=answer["axioms"])
        if model := answer["proof"].get("model"):
            item["proofModel"] = model
    elif "reason" in answer:
        item.update(reason=answer["reason"])
    if status == "REFUTED":
        item["counterexample"] = answer["proof"]
        if "counterexample" in answer:
            item["counterexample"] = dict(answer["proof"], observed=answer["counterexample"])


def compare(left, right, directory, cache, diff_only, layout, *, fixture=False, triple="", forward=False):
    if not left or not right:
        return dict(status="NO_COMPARABLE_GMIR", base=bool(left), head=bool(right))
    if left == right:
        return dict(status="NO_GMIR_CHANGE")
    if diff_only:
        return dict(status="GMIR_CHANGE")
    if change := memory_change(left, right):
        return change
    try:
        from cfg import flatten
        little = byte_order(layout)
        left, before = lower_instructions(left, triple)
        right, after = lower_instructions(right, triple)
        cfg = [any(line.startswith("bb.") for line in side[1:]) for side in (left, right)]
        inputs, src, dst, info = project(flatten(left) if cfg[0] else left,
                                         flatten(right) if cfg[1] else right, fixture, little=little)
        # Split accesses can consume a G_PTR_ADD before the proof sees it.
        if re.search(r"\bp0\b", inputs + src + dst) or any(
                "G_PTR_ADD" in line for line in left + right):
            check_p0_layout(layout)
        if before or after:
            info["expanded"] = dict(triple=triple, base=before, head=after)
        if any(cfg):
            info["controlFlow"] = "acyclic guarded returns"
        if not little and any(op in src + dst for op in ("G_BITCAST", "G_UNMERGE_VALUES")):
            raise Unsupported("unknown or big-endian bitcast")
    except (Unsupported, Invalid) as exc:
        return dict(status="UNSUPPORTED", reason=str(exc))
    if forward and info.get("unchanged") and not (before or after or any(cfg)):
        return dict(status="NO_GMIR_CHANGE", boundary=info)
    if forward:
        result = refinement(directory, cache, inputs + src + "=>\n" + dst)
    else:
        result = directions(directory, cache, inputs, src, dst)
    if any(cfg):
        result["status"] = "CFG_" + result["status"]
    elif info["memory"]:
        result["status"] = "SLICE_" + result["status"]
    return dict(result, boundary=info)


def refinement(directory, cache, rewrite):
    # Live extraction collects all obligations before invoking Lean.
    if cache is None:
        return dict(status="PENDING", obligation=rewrite)
    item = verify(directory, rewrite, cache)
    return dict(status=item["status"], forward=item)


def compare_pass(name, before, after, a, b, directory, cache, diff_only):
    if not before or not after:
        return dict(status="NO_COMPARABLE_GMIR", base=bool(before), head=bool(after))
    left, start = before
    right, end = after
    target = a["subtargets"].get(name)
    little = byte_order(a["layout"])
    if not a["triple"] or little is None or target is None or target != b["subtargets"].get(name):
        return dict(status="UNSUPPORTED", reason="missing target or incompatible subtargets")
    if start > end:
        return dict(status="UNSUPPORTED", reason="reversed pass stages")
    if diff_only or left == right:
        return dict(status="NO_GMIR_CHANGE" if left == right else "GMIR_CHANGE")
    if (start, end) == (2, 3):
        model = "banks aarch64"
    elif end < 2 and any("@llvm.aarch64.neon.st" in line for line in right):
        model = "interleave aarch64"
    elif end < 2:
        return compare(left, right, directory, cache, False, a["layout"], fixture=True,
                       triple=a["triple"], forward=True)
    else:
        return dict(status="UNSUPPORTED", reason="unmodeled register bank or selection stage")
    features = target.get("target-features", "").split(",")
    if (a["triple"].partition("-")[0] != "aarch64" or not little
            or "+neon" not in features or "-neon" in features):
        return dict(status="UNSUPPORTED", reason="expected little-endian AArch64 with explicit NEON")
    if any("SQRDML" in line for line in right) and ("+rdm" not in features or "-rdm" in features):
        return dict(status="UNSUPPORTED", reason="expected explicit RDM")
    if model == "interleave aarch64" and not any(" :: " in line for line in right):
        return dict(status="UNSUPPORTED", reason="missing target store memory operand")
    rewrite = "\n".join([model, *left, "=>", *right, ""])
    return dict(refinement(directory, cache, rewrite), model=model)


def directions(directory, cache, inputs, src, dst):
    forward = verify(directory, inputs + src + "=>\n" + dst, cache)
    reverse = verify(directory, inputs + dst + "=>\n" + src, cache)
    states = {forward["status"], reverse["status"]}
    status = next(x for x in ("REFUTED", "INVALID_INPUT", "UNSUPPORTED", "UNKNOWN", "PROVED")
                  if x in states)
    return dict(status=status, forward=forward, reverse=reverse)


def output_dir(args):
    directory = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix="gmir-"))
    if args.output:
        directory.mkdir(parents=True)
    return directory


def snapshot(path):
    data = path.read_bytes()
    text = data.decode()
    return text, dict(path=str(path.resolve()), sha256=hashlib.sha256(data).hexdigest(),
                      **target_fields(text))


def validate_functions(ir, target, bodies, directory, cache):
    from ir import definitions, fold_insert_extract, reference
    source = definitions(ir)
    results = {}
    for name in sorted(source.keys() | bodies.keys()):
        if name not in source or not bodies.get(name):
            results[name] = dict(status="NO_COMPARABLE_GMIR")
            continue
        try:
            check_vector_indices(bodies[name], target["triple"])
            signature, inputs, actual = computation(fold_insert_extract(bodies[name]))
            expected = reference(source[name], signature, target)
        except (Invalid, Unsupported) as exc:
            results[name] = dict(status="UNSUPPORTED", reason=str(exc))
            continue
        results[name] = dict(directions(directory, cache, inputs, expected, actual),
                             boundary=signature, model="AArch64 integral p0")
    return results


def validate(args):
    ir, source = snapshot(args.ir)
    dump, target = snapshot(args.dump)
    require(all(not source[k] or source[k] == target[k] for k in ("triple", "layout")),
            "incompatible IR and MIR targets")
    directory, cache = output_dir(args), {}
    results = validate_functions(ir, target, functions(dump, "ir-translator"), directory, cache)
    require(results, "expected LLVM IR definitions or machine functions")
    return save(directory, dict(source=source, target=target, functions=results), cache)


def diff(args):
    base, a = snapshot(args.before)
    head, b = snapshot(args.after)
    require((a["triple"], a["layout"]) == (b["triple"], b["layout"]), "incompatible targets")
    left = functions(base, "dump", forward=args.forward)
    right = functions(head, "dump", forward=args.forward)
    if args.forward:
        a["subtargets"], b["subtargets"] = subtargets(base), subtargets(head)
    require(left and right, "expected LLVM YAML MIR dumps")
    directory = output_dir(args)
    cache, results = {}, {}
    report = dict(base=a, head=b, functions=results)
    if args.forward:
        batch = region_batch(directory, args)
        for name in sorted(left.keys() | right.keys()):
            forward_row(batch, name, left.get(name), right.get(name), a, b, (base, head), results,
                        source=args.before.name, diff_only=args.diff_only)
        finish(batch, report, cache)
        report["forwardOnly"] = True
        return save(directory, report, cache)
    for name in sorted(left.keys() | right.keys()):
        results[name] = compare(left.get(name), right.get(name), directory, cache, args.diff_only,
                                a["layout"], fixture=True, triple=a["triple"])
    return save(directory, report, cache)


def legacy_obligation(base, head, name):
    """The rewrite that the older path proves for one function, built again from two raw snapshots."""
    a, b = target_fields(base), target_fields(head)
    a["subtargets"], b["subtargets"] = subtargets(base), subtargets(head)
    left, right = (functions(text, "dump", forward=True).get(name) for text in (base, head))
    return compare_pass(name, left, right, a, b, None, None, False).get("obligation")


def region_batch(directory, args):
    from regions import Batch
    return Batch(directory, args.command, cache=not getattr(args, "no_cache", False))


def forward_row(batch, name, left, right, a, b, texts, results, *, source, diff_only, capture=None,
                comparison="base.after_refines_base.before", limit=None):
    """Queue one function for both paths, or settle it without a proof."""
    from region_capture import document, store, structural_checks
    from regions import only_regions, oversized_pure, pairing
    results[name] = None
    if diff_only or not left or not right:
        results[name] = compare_pass(name, left, right, a, b, batch.directory, None, diff_only)
        return
    legacy = None
    if not (only_regions(left[0]) or only_regions(right[0])):
        if (left[0] != right[0] and left[1] <= right[1] < 2 and
                oversized_pure(left[0], right[0])):
            legacy = dict(status="SKIPPED", reason="oversized pure GMIR")
        else:
            legacy = compare_pass(name, left, right, a, b, batch.directory, None, False)
    if capture is None:
        hashes = [store(batch.directory, t.encode()) for t in texts]
        capture = document(
            pairing=pairing(name, source=source), source="supplied",
            snapshots={k: dict(sha256=h) for k, h in zip(("base.before", "base.after"), hashes)},
            pair=dict(status="not-run", checks={}), structural=structural_checks(*texts, name))
    batch.add(texts, name, capture, comparison, lambda row: results.update({name: row}), legacy, limit)


def finish(batch, report, cache):
    """Prove every queued goal in one batch and add the totals."""
    batch.finish()
    cache.update(batch.answers)
    rows = report["functions"].values() if "functions" in report else [
        fn for run in report["runs"] for fn in run.get("functions", {}).values()]
    report.update(batch.totals(rows))


def save(directory, report, cache):
    counts = dict(Counter(item["status"] for item in report["functions"].values()))
    report.update(counts=counts)
    (directory/"report.json").write_text(json.dumps(report, indent=2) + "\n")
    return dict(output=str(directory), counts=counts, uniqueDirections=len(cache))


def printed(flags):
    """Print the machine code around a pass list in the run that changes it."""
    passes = next(a for a in flags if a.startswith("-run-pass=")).partition("=")[2].split(",")
    names = ",".join(dict.fromkeys(passes))
    return passes, [*flags, "-print-before=" + names, "-print-after=" + names]


def forward_run(batch, run, sides, flags, path, stem, llc, source, diff_only):
    """Check the snapshot pair of each function, then queue it."""
    import region_capture
    from regions import pairing
    passes, argv = printed(flags)
    argv = [str(llc), *argv, "-o", "/dev/null", str(path)]
    log, sink = stem.with_suffix(".log"), stem.with_suffix(".out")
    code = region_capture.run_llc(argv, sink, log, cwd=path.parent)
    sink.unlink()
    text = log.read_text(errors="replace")
    texts = [(batch.directory/run[s]["dump"]).read_text() for s in ("base", "head")]
    hashes = [region_capture.store(batch.directory, t.encode()) for t in (*texts, text)]
    run["log"] = dict(file=log.name, sha256=hashes[2], argv=argv, exit=code)
    names = sorted(sides["base"].keys() | sides["head"].keys())
    good = 0
    for fn in names:
        left, right = sides["base"].get(fn), sides["head"].get(fn)
        check = region_capture.pair_check(*texts, text, fn, passes=passes)
        if code:
            check = dict(status="fail", checks=dict(reason="printing run failed"))
        if left and right and check["status"] == "fail":
            run["functions"][fn] = dict(status="PAIR_UNVERIFIED", reason=check["checks"]["reason"])
            continue
        good += 1
        capture = region_capture.document(
            pairing=dict(pairing(fn, source=source, build=batch.compiler["sha256"], pipeline=run["run"],
                                 passes=",".join(passes), log=hashes[2])),
            source="paired-replay", compiler=batch.compiler, manager="legacy", pair=check,
            argv=[run["base"]["argv"], run["head"]["argv"], argv],
            snapshots={k: dict(sha256=h) for k, h in zip(("base.before", "base.after"), hashes)},
            structural=region_capture.structural_checks(*texts, fn))
        forward_row(batch, fn, left, right, run["base"], run["head"], texts, run["functions"], source=source,
                    diff_only=diff_only, capture=capture)
    if names and not good:
        run.update(status="PAIR_UNVERIFIED", reason=run["functions"][names[0]]["reason"], functions={})


def review(args):
    directory = output_dir(args)
    forward = args.command == "pass"
    builds = (dict(base=args.llc.resolve(), head=args.llc.resolve()) if forward else
              dict(base=args.base_llc.resolve(), head=args.head_llc.resolve()))
    hashes = {path: sha(path) for path in set(builds.values())}
    report = dict(output=str(directory), compilers={k: dict(path=str(p), sha256=hashes[p])
                  for k,p in builds.items()}, tests=[], runs=[])
    if args.command == "verify":
        report["source"] = "base llc vs head llc"
    cache, counts = {}, Counter()
    explicit = getattr(args, "run", None)
    if forward:
        from region_capture import CaptureLimit, check_names, compiler_identity
        batch = region_batch(directory, args)
        batch.compiler = compiler_identity(args.llc.resolve())
    for i,(name,data) in enumerate(inputs(args.sources, report)):
        mir = name.endswith(".mir")
        path = directory/f"test-{i}{Path(name).suffix}"
        path.write_bytes(data)
        text = data.decode()
        report["tests"].append(dict(name=name, file=path.name, sha256=sha(path)))
        commands = [] if forward and not mir else [explicit] if explicit else list(runs(text, mir))
        if forward:
            check_names(text)
        if not commands:
            counts["NO_COMPARABLE_GMIR"] += 1
            reason = "expected a MIR pass test" if forward and not mir else "no RUN"
            report["runs"].append(dict(test=i, status="NO_COMPARABLE_GMIR", reason=reason))
        for line in commands:
            try:
                flags = options(line, mir)
            except ValueError as exc:
                counts["UNSUPPORTED"] += 1
                report["runs"].append(dict(test=i, run=line, status="UNSUPPORTED", reason=str(exc)))
                continue
            for cut in cuts(flags, text, report.get("passHints", ())):
                index = len(report["runs"])
                run = dict(test=i, run=line, cut=cut, functions={})
                report["runs"].append(run)
                sides = {}
                for side, binary in builds.items():
                    stage = "-run-pass=none" if forward and side == "base" else cut
                    argv = [stage if flag == cut else flag for flag in flags]
                    run[side], sides[side] = compile_side(
                        binary, argv, path, stage, directory/f"{index}-{side}.mir", forward=forward)
                if cut == "ir-translator" and sides["head"] and not args.diff_only:
                    _, target = snapshot(directory/run["head"]["dump"])
                    _, source = snapshot(path)
                    if all(not source[k] or source[k] == target[k] for k in ("triple", "layout")):
                        run["validation"] = validate_functions(text, target, sides["head"], directory, cache)
                    else:
                        run["validationError"] = "incompatible IR and MIR targets"
                if any("error" in run[k] for k in builds):
                    run["status"] = "COMPILATION_FAILURE"
                elif any(run["base"][k] != run["head"][k] for k in ("triple", "layout")):
                    run.update(status="UNSUPPORTED", reason="incompatible compiler targets")
                elif not any(sides.values()):
                    run["status"] = "NO_COMPARABLE_GMIR"
                elif forward:
                    try:
                        forward_run(batch, run, sides, flags, path, directory/str(index), args.llc.resolve(),
                                    name, args.diff_only)
                    except CaptureLimit as exc:
                        run.update(status="CAPTURE_LIMIT", reason=str(exc), functions={})
                    if "status" not in run:
                        continue
                else:
                    for fn in sorted(sides["base"].keys() | sides["head"].keys()):
                        left, right = sides["base"].get(fn), sides["head"].get(fn)
                        item = compare(left, right, directory, cache, args.diff_only, run["head"]["layout"],
                                       fixture=mir, triple=run["head"]["triple"])
                        run["functions"][fn] = item
                        counts[item["status"]] += 1
                    continue
                counts[run["status"]] += 1
    if forward:
        finish(batch, report, cache)
        counts.update(fn["status"] for run in report["runs"] for fn in run.get("functions", {}).values())
    if not counts:
        counts["NO_COMPARABLE_GMIR"] += 1
    validation = Counter(item["status"] for run in report["runs"]
                         for item in run.get("validation", {}).values())
    if forward:
        report["forwardOnly"] = True
    report.update(counts=dict(counts), validationCounts=dict(validation))
    (directory/"report.json").write_text(json.dumps(report, indent=2) + "\n")
    return dict(output=str(directory), counts=dict(counts), validationCounts=dict(validation),
                uniqueDirections=len(cache))
