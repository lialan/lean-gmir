"""Compare GlobalISel snapshots across builds or pass boundaries."""
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import quote

from mir import REGISTER, TYPE, Invalid, Unsupported, read_rewrite
from slices import check_p0_layout, check_vector_indices, is_amdgpu, lower_instructions, memory_change, project
from mir_documents import mir_documents, yaml_scalar as yaml_scalar
from target import byte_order, same_target, subtargets, target_fields, yaml_breaks
from worker import BIN as BIN, ROOT, require, run_tree
from verdict import summary


def github(endpoint, raw=False):
    args = ["gh", "api", "--hostname", "github.com"]
    if raw:
        args.extend(["-H", "Accept: application/vnd.github.raw+json"])
    data = subprocess.check_output([*args, "repos/llvm/llvm-project/" + endpoint], timeout=60)
    return data if raw else json.loads(data)


def revision(data, key):
    node = data.get(key) if isinstance(data, dict) else None
    sha = node.get("sha") if isinstance(node, dict) else None
    require(isinstance(sha, str) and re.fullmatch("[a-f0-9]{40}", sha), "invalid SHA for " + key)
    return sha


def pr_header(data):
    head, base = revision(data, "head"), revision(data, "base")
    count = data.get("changed_files")
    require(type(count) is int and count >= 0, "invalid changed_files")
    return head, base, count


def pr_path(name):
    require(isinstance(name, str) and "\0" not in name and
            all(part not in ("", ".", "..") for part in name.split("/")), "invalid PR filename")
    name.encode("utf-8")
    return name


def dependencies_in_body(data, number):
    """Informational only. Never select a compiler revision from PR prose."""
    body = data.get("body")
    require(body is None or isinstance(body, str), "invalid PR body")
    found = {}
    fence = ""
    project = r"llvm/llvm-project"
    url = rf"https://github\.com/{project}/pull/([1-9][0-9]{{0,18}})/?(?:[?#][^\s,)>]*)?"
    reference = re.compile(
        rf"(?:\[[^\]\n]*\]\({url}\)|<{url}>|{url}|(?:{project})?#([1-9][0-9]{{0,18}}))"
        r"(?=$|[\s,;:!)]|\.(?=\s|$))", re.I)
    comment = False
    for line in (body or "").splitlines():
        if comment:
            if "-->" in line:
                comment = False
            continue
        if fence:
            if line.strip().startswith(fence) and not line.strip().strip(fence[0]):
                fence = ""
            continue
        if mark := re.match(r"^ {0,3}(\x60{3,}|~{3,})", line):
            fence = mark[1]
            continue
        if line.lstrip().startswith("<!--"):
            comment = "-->" not in line
            continue
        start = re.match(r"^ {0,3}(?:[-*+]\s+)?depends(?:\s+on\b:?|-on:)\s+", line, re.I)
        if not start:
            continue
        pos = start.end()
        while match := reference.match(line, pos):
            dependency = next(group for group in match.groups() if group)
            if dependency != number:
                found[int(dependency)] = None
            sep = re.match(r"\s*(?:,\s*(?:and\s+)?|and\s+)", line[match.end():], re.I)
            if not sep:
                break
            pos = match.end() + sep.end()
    return list(found)


def pr_files(number, report):
    endpoint = "pulls/" + number
    header = github(endpoint)
    head, base, count = pr_header(header)
    for field in ("mergeCommit", "baseRef", "declaredDependencies"):
        report.pop(field, None)
    report.update(pr=int(number), head=head, base=base)
    files, paths, sources = [], set(), set()
    for page in range(1, 1 + (count + 99)//100):
        entries = github(f"{endpoint}/files?per_page=100&page={page}")
        require(isinstance(entries, list), "invalid PR file page")
        require(len(entries) == min(100, count - (page - 1)*100), "incomplete or changing PR file page")
        for entry in entries:
            require(isinstance(entry, dict) and entry.get("status") in
                    ("added", "modified", "removed", "renamed", "copied", "changed", "unchanged"),
                    "invalid PR file entry")
            name = pr_path(entry.get("filename"))
            require(name not in paths, "duplicate PR filename " + name)
            paths.add(name)
            if entry["status"] == "renamed":
                old = entry.get("previous_filename")
                require(pr_path(old) != name and old not in sources, "invalid rename source")
                sources.add(old)
            files.append(entry)
    final = github(endpoint)
    again = pr_header(final)
    for data in (header, final):
        require(type(data.get("merged", False)) is bool, "invalid PR merge metadata")
        require("number" not in data or str(data["number"]) == number, "wrong PR number")
        if "ref" in data["base"]:
            ref = data["base"]["ref"]
            require(isinstance(ref, str) and re.fullmatch(r"[^\x00-\x20\x7f]+", ref), "invalid base ref")
    for field in ("merged", "merge_commit_sha"):
        if field == "merged" or header.get("merged"):
            require(header.get(field) == final.get(field), "changing PR merge metadata")
    if header.get("merged") is True:
        merge = header.get("merge_commit_sha")
        require(isinstance(merge, str) and re.fullmatch("[a-f0-9]{40}", merge), "invalid merge SHA")
        report["mergeCommit"] = merge
    ref = header["base"].get("ref")
    require(ref == final["base"].get("ref"), "changing base ref")
    if ref:
        report["baseRef"] = ref
    linked = dependencies_in_body(header, number)
    require(linked == dependencies_in_body(final, number), "changing PR dependencies")
    if linked:
        report["declaredDependencies"] = linked
    require(len(files) == count and (head, base, count) == again, "incomplete or changing PR file list")
    paths.update(item["previous_filename"] for item in files if item["status"] == "renamed")
    report["passHints"] = pass_hints(paths)
    return files


def inputs(sources, report, *, recover=False, verify_pair=False):
    def read(fetch, *args, **kwargs):
        try:
            return fetch(*args, **kwargs)
        except (OSError, subprocess.SubprocessError) as exc:
            if not recover:
                raise
            return exc


    if len(sources) == 1 and re.fullmatch("[1-9][0-9]*", sources[0]):
        files = pr_files(sources[0], report)
        if verify_pair:
            from compilers import version
            for side, tool in report["compilers"].items():
                tool["revision"] = report[side]
                tool["version"] = version(Path(tool["path"]), tool["sha256"], report[side])
        head = report["head"]
        for item in files:
            name = item["filename"]
            if (item["status"] != "removed" and name.startswith("llvm/test/CodeGen/")
                    and name.endswith((".ll", ".mir"))):
                yield name, read(github, f"contents/{quote(name)}?ref={head}", raw=True)
    else:
        for name in sources:
            if recover and not name.endswith((".ll", ".mir")):
                yield name, Invalid("expected PR number or .ll/.mir tests")
                continue
            require(name.endswith((".ll", ".mir")), "expected PR number or .ll/.mir tests")
            yield name, read(Path(name).read_bytes)


def _native_run(*argv, text=None):
    """Send test text on stdin so large fixtures do not consume argv space."""
    binary = ROOT / ".build/mir/gmir-native"
    proc = run_tree([binary, *argv], input=text.encode() if text is not None else None,
                    timeout=10, stdout=subprocess.PIPE)
    proc.check_returncode()
    result = json.loads(proc.stdout)
    if "error" in result:
        raise ValueError(result["error"])
    return result


@lru_cache(maxsize=1024)
def run_options(mode, arch, *tokens):
    return _native_run("run-options", mode, arch, *tokens)


@lru_cache(maxsize=1024)
def _run_tokens(mode, line):
    return _native_run("run-text", mode, text=line)


def llc_tokens(line):
    return _run_tokens("llc", line)["tokens"].copy()


def filecheck_tokens(line):
    return _run_tokens("filecheck", line)["tokens"].copy()


def expected_failure(command):
    return _run_tokens("llc", command)["negative"]


def run_lines(text):
    return _native_run("run-text", "all", text=text)["lines"]


def runs(text, mir=False, *, filecheck=False):
    mode = "expectation" if mir and filecheck else "replay" if mir else "ir"
    yield from _native_run("run-text", mode, text=text)["lines"]


def combiner_option(arg):
    return arg.partition("=")[0].endswith(("-only-enable-rule", "-disable-rule"))


# Both boundaries of each pass have the same legalization state.
# RegBankSelect and later stages are not generic unbanked endpoints.
BANK_SELECT = "amdgpu-reg-bank-select"
BANK_LEGALIZE = "amdgpu-reg-bank-legalize"
BANKED_CUTS = {BANK_LEGALIZE, "after-" + BANK_SELECT, "after-" + BANK_LEGALIZE}


def ir_backend(arch):
    return run_options("target", arch)["compiler"] or None


def check_backend(arch):
    return run_options("target", arch)["check"]


def late_stops(flags):
    return set(run_options("stages", "")["late"]).intersection(flags)


def options(line, mir=False, *, expectation=False, embedded_arch=""):
    require(mir or not expectation, "expected MIR input")
    mode = "expectation" if expectation else "replay" if mir else "ir"
    return run_options(mode, embedded_arch, *llc_tokens(line))["flags"].copy()


def pass_hints(paths):
    return run_options("hints", "", *sorted(paths))["hints"].copy()


def ir_triple(args, text):
    """Resolve the same target for compiler selection and pass boundaries."""
    for arg in reversed(args):
        if arg.startswith("-mtriple="):
            return arg.partition("=")[2]
    return target_fields(text)["triple"]


def cuts(args, text, hints=()):
    stop = next((arg for arg in args if arg.startswith(("-stop-before=", "-stop-after=", "-run-pass="))), "")
    arch = "" if stop.startswith("-run-pass=") else ir_triple(args, text).partition("-")[0]
    return run_options("cuts", arch, stop, *hints)["cuts"].copy()


SELECTED_STAGE = 3   # The three earlier stages are generic, legalized and bank-selected.


def has_selected(*parts):
    return any(part and part[1] == SELECTED_STAGE for part in parts)


def staged(lines, function, cut):
    """Check snapshot properties and the stage promised by the pipeline cut."""
    from region_graph import flags_of
    from region_core import profiles
    from region_core.canon import RegionError
    flags = flags_of(function)
    try:
        profiles.representation(flags, selected=flags["selected"] is True)
    except RegionError:
        return None
    passes = cut.partition("=")[2].split(",")
    if cut in BANKED_CUTS and (flags["selected"] or not flags["regBankSelected"] or not flags["legalized"]):
        return None
    if flags["selected"]:
        return (lines, SELECTED_STAGE) if lines else None
    if "instruction-select" in passes or ("legalizer" in passes and not flags["legalized"]):
        return None
    return (lines, int(flags["legalized"]) + int(flags["regBankSelected"])) if lines else None


def functions(text, cut, *, forward=False, banked=False):
    docs = mir_documents(enumerate(yaml_breaks(text).split("\n"), 1))
    return machine_functions(docs, cut, forward=forward, banked=banked)


def machine_functions(docs, cut, *, forward=False, banked=False):
    result = {}
    for doc in docs:
        flags = doc.flags
        lines = [line.strip() for _, line in doc.body or []]
        if forward:
            result[doc.name] = staged(lines, dict(properties=flags), cut)
        else:
            early = cut in ("ir-translator", "legalizer") or cut.removeprefix("after-") in run_options("stages", "")["early"]
            expected = dict(failedISel="false", selected="false", regBankSelected="false",
                            legalized="false" if early else "true")
            if cut == "dump" or cut.startswith(("-run-pass=", "-passes=")):
                # MIR fixtures need not set legalized before invoking a combiner.
                expected.pop("legalized")
                if "legalizer" in cut.partition("=")[2].split(","):
                    expected["legalized"] = "true"
            if cut == "after-instruction-select":
                expected.update(legalized="true", regBankSelected="true", selected="true")
            if banked or cut in BANKED_CUTS or cut == "instruction-select":
                expected.update(legalized="true", regBankSelected="true")
            valid = all(flags.get(k, "false" if cut == "dump" else None) == v
                        for k, v in expected.items()) and flags.get("isSSA") != "false"
            result[doc.name] = lines if valid and lines else None
    return result


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def ignored_subtarget(errors):
    pos = errors.find(b"not a recognized")
    if pos >= 0:
        return errors[max(0, pos - 256):pos + 768].decode(errors="replace").strip()


def llc_failure(errors, mir):
    if re.search(rb"pass is not registered|run-pass [\w-]+ is not registered|"
                 rb"unknown pass name|Unknown command line argument|not a recognized|"
                 rb"unable to get target|No available targets", errors, re.I):
        return "TOOLCHAIN"
    if mir and re.search(rb"unknown register name|unknown machine instruction|"
                         rb"(?:\.mir|<stdin>|YAML):\d+:\d+:", errors):
        return "MIR_PARSE"
    return "LLC_ERROR"


def run_compatible(argv, evidence, *, negative=False, **kwargs):
    """Retry only an exact legacy pass registration failure, never a rejected input."""
    proc = subprocess.run(argv, **kwargs)
    if negative or proc.returncode != 1:
        return proc
    message = (proc.stderr if proc.stderr is not None else proc.stdout or b"").decode(errors="replace").strip()
    match = re.fullmatch(r'(?:LLVM ERROR: "(reg-bank-select|regbankselect)" pass|'
                         r'(?:[^\n]*llc: )?error: run-pass (reg-bank-select|regbankselect)) is not registered\.', message)
    if not match:
        return proc
    requested = match[1] or match[2]
    replacement = "regbankselect" if requested == "reg-bank-select" else "reg-bank-select"
    for i, flag in enumerate(argv):
        key, sep, value = str(flag).partition("=")
        if key not in ("-run-pass", "--run-pass", "-stop-before", "--stop-before", "-stop-after", "--stop-after"):
            continue
        if not sep and i + 1 < len(argv):
            i += 1
            value = argv[i]
        if value == requested:
            adjusted = list(argv)
            adjusted[i] = key + "=" + replacement if sep else replacement
            evidence.update(passCompatibility=dict(requested=requested, used=replacement, reason=message,
                                                    originalExit=proc.returncode), argv=adjusted)
            return subprocess.run(adjusted, **kwargs)
    return proc


def compile_side(binary, args, path, cut, dest, *, forward=False, isolated=False):
    if late := late_stops(args):
        require(cut in ("reg-bank-select", BANK_SELECT), "expected pre-bank capture")
        if any(x.startswith("-mtriple=") for x in args):
            require(cuts(args, "") == [cut], "wrong target for pre-bank capture")
        args = [x for x in args if x not in late]
    stop = []
    if not cut.startswith(("-run-pass=", "-passes=")) and not any(x.startswith("-stop-") for x in args):
        if cut == "ir-translator" or cut.startswith("after-"):
            stop = ["-stop-after=" + cut.removeprefix("after-")]
        else:
            stop = ["-stop-before=" + cut]
    path = path.absolute()
    if isolated or "/" in str(binary):
        binary = Path(binary).absolute()
    argv = [str(binary), *args, *stop, "-o", "-", str(path)]
    if isolated:
        from compilers import invocation
        try:
            argv = invocation(binary, path, argv[1:-1])
        except ValueError as exc:
            return dict(argv=argv, error=str(exc), status="TOOL_ERROR"), {}
    info = dict(argv=argv)
    if forward:
        from region_capture import CaptureLimit, llc_diagnostic, run_llc
        try:
            with tempfile.NamedTemporaryFile(dir=dest.parent, suffix=".err") as stream:
                log = Path(stream.name)
                code = run_llc(argv, dest, log, cwd=path.parent)
                errors = llc_diagnostic(log)
        except (FileNotFoundError, PermissionError, subprocess.SubprocessError) as exc:
            return dict(info, status="TOOL_ERROR", error=str(exc)), {}
        except CaptureLimit as exc:
            if str(exc) == "wallSeconds":
                return dict(info, status="TOOL_ERROR", error="timeout"), {}
            return dict(info, status="CAPTURE_LIMIT", error="limit " + str(exc)), {}
        output = dest.read_bytes()
    else:
        try:
            proc = run_compatible(argv, info, capture_output=True, timeout=30, cwd=path.parent)
        except subprocess.TimeoutExpired as exc:
            if exc.stderr:
                info["stderr"] = exc.stderr[:1024].decode(errors="replace")
            return dict(info, error="timeout", status="TOOL_ERROR"), {}
        except OSError as exc:
            return dict(info, error=str(exc), status="TOOL_ERROR"), {}
        code, errors, output = proc.returncode, proc.stderr, proc.stdout
        dest.write_bytes(output)
    info.update(dump=dest.name, sha256=sha(dest), exit=code)
    detail = errors[:1024].decode(errors="replace").strip()
    if code < 0:
        reason = f"llc terminated by signal {-code}"
        return dict(info, error=reason + (": " + detail if detail else ""), status="TOOL_ERROR"), {}
    if (warning := ignored_subtarget(errors)):
        return dict(info, error=warning, status="UNSUPPORTED"), {}
    if code:
        kind = llc_failure(errors, path.suffix == ".mir")
        info["failureKind"] = kind
        if kind == "TOOLCHAIN":
            info["status"] = "TOOL_ERROR"
        return dict(info, error=detail or f"llc failed (exit {code})"), {}
    if not output.strip():
        return dict(info, error="empty llc output", status="TOOL_ERROR"), {}
    try:
        text = output.decode()
    except UnicodeDecodeError as exc:
        return dict(info, error=str(exc), status="TOOL_ERROR"), {}
    try:
        info.update(target_fields(text))
        info["littleEndian"] = byte_order(info["layout"])
        if forward:
            info["subtargets"] = subtargets(text)
        return info, functions(text, cut, forward=forward)
    except ValueError as exc:
        return dict(info, error=str(exc), status="UNSUPPORTED"), {}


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


def record_answer(item, answer, key, cert):
    status = answer["status"]
    item.update(status=status)
    if "strategy" in answer:
        item["strategy"] = answer["strategy"]
    for k in ("assumptions", "premises"):
        if k in answer:
            item[k] = answer[k]
    if status in ("PROVED", "REFUTED"):
        require(answer["replay"] == "ACCEPTED" and answer["rewriteSHA256"] == key,
                "certificate replay failed")
        item.update(certificate=cert.name, replay=answer["replay"], axioms=answer["axioms"])
        if "libraryCheck" in answer:
            # The replay used a stored library check of a test run (library_cache.py).
            item["libraryCheck"] = answer["libraryCheck"]
        if model := answer["proof"].get("model"):
            item["proofModel"] = model
    elif "reason" in answer:
        item.update(reason=answer["reason"])
    if status == "REFUTED":
        item["counterexample"] = answer.get("counterexample", answer["proof"])


def compare(left, right, directory, cache, diff_only, layout, *, fixture=False, triple="", forward=False):
    if not left or not right:
        return dict(status="NO_COMPARABLE_GMIR", base=bool(left), head=bool(right))
    if left == right:
        return dict(status="NO_GMIR_CHANGE")
    if diff_only:
        return dict(status="GMIR_CHANGE")
    if is_amdgpu(triple.partition("-")[0]) and any(
            " = G_FREEZE " in line or ":sgpr(" in line for line in left):
        from bank_legalize import transition
        try:
            text, boundary = transition(left, right, layout)
        except ValueError:
            pass  # Preserve the general comparison for other block shapes.
        else:
            return dict(status="SLICE_PENDING", obligation=text, boundary=boundary)
    if change := memory_change(left, right):
        return change
    try:
        from cfg import flatten, printed_body
        little = byte_order(layout)
        left, before = lower_instructions(left, triple)
        right, after = lower_instructions(right, triple)
        cfg = [any(line.startswith("bb.") for line in side[1:]) for side in (left, right)]
        inputs, src, dst, info = project(flatten(left) if cfg[0] else left,
                                         flatten(right) if cfg[1] else right, fixture, little=little,
                                         original=not (before or after or any(cfg)))
        if any(" = G_FREEZE " in line for line in left + right):
            # Only the existing frozen-lane decoder may accept this path.
            if any(cfg) or info["memory"] or " = G_FREEZE " not in src + dst:
                raise Unsupported("unsupported freeze region")
            _, dag, _ = read_rewrite(inputs + src + "=>\n" + dst)
            if "freeze" not in dag:
                raise Unsupported("expected frozen-lane rewrite")
        # Split accesses can consume a G_PTR_ADD before the proof sees it.
        if re.search(r"\bp0\b", inputs + src + dst) or any(
                "G_PTR_ADD" in line for line in left + right):
            check_p0_layout(layout)
        if before or after:
            info["expanded"] = dict(triple=triple, base=before, head=after)
        if any(cfg):
            info["controlFlow"] = "acyclic guarded returns"
        if "G_BITCAST" in src + dst or ("G_UNMERGE_VALUES" in src + dst and "<" in inputs + src + dst):
            # Scalar unmerge orders pieces by bit significance regardless of
            # byte order. Only vector regrouping needs the lane-order check.
            # Without a layout the AMDGPU architecture establishes only lane order.
            # Do not use this inference for pointer sizes or memory splitting.
            amdgpu = fixture and is_amdgpu(triple.partition("-")[0])
            if not little and not (amdgpu and not layout):
                raise Unsupported("unknown or big-endian bitcast")
            if amdgpu:
                info["byteOrderSource"] = "DataLayout" if layout else "little-endian AMDGPU triple " + triple
    except (Unsupported, Invalid) as exc:
        return dict(status="UNSUPPORTED", reason=str(exc))
    # Only single-block traces may ignore constant spelling after exact
    # normalization. Keep the original expansion guard for CFGs.
    expanded = any(op != "G_FCONSTANT" or any(cfg) for op in before + after)
    if forward and info.get("unchanged") and not expanded:
        # Equal projected roots alone cannot establish an unchanged CFG.
        if not any(cfg) or (fixture and all(cfg) and printed_body(left) == printed_body(right)):
            return dict(status="NO_GMIR_CHANGE", boundary=info)
    result = refinement(directory, cache, inputs + src + "=>\n" + dst)
    if any(cfg):
        result["status"] = "CFG_" + result["status"]
    elif info["memory"]:
        result["status"] = "SLICE_" + result["status"]
    return dict(result, boundary=info)


def refinement(directory, cache, rewrite):
    return dict(status="PENDING", obligation=rewrite)


def queue_directions(batch, name, source, inputs, src, dst, row):
    for side, left, right in (("forward", src, dst), ("reverse", dst, src)):
        batch.local(inputs + left + "=>\n" + right, name, source + "/" + side,
                    lambda answer, key=side: row.update({key: answer}))
    return row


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


def validate_functions(ir, target, bodies, batch, *, source=None):
    from ir import definitions, fold_insert_extract, reference
    if source is None:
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
        results[name] = dict(boundary=signature, model="AArch64 integral p0")
        queue_directions(batch, name, "IR vs IRTranslator", inputs, expected, actual, results[name])
    return results


def validate(args):
    ir, source = snapshot(args.ir)
    dump, target = snapshot(args.dump)
    require(all(not source[k] or source[k] == target[k] for k in ("triple", "layout")),
            "incompatible IR and MIR targets")
    directory, cache = output_dir(args), {}
    batch = region_batch(directory, args)
    results = validate_functions(ir, target, functions(dump, "ir-translator"), batch)
    require(results, "expected LLVM IR definitions or machine functions")
    report = dict(source=source, target=target, functions=results)
    finish(batch, report, cache)
    return save(directory, report, cache)


def dump_functions(text):
    """Read a YAML snapshot or one complete debug dump per machine function."""
    from analysis import snapshot_frames
    from region_graph import read_functions
    from region_capture import instruction_lines
    if not snapshot_frames(text):
        return functions(text, "dump", forward=True)
    result = {}
    for name, function in read_functions(text).items():
        result[name] = staged(list(instruction_lines(function)), function, "dump")
    return result


def diff(args):
    from region_core import profiles
    base, a = snapshot(args.before)
    head, b = snapshot(args.after)
    left, right = map(dump_functions, (base, head))
    machine = getattr(args, "semantic_profile", "auto") in profiles.SELECTED
    names = left.keys() | right.keys()
    selected = all(has_selected(left.get(n), right.get(n)) for n in names)
    require(same_target((base, head), (a, b)) or (not args.diff_only and (machine or selected)), "incompatible targets")
    a["subtargets"], b["subtargets"] = subtargets(base), subtargets(head)
    require(left and right, "expected LLVM MIR dumps")
    directory = output_dir(args)
    cache, results = {}, {}
    report = dict(base=a, head=b, functions=results, forwardOnly=args.forward or machine or selected)
    batch = region_batch(directory, args)
    for name in sorted(names):
        queue_pair(batch, name, left.get(name), right.get(name), a, b, (base, head), results,
                   args.before.name, args.diff_only, args.forward or machine)
    finish(batch, report, cache)
    return save(directory, report, cache)


def queue_pair(batch, name, left, right, a, b, texts, results, source, diff_only, forward=False,
               snapshots=("base.before", "base.after")):
    """Queue one or both directions. Each comparison names its own old and new snapshot."""
    old, new = snapshots
    if forward or diff_only or not left or not right or has_selected(left, right):
        forward_row(batch, name, left, right, a, b, texts, results, source=source, diff_only=diff_only,
                    comparison=f"{new}_refines_{old}")
        return
    row = results[name] = {}
    forward_row(batch, name, left, right, a, b, texts, row, source=source, diff_only=False,
                comparison=f"{new}_refines_{old}", key="forward")
    forward_row(batch, name, right, left, b, a, texts[::-1], row, source=source, diff_only=False,
                comparison=f"{old}_refines_{new}", key="reverse")


def region_batch(directory, args):
    from regions import Batch
    return Batch(directory, args.command, cache=not getattr(args, "no_cache", False),
                 requested=getattr(args, "semantic_profile", "auto"))


def forward_row(batch, name, left, right, a, b, texts, results, *, source, diff_only, capture=None,
                comparison="base.after_refines_base.before", limit=None, key=None):
    """Submit a complete snapshot pair. The answer goes to `results[key]`, by default under its name."""
    from region_capture import document, store, structural_checks
    from regions import pairing
    key = key or name
    results[key] = None
    from region_core import profiles
    selected = has_selected(left, right)
    scope = None
    if left and right and batch.command in ("diff", "pass") and key == name and not selected:
        from region_scope import analyze
        scope = analyze(texts, name)
    if not left or not right:
        from region_graph import flags_of, read_functions
        reason = "missing function or body in snapshot"
        for side, part, text in zip(("source", "target"), (left, right), texts):
            if part:
                continue
            try:
                function = read_functions(text).get(name)
                if function:
                    flags = flags_of(function)
                    selected |= all(type(x) is bool for x in flags.values()) and (
                        flags["failedISel"] or not flags["isSSA"] or
                        flags["selected"] and flags["legalized"] and flags["regBankSelected"])
                    profiles.representation(flags)
                    reason = "missing body or incompatible pipeline stage"
            except ValueError as exc:
                reason = f"{side}: {exc}"
                break
        status = "UNSUPPORTED" if batch.requested in profiles.SELECTED or selected else "NO_COMPARABLE_GMIR"
        results[key] = dict(status=status, base=bool(left), head=bool(right), reason=reason, requestedProfile=batch.requested)
        return
    if diff_only:
        if selected or batch.requested in profiles.SELECTED:
            kind = "machine" if has_selected(left) else "gmir-to-machine"
            if not has_selected(right) or batch.requested not in ("auto", kind):
                results[key] = dict(status="UNSUPPORTED", reason="incompatible selection stages")
                return
        # Each side is (lines, pass stage). The stage alone is not a change of the function.
        results[key] = dict(status="GMIR_CHANGE" if left[0] != right[0] else "NO_GMIR_CHANGE")
        if scope:
            results[key]["diffScope"] = scope.describe()
        return
    if capture is None:
        with batch.clock("capture_ms"):
            hashes = [store(batch.directory, t.encode()) for t in texts]
            capture = document(
                pairing=pairing(name, source=source), source="supplied",
                snapshots={k: dict(sha256=h) for k, h in zip(reversed(comparison.split("_refines_")), hashes)},
                pair=dict(status="not-run", checks={}), structural=structural_checks(*texts, name))

    def done(row):
        results[key] = row
        if scope:
            row["diffScope"] = scope.describe(case, row.get("reason"))
            if row["status"] == "UNSUPPORTED" and not limit and not row.get("regions"):
                if text := scope.rewrite():
                    row["diffScope"]["statement"] = text

    case = batch.add(texts, name, capture, comparison, done, limit, selected=selected)


def directions(batch):
    """Count rewrite texts once even when the proof cache partitions them by profile."""
    return {text: answer for group in batch.answers.values() for text, answer in group.items()}


def finish(batch, report, cache):
    """Prove every queued goal in one batch and add the totals."""
    from verdict import equivalence
    batch.finish()
    cache.update(directions(batch))
    groups = [report["functions"]] if "functions" in report else [
        run[key] for run in report["runs"] for key in ("functions", "validation") if key in run]
    rows = []
    for group in groups:
        for row in group.values():
            if "reverse" in row:
                row.update(status=equivalence(row["forward"], row["reverse"]), conclusion="equivalence")
                rows.extend([row["forward"], row["reverse"]])
            else:
                rows.append(row)
    if any("statement" in row.get("diffScope", {}) for row in rows):
        from regions import Batch
        # Standalone statements get an independent run index. A local
        # certificate cannot raise coverage or replace the function verdict.
        directory = batch.directory / "isolated"
        directory.mkdir()
        local = Batch(directory, batch.command, cache=False)
        for group in groups:
            for name, row in group.items():
                info = row.get("diffScope", {})
                if text := info.get("statement"):
                    local.local(text, name, "isolated SSA rewrite", lambda answer, d=info: d.update(local=answer))
        local.finish()
        report["isolatedEvidence"] = directory.name
    report.update(batch.totals(rows))
    rows.extend(run for run in report.get("runs", []) if "status" in run)
    # A translation check that could not start is a gap in the requested scope.
    rows.extend(dict(status="UNSUPPORTED") for run in report.get("runs", []) if "validationError" in run)
    report["summary"] = summary(rows, "requested comparison directions")


def save(directory, report, cache):
    counts = dict(Counter(item["status"] for item in report["functions"].values()))
    report.update(counts=counts)
    (directory/"report.json").write_text(json.dumps(report, indent=2) + "\n")
    return dict(output=str(directory), counts=counts, uniqueDirections=len(cache), summary=report["summary"])


def ir_pass_flags(flags, text, stage):
    """Keep one compiler configuration for both endpoints and the paired dump."""
    arch = ir_triple(flags, text).partition("-")[0]
    return run_options("pass", arch, stage, *flags)["flags"].copy()


def printed(flags):
    """Print the machine code around a pass list in the run that changes it."""
    passes = next(a for a in flags if a.startswith("-run-pass=")).partition("=")[2].split(",")
    names = ",".join(dict.fromkeys(passes))
    return passes, [*flags, "-print-before=" + names, "-print-after=" + names]


def unchanged_pass_functions(before, after, log, passes):
    """Exclude only whole, unchanged MachineFunctions seen on both capture paths."""
    import region_capture
    if len(passes) != 1:
        return set()
    try:
        pairs = region_capture.instances(region_capture.frames(log))
    except Invalid:
        return set()

    # Use the entire document, including the register table, frame, live-ins
    # and CFG. Never delete individual unsupported instructions from a proof.
    def split(text):
        lines = yaml_breaks(text).split("\n")
        docs = list(mir_documents(enumerate(lines)))
        local = {pos for doc in docs for pos, _ in doc.rows}
        shared = [line for pos, line in enumerate(lines) if pos not in local]
        return shared, {doc.name: tuple(line for _, line in doc.rows) for doc in docs}

    module, old = split(before)
    other, new = split(after)
    if module != other or old.keys() != new.keys():
        return set()
    counts = Counter(p["function"] for p in pairs)
    same = set()
    for pair in pairs:
        name = pair["function"]
        if counts[name] != 1 or name not in old or pair["id"] != passes[0]:
            continue
        left, right = old[name], new[name]
        first, last = pair["before"].strip(), pair["after"].strip()
        if left != right and passes[0] in ("legalizer", "LegalizerPass"):
            # Only allow the false -> true marker when both printers agree.
            left = tuple(re.sub(r"^(legalized: +)false$", r"\1true", line) for line in left)
            header, sep, body = first.partition("\n")
            first = header + ", Legalized" + sep + body
        if left == right and first == last:
            same.add(name)
    return same


def forward_run(batch, run, sides, flags, path, stem, llc, source, diff_only):
    """Check the snapshot pair of each function, then queue it."""
    import region_capture
    from regions import pairing
    manager = "legacy"
    if path.suffix == ".ll":
        stage = run["cut"]
        if any(flag in ("-enable-new-pm", "-enable-new-pm=1", "-enable-new-pm=true") for flag in flags):
            manager = "new"
        # Keep the pipeline spelling for llc. New PM prints the class name
        # in the frame and replay must use that precise identifier.
        passes = ["LegalizerPass" if manager == "new" and stage == "legalizer" else stage]
        argv = [*flags, "-print-before=" + stage, "-print-after=" + stage, "-stop-after=" + stage]
    else:
        passes, argv = printed(flags)
    argv = [str(llc), *argv, "-print-regmask-num-regs=-1", "-o", "/dev/null", str(path)]
    log, sink = stem.with_suffix(".log"), stem.with_suffix(".out")
    code = region_capture.run_llc(argv, sink, log, cwd=path.parent)
    sink.unlink()
    text = log.read_text(errors="replace")
    texts = [(batch.directory/run[s]["dump"]).read_text() for s in ("base", "head")]
    hashes = [region_capture.store(batch.directory, t.encode()) for t in (*texts, text)]
    run["log"] = dict(file=log.name, sha256=hashes[2], argv=argv, exit=code)
    names = sides["base"].keys() | sides["head"].keys()
    if path.suffix == ".ll":
        # A function present only in the actual pass log must not disappear
        # from the verdict if both stop-point captures omitted it.
        names.update(frame["function"] for frame in region_capture.frames(text) if frame["function"])
    same = unchanged_pass_functions(*texts, text, passes) if not code else set()
    if same:
        run["unchangedFunctions"] = sorted(same)
    for fn in sorted(names - same):
        left, right = sides["base"].get(fn), sides["head"].get(fn)
        check = region_capture.pair_check(*texts, text, fn, passes=passes)
        if code:
            check = dict(status="fail", checks=dict(reason="printing run failed"))
        if left and right and check["status"] == "fail":
            run["functions"][fn] = dict(status="PAIR_UNVERIFIED", reason=check["checks"]["reason"])
            continue
        capture = region_capture.document(
            pairing=dict(pairing(fn, source=source, build=batch.compiler["sha256"], pipeline=run["run"],
                                 passes=",".join(passes), log=hashes[2])),
            source="paired-replay", compiler=batch.compiler, manager=manager, pair=check,
            argv=[run["base"]["argv"], run["head"]["argv"], argv],
            snapshots={k: dict(sha256=h) for k, h in zip(("base.before", "base.after"), hashes)},
            structural=region_capture.structural_checks(*texts, fn))
        forward_row(batch, fn, left, right, run["base"], run["head"], texts, run["functions"], source=source,
                    diff_only=diff_only, capture=capture)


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
    batch = region_batch(directory, args)
    if forward:
        from region_capture import CaptureLimit, check_names, compiler_identity
        batch.compiler = compiler_identity(args.llc.resolve())
    def diagnostic(index, status, reason, **fields):
        counts[status] += 1
        report["runs"].append(dict(test=index, status=status, reason=reason, **fields))

    fixtures = inputs(args.sources, report, recover=True, verify_pair=args.command == "verify")
    for i, (name, data) in enumerate(fixtures):
        if isinstance(data, Exception):
            report["tests"].append(dict(name=name))
            diagnostic(i, "INVALID_INPUT" if isinstance(data, Invalid) else "TOOL_ERROR", str(data), stage="input")
            continue
        mir = name.endswith(".mir")
        path = directory/f"test-{i}{Path(name).suffix}"
        path.write_bytes(data)
        report["tests"].append(dict(name=name, file=path.name, sha256=sha(path)))
        try:
            text = data.decode("utf-8-sig")
            if forward:
                check_names(text)
        except (UnicodeDecodeError, Invalid) as exc:
            diagnostic(i, "INVALID_INPUT", str(exc), stage="input")
            continue
        pass_name = getattr(args, "pass_name", None)
        if forward and mir and pass_name:
            diagnostic(i, "NO_COMPARABLE_GMIR", "--pass requires .ll input")
            continue
        if forward and not mir and not pass_name:
            diagnostic(i, "NO_COMPARABLE_GMIR", "specify --pass for .ll input")
            continue
        commands = [explicit] if explicit else list(runs(text, mir))
        if forward and not mir and not commands and not any(run_lines(text)):
            # Standalone .ll input. Require a target from the IR itself.
            commands = ["llc -global-isel %s"]
        if not commands:
            diagnostic(i, "NO_COMPARABLE_GMIR", "no RUN")
        for line in commands:
            try:
                if expected_failure(line):
                    diagnostic(i, "SKIPPED", "expected llc failure, diagnostic not checked", run=line)
                    continue
                flags = options(line, mir)
                if forward and not mir:
                    flags = ir_pass_flags(flags, text, pass_name)
                    stages = [pass_name]
                else:
                    stages = cuts(flags, text, report.get("passHints", ()))
            except ValueError as exc:
                counts["UNSUPPORTED"] += 1
                report["runs"].append(dict(test=i, run=line, status="UNSUPPORTED", reason=str(exc)))
                continue
            for cut in stages:
                index = len(report["runs"])
                run = dict(test=i, run=line, cut=cut, functions={})
                report["runs"].append(run)
                sides = {}
                for side, binary in builds.items():
                    stage, argv = cut, flags
                    if forward and mir and side == "base":
                        stage = "-run-pass=none"
                        argv = [stage if flag == cut else flag for flag in flags]
                    elif forward and not mir and side == "head":
                        stage = "after-" + cut
                    try:
                        run[side], sides[side] = compile_side(
                            binary, argv, path, stage, directory/f"{index}-{side}.mir", forward=forward)
                    except subprocess.SubprocessError as exc:
                        run[side], sides[side] = dict(error=str(exc), status="TOOL_ERROR"), {}
                    except ValueError as exc:
                        run[side], sides[side] = dict(error=str(exc), status="UNSUPPORTED"), {}
                if cut == "ir-translator" and sides["head"] and not args.diff_only:
                    from ir import definitions
                    try:
                        _, target = snapshot(directory/run["head"]["dump"])
                        _, source = snapshot(path)
                        require(all(not source[k] or source[k] == target[k] for k in ("triple", "layout")),
                                "incompatible IR and MIR targets")
                        index_ir = definitions(text)
                    except ValueError as exc:
                        run["validationError"] = str(exc)
                    else:
                        run["validation"] = validate_functions(text, target, sides["head"], batch, source=index_ir)
                failed = {side: run[side] for side in builds if "error" in run[side]}
                if failed:
                    statuses = {info.get("status", "COMPILATION_FAILURE") for info in failed.values()}
                    run["status"] = next(s for s in ("TOOL_ERROR", "COMPILATION_FAILURE", "CAPTURE_LIMIT",
                                                     "UNSUPPORTED") if s in statuses)
                    run["reason"] = "; ".join(f"{side}: {info['error']}" for side, info in failed.items())
                elif any(run["base"][k] != run["head"][k] for k in ("triple", "layout")):
                    run.update(status="UNSUPPORTED", reason="incompatible compiler targets")
                elif not any(sides.values()):
                    run["status"] = "NO_COMPARABLE_GMIR"
                elif forward:
                    try:
                        forward_run(batch, run, sides, flags, path, directory/str(index), args.llc.resolve(),
                                    name, args.diff_only)
                    except CaptureLimit as exc:
                        status = "TOOL_ERROR" if str(exc) == "wallSeconds" else "CAPTURE_LIMIT"
                        run.update(status=status, reason=str(exc), functions={})
                    except subprocess.SubprocessError as exc:
                        run.update(status="TOOL_ERROR", reason=str(exc), functions={})
                    if "status" not in run:
                        continue
                else:
                    texts = [(directory/run[k]["dump"]).read_text() for k in ("base", "head")]
                    bodies = [functions(t, "dump", forward=True) for t in texts]
                    for fn in sorted(sides["base"].keys() | sides["head"].keys()):
                        queue_pair(batch, fn, bodies[0].get(fn), bodies[1].get(fn), run["base"], run["head"],
                                   texts, run["functions"], name, args.diff_only,
                                   snapshots=("base.after", "patched.after"))
                    continue
                counts[run["status"]] += 1
    finish(batch, report, cache)
    counts.update(fn["status"] for run in report["runs"] for fn in run.get("functions", {}).values())
    if forward:
        unchanged = sum(len(run.get("unchangedFunctions", ())) for run in report["runs"])
        if unchanged:
            report["unchangedFunctions"] = unchanged
            if not counts or args.diff_only:
                counts["NO_GMIR_CHANGE"] = unchanged
    if not counts:
        counts["NO_COMPARABLE_GMIR"] += 1
    validation = Counter(item["status"] for run in report["runs"]
                         for item in run.get("validation", {}).values())
    validation.update("UNSUPPORTED" for run in report["runs"] if "validationError" in run)
    if forward:
        report["forwardOnly"] = True
    report.update(counts=dict(counts), validationCounts=dict(validation))
    (directory/"report.json").write_text(json.dumps(report, indent=2) + "\n")
    result = dict(output=str(directory), counts=dict(counts), validationCounts=dict(validation),
                  uniqueDirections=len(cache), summary=report["summary"])
    if counts["TOOL_ERROR"] or counts["INVALID_INPUT"]:
        result["status"] = "TOOL_ERROR" if counts["TOOL_ERROR"] else "INVALID_INPUT"
    return result
