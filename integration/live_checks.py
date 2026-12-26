"""Evidence beyond MIR expectations. Diagnostic rows never count as proofs."""
from collections import Counter
import hashlib
import re
import subprocess
import tempfile
from pathlib import Path

import compilers
import gisel
import live_ir
import reduction_slice
from target import YAML_START
from worker import require


def link_reports(reports):
    """Expose shared test inputs without conflating distinct compiler pairs."""
    heads = {}
    for r in reports:
        if r.get("head") and r.get("stage") != "metadata":
            heads.setdefault(r["head"], set()).add(r["pr"])
    seen, obligations = {}, set()
    prevented, invalid, patched_invalid, refuted = set(), set(), set(), set()
    prevented_runs = []
    failures = Counter()
    refutations = []
    for r in reports:
        parents = [] if r.get("stage") == "metadata" else sorted(heads.get(r.get("base"), set()) - {r["pr"]})
        r.pop("basePR", None)
        r.pop("basePRs", None)
        if len(parents) == 1:
            r["basePR"] = parents[0]
        elif parents:
            r["basePRs"] = parents
        for run in r["runs"]:
            run.pop("sharedInputWith", None)
            if run.get("status") == "TOOL_ERROR":
                failures[run.get("failureKind", "OTHER_TOOL_ERROR")] += 1
                if kind := run.get("diagnosticFailureKind"):
                    failures[kind] += 1
            if "input" in run:
                key = (run["file"], run["input"])
                first = seen.setdefault(key, r["pr"])
                if first != r["pr"]:
                    run["sharedInputWith"] = first
            for name, fn in run.get("functions", {}).items():
                comparison = fn.get("compilerComparison", {})
                rows = {"function": fn}
                rows.update((k, comparison[k]) for k in ("inputToOld", "inputToNew", "oldToNew") if k in comparison)
                rows.update((k, fn[k]) for k in ("reference", "selection", "mainStore", "patchedTreeStore", "isolatedLegalizer") if k in fn)
                for comparison_name, row in rows.items():
                    for direction in ("forward", "reverse"):
                        answer = row.get(direction, {})
                        if answer.get("status") == "REFUTED" and answer.get("replay") == "ACCEPTED":
                            refutations.append(dict(pr=r["pr"], file=run["file"], function=name,
                                                     comparison=comparison_name, direction=direction,
                                                     command=run.get("command"),
                                                     rewriteSHA256=answer.get("rewriteSHA256")))
                    if sha := row.get("forward", {}).get("rewriteSHA256"):
                        obligations.add(sha)
                old, new = comparison.get("inputToOld", {}), comparison.get("inputToNew", {})
                key = (r["pr"], run["file"], name)
                if comparison.get("classification") == "PREVENTED_REWRITE":
                    comparison.pop("classification")
                if comparison.get("oldDiagnostic"):
                    invalid.add(key)
                if comparison.get("newDiagnostic"):
                    patched_invalid.add(key)
                witness = old.get("forward", {})
                replayed = witness.get("status") == "REFUTED" and witness.get("replay") == "ACCEPTED"
                if replayed:
                    refuted.add(key)
                if (new.get("status") == "NO_GMIR_CHANGE" and comparison.get("changed") is not False
                        and not comparison.get("newDiagnostic") and (comparison.get("oldDiagnostic") or replayed)):
                    comparison["classification"] = "PREVENTED_REWRITE"
                    prevented.add(key)
                    prevented_runs.append(dict(pr=r["pr"], file=run["file"], function=name,
                                               command=run.get("command")))
    return dict(uniqueInputs=len(seen), uniqueForwardRewrites=len(obligations),
                preventedRewrites=sorted(prevented), preventedRuns=prevented_runs,
                oldInvalidFields=sorted(invalid), newInvalidFields=sorted(patched_invalid),
                oldRefutations=sorted(refuted), toolFailures=dict(failures), proofRefutations=refutations)


DEBUG_OP = r"DBG_(?:VALUE(?:_LIST)?|INSTR_REF|PHI|LABEL)[ \t]+"
DEBUG_METADATA = r"![0-9]+[ \t]*=[ \t]*!DI(?:LocalVariable|Location|Expression)\(.*\)"
CHECK_SUFFIX = r"(?:-(?:NEXT|SAME|NOT|DAG|LABEL|EMPTY))?:"


def non_value(item, text):
    """Recognize edits confined to debug records or LegalizerInfo diagnostics."""
    # A single Git patch record may span several LLVM lines on CR-only input.
    changed = [line.strip() for s in item.get("patch", "").split("\n") if s.startswith(("+", "-"))
               for line in s[1:].removesuffix("\r").split("\r")]
    if not changed or item["status"] != "modified":
        return None
    if (all(re.match(r"#[ \t]*DEBUG" + CHECK_SUFFIX, s) for s in changed)
            and "-debug-only=legalizer-info" in text and "-verbose-gisel-verify-legalizer-info" in text):
        return "LegalizerInfo diagnostics only"
    if (any(re.match(DEBUG_OP, s) for s in changed) and
            all(re.match(r"(?:[;#][ \t]*CHECK" + CHECK_SUFFIX + r"[ \t]*)?" + DEBUG_OP, s)
                or re.fullmatch(DEBUG_METADATA, s) for s in changed)):
        return "debug metadata only"
    return None


# Keep source offsets stable while ignoring braces and macros in C++ literals.
CPP_TRIVIA = re.compile(
    r'//[^\n]*|/\*.*?(?:\*/|\Z)|R"([^\s()\\]{0,16})\(.*?\)\1"|'
    r'''\b[0-9][0-9a-fA-FxX]*(?:'[0-9a-fA-F]+)+|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*' ''',
    re.S | re.X)
GTEST = re.compile(r"(?:^|(?<=[{};]))[ \t]*(?:TEST(?:_F)?|GTEST_TEST)\s*\(\s*"
                   r"([A-Za-z_]\w*)\s*,\s*([A-Za-z_]\w*)\s*\)\s*\{", re.M | re.ASCII)


def unit_source(lines):
    # Splice before lexing // comments and preprocessor directives. Retain
    # physical line offsets so body-only and deletion edits map back correctly.
    parts, starts, offset = [], [], 0
    for _, line in lines:
        starts.append(offset)
        part = line[:-1] if line.endswith("\\") else line + "\n"
        parts.append(part)
        offset += len(part)
    source = "".join(parts).removeprefix("\ufeff")
    if parts and parts[0].startswith("\ufeff"):
        starts = [max(0, start-1) for start in starts]
    clean = CPP_TRIVIA.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), source)
    # Fold only literal conditions. Both arms of a build-dependent guard
    # remain candidates until the selected binary reports what actually ran.
    stack, output = [], []
    for line in clean.split("\n"):
        if directive := re.match(r"\s*#\s*(\w+)\b(.*)", line):
            key, value = directive[1], directive[2].strip()
            if key in ("if", "ifdef", "ifndef"):
                stack.append(value if key == "if" and value in ("0", "1") else None)
            elif stack and key == "else":
                stack[-1] = {"1": "0", "0": "1"}.get(stack[-1])
            elif stack and key == "elif":
                stack[-1] = None
            elif stack and key == "endif":
                stack.pop()
        output.append(" " * len(line) if directive or "0" in stack else line)
    return "\n".join(output), starts


def changed_cases(lines, edits):
    """Associate changed lines with their enclosing fixture on either side."""
    from bisect import bisect_right
    clean, starts = unit_source(lines)
    for match in GTEST.finditer(clean):
        depth = 1
        for brace in re.compile("[{}]").finditer(clean, match.end()):
            depth += 1 if brace[0] == "{" else -1
            if depth == 0:
                break
        first = bisect_right(starts, match.start()) - 1
        end = len(lines) if depth else bisect_right(starts, brace.start())
        yield match.groups(), any(pos in edits for pos, _ in lines[first:end])


def unit_tests(item, report, directory, *, selection=None):
    """Run concrete changed GlobalISel gtests in the patched tree."""
    if selection is None:
        lines = [(None, line[1:]) for line in item.get("patch", "").split("\n") if line.startswith("+")]
        names = GTEST.findall(unit_source(lines)[0])
    else:
        added, lines, old = selection
        deleted = {case for case, edited in changed_cases(old, {None}) if edited}
        names = [case for case, edited in changed_cases(list(enumerate(lines, 1)), added)
                 if edited or case in deleted]
    if not names:
        return False
    for (suite, test), count in Counter(names).items():
        case = suite + "." + test
        row = dict(file=item["filename"], test=case, source="LLVM unit test",
                   status="SKIPPED", reason="concrete regression check only")
        report["runs"].append(row)
        try:
            require(count == 1, "duplicate gtest declaration " + case)
            revision = report["patchedTree"]
            if "_tools" in report:
                tool = live_ir.trusted_tool(report, revision, "GlobalISelTests")
                cmd = [tool["path"]]
            else:
                backend = next((arch for arch in ("AMDGPU", "X86", "RISCV", "ARM", "Mips")
                                if suite.startswith(arch)), "AArch64")
                binary = compilers.compiler(revision, backend, directory, tests=True)
                tool = dict(revision=revision, sha256=gisel.sha(binary))
                cmd = [*compilers.sandbox(), "--ro-bind", str(binary), "/test", "--chdir", "/tmp", "--", "/test"]
            row["tool"] = tool
            tag = hashlib.sha256((item["filename"] + "\0" + case).encode()).hexdigest()[:24]
            log = directory/f'{report["pr"]}-{tag}.log'

            def save(stdout, stderr):
                log.write_bytes((stdout or b"") + (stderr or b""))
                row.update(log=log.name, logSHA256=gisel.sha(log))

            try:
                proc = subprocess.run([*cmd, "--gtest_color=no", "--gtest_filter=" + case],
                                      capture_output=True, timeout=90, cwd=directory)
            except subprocess.TimeoutExpired as exc:
                save(exc.output, exc.stderr)
                raise
            save(proc.stdout, proc.stderr)
            row["exit"] = proc.returncode
            require(proc.returncode >= 0, f"GlobalISelTests terminated by signal {-proc.returncode}")
            require(proc.returncode == 0, f"GlobalISelTests failed with exit {proc.returncode}")
            events = [line for line in proc.stdout.splitlines()
                      if re.match(rb"\[ +(RUN|OK|FAILED|SKIPPED) +\]", line)]
            name = re.escape(case.encode())
            require(len(events) == 2 and re.fullmatch(rb"\[ +RUN +\] " + name, events[0])
                    and re.fullmatch(rb"\[ +OK +\] " + name + rb"(?: \([0-9]+ ms\))?", events[1]),
                    "test missing, skipped or unexpected gtest transcript")
            row["regression"] = "PASSED"
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            row.update(status="TOOL_ERROR", stage="GlobalISelTests", reason=str(exc))
    return True


# Diagnostic-only def-use tracking. Do not change any proof inputs here.
VREG = r"%(?:[a-zA-Z_][\w$-]*|[0-9]+)"
WIDTH = r"[1-9][0-9]{0,2}"
BANK = r"(?:_|gpr|fpr|gpr32|gpr64)"
DEFINITION = re.compile(rf"(?:dead )?({VREG}) *: *{BANK} *\([is]({WIDTH})\) *= *(.*)")
USE = re.compile(rf"(?:killed )?({VREG})(?: *: *{BANK})?(?: *\([is]({WIDTH})\))?")


def invalid_field(body):
    constants = {}

    def known(operand):
        use = USE.fullmatch(operand)
        if use and use[1] in constants:
            bits, value = constants[use[1]]
            if not use[2] or use[2] == bits:
                return bits, value
        return None, None

    for raw in body:
        line = re.sub(r"[ \t]+", " ", raw.partition(";")[0].strip())
        line = re.sub(r"(?: *, *(?:debug-location !|debug-instr-number )[0-9]+)+$", "", line)
        line = re.sub(r"%0+(?=[0-9])", "%", line)
        if "=" in line:
            for reg in re.findall(VREG, line.partition("=")[0]):
                constants.pop(reg, None)
        if not (definition := DEFINITION.fullmatch(line)):
            continue
        dest, bits, rhs = definition.groups()
        if literal := re.fullmatch(rf"G_CONSTANT i{bits} (-?[0-9]{{1,78}})", rhs):
            constants[dest] = bits, int(literal[1])
        elif rhs.startswith("COPY "):
            source, value = known(rhs[5:])
            if source == bits:
                constants[dest] = bits, value
        elif field := re.fullmatch(r"(G_[US]BFX) (.+)", rhs):
            operands = re.split(r" *, *", field[2])
            if len(operands) != 3 or not all(USE.fullmatch(op) for op in operands):
                continue
            pos, width = (known(op)[1] for op in operands[1:])
            if width == 0:
                return field[1] + " has zero width"
            if None not in (pos, width) and (min(pos, width) < 0 or pos + width > int(bits)):
                return field[1] + " range exceeds source width"


def compiler_flags(args, tool):
    """Use the build's explicit rule ID only for release binaries without rule names."""
    result = []
    for arg in args:
        key, _, value = arg.partition("=")
        if key.lstrip("-") in gisel.COMBINERS and value in tool.get("rules", {}):
            number = tool["rules"][value]
            require(type(number) is int and 0 <= number < 2**31, "invalid compiler rule ID")
            arg = key + "=" + str(number)
        result.append(arg)
    return result


def isolated_reduction(path, text, name, tool, flags, stage, dest):
    """Recover old evidence after a sibling fails. Never replace the full RUN."""
    rows = list(enumerate(gisel.yaml_breaks(text).split("\n"), 1))
    require(not any(line.startswith("---") and line.strip() != "---" for _, line in rows),
            "cannot isolate MIR with an embedded module")
    docs = [d for d in gisel.mir_documents(rows) if d.name == name]
    require(len(docs) == 1 and re.fullmatch(r"[\w.]+", name), "expected one named reduction")
    doc = docs[0]
    body_lines = dict(doc.body or ())
    require(body_lines and all(pos in body_lines or not line.strip() or line.lstrip().startswith("#")
                             or re.fullmatch(r"(?:name:\s+" + re.escape(name) + r"|body:\s+\|)", line)
                             for pos, line in doc.rows), "non-local MIR properties")
    payload = "---\n" + "\n".join(line for _, line in doc.rows) + "\n...\n"
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        fixture = Path(tmp) / "reduction.mir"
        fixture.write_text(payload)
        info, outputs = gisel.compile_side(tool["path"], compiler_flags(flags, tool), fixture, stage,
                                           dest, isolated=not tool.get("trustedLocal"))
        info.update(inputSHA256=gisel.sha(fixture), documentStart=doc.start)
    return info, outputs.get(name)


def requires_assertions(text):
    requirements = re.findall(r"^[ \t]*[#;][ \t]*REQUIRES:(.*)",
                              gisel.yaml_breaks(text.removeprefix("\ufeff")), re.M)
    return any(part.strip() == "asserts" for line in requirements for part in line.split(","))


def compare_outputs(report, run, path, text, bodies, compare):
    """Replay a single supported pass on the same fixture in both builds."""
    command = run["command"]
    triple = run["triple"]
    arch = triple.partition("-")[0]
    flags = gisel.options(command, mir=True, expectation=True, embedded_arch=arch)
    stage = next(x for x in flags if x.startswith(("-run-pass=", "-passes=")))
    if any(flag.lstrip("-").partition("=")[0] in gisel.MIR_CONTROLS for flag in flags):
        return
    # Only execute the exact allowlisted pipelines. Expectation parsing is broader.
    tokens = gisel.llc_tokens(command)
    key, value = stage.split("=", 1)
    if not any("-" + t.lstrip("-") == stage or
               ("-" + t.lstrip("-") == key and tokens[i+1:i+2] == [value])
               for i, t in enumerate(tokens)):
        return
    little = arch in ("aarch64", "arm64")
    if (not little and arch not in ("aarch64_be", "arm64eb")) or stage.split("=")[1] not in {
            "aarch64-postlegalizer-combiner", "aarch64-prelegalizer-combiner"}:
        return
    if any(a.split("=")[0].lstrip("-") in gisel.COMBINERS and
           not gisel.replay_rule(a.partition("=")[0].lstrip("-"), a.partition("=")[2]) for a in flags):
        return
    assertions = requires_assertions(text)
    pair = live_ir.builds(report, "AArch64", path.parent, assertions=assertions)
    embedded = gisel.target_fields(text, indicators=True)["layout"]
    outputs, errors, invalid_targets = {}, [], []
    for side, tool in pair.items():
        dest = path.with_name(f'{report["pr"]}-{len(report["runs"])}-{side}.mir')
        try:
            args = compiler_flags(flags, tool)
            info, outputs[side] = gisel.compile_side(tool["path"], args, path, stage, dest,
                                                      isolated=not tool.get("trustedLocal"))
        except (ValueError, subprocess.SubprocessError) as exc:
            info, outputs[side] = dict(error=str(exc)), {}
        if "error" not in info:
            try:
                family = ("arm64", "aarch64") if little else ("arm64eb", "aarch64_be")
                require(info["triple"].partition("-")[0] in family, "unexpected MIR target")
                require(gisel.byte_order(info["layout"]) is little, "conflicting AArch64 byte order")
                gisel.check_p0_layout(info["layout"])
                require(not embedded or embedded == info["layout"], "inconsistent fixture and compiler layouts")
            except ValueError as exc:
                invalid_targets.append(side)
                info = dict(info, error=str(exc))
        run[side] = info
        if "error" in info:
            outputs[side] = {}
            errors.append(side + ": " + info["error"])
    # Never compare a rejected dump. An independently valid sibling can
    # still be compared to the input, retaining the failed RUN status.
    require(len(invalid_targets) < 2, "; ".join(errors))
    if errors:
        run.update(status="TOOL_ERROR", stage="MIR comparison", reason="; ".join(errors),
                   failureKind=next((run[s]["failureKind"] for s in pair if "failureKind" in run[s]), "LLC_ERROR"))
    else:
        require(run["main"]["layout"] == run["patchedTree"]["layout"] and
                run["main"]["triple"] == run["patchedTree"]["triple"], "inconsistent MIR targets")

    def checked(left, right):
        try:
            return compare(left, right)
        except ValueError as exc:
            return dict(status="UNSUPPORTED", reason=str(exc))

    for name, before in bodies.items():
        old, new = (outputs[k].get(name) for k in ("main", "patchedTree"))
        comparison = {}
        run["functions"][name]["compilerComparison"] = comparison
        if (new and "error" in run["main"] and run["main"].get("exit")
                and stage.endswith("=aarch64-prelegalizer-combiner") and reduction_slice.wide_load(before)
                and len(bodies) <= 8):
            try:
                number = len(run.setdefault("isolated", []))
                dest = path.with_name(f'{report["pr"]}-{len(report["runs"])}-isolated-{number}.mir')
                info, body = isolated_reduction(path, text, name, pair["main"], flags, stage, dest)
                run["isolated"].append(name)
                comparison["isolatedMain"] = info
                if "error" not in info and body:
                    require((info["triple"], info["layout"]) == (run["patchedTree"]["triple"],
                            run["patchedTree"]["layout"]), "inconsistent isolated MIR target")
                    comparison["inputToOld"] = checked(before, body)
                    old = body
            except (OSError, ValueError, subprocess.SubprocessError) as exc:
                comparison["isolationError"] = str(exc)
        for side, key in (("main", "inputToOld"), ("patchedTree", "inputToNew")):
            if "error" in run[side]:
                continue  # Count the compiler failure once at RUN scope.
            body = outputs[side].get(name)
            if body:
                comparison[key] = checked(before, body)
            else:
                why = "unsupported MIR stage" if name in outputs[side] else "missing MIR output"
                comparison[key] = dict(status="UNSUPPORTED", reason=f"{side}: {why} for {name}")
        if old and new:
            comparison.update(changed=old != new, oldToNew=checked(old, new))
        for key, body in (("oldDiagnostic", old), ("newDiagnostic", new)):
            if body and (reason := invalid_field(body)):
                comparison[key] = reason


def diagnostic_command(tokens, reason):
    """Rebuild the two fixed diagnostic commands after checking their full argv."""
    from collections import Counter
    require(tokens[:1] == ["llc"] and tokens.count("%s") == 1, "expected one llc input")
    merged = tokens[-1:] == ["2>&1"]
    it = iter(tokens[1:-1] if merged else tokens[1:])
    flags = []
    for arg in it:
        if arg == "<":
            require(next(it, "") == "%s", "expected stdin from fixture")
            continue
        if arg == "%s":
            continue
        require(arg.startswith("-") and not arg.startswith("---"), "unexpected argument")
        flag = "-" + arg.lstrip("-")
        if flag in ("-run-pass", "-passes", "-mtriple", "-mcpu", "-mattr", "-o", "-x"):
            flag += "=" + next(it, "")
        if flag in ("-global-isel", "-global-isel=true"):
            flag = "-global-isel=1"
        flags.append(flag)
    if "-x=mir" in flags:
        flags.remove("-x=mir")
    require("-o=-" in flags, "expected diagnostic output on stdout")
    flags.remove("-o=-")
    if reason == "debug metadata only":
        stage = "aarch64-O0-prelegalizer-combiner"
        allowed = ("-run-pass=" + stage, "-passes=" + gisel.LIBCALL.format(stage))
        require(not merged and any(Counter(flags) == Counter(("-global-isel=1", "-O0", p))
                                   for p in allowed), "unsupported debug pass")
        return "AArch64", flags, False
    require(reason == "LegalizerInfo diagnostics only" and merged, "unsupported diagnostic")
    triples = {"-mtriple=aarch64--": ("AArch64-assert", "-mcpu=cortex-a75"),
               "-mtriple=riscv32--": ("RISCV-assert", "-mattr=+m,+zbb,+zfh,+v"),
               "-mtriple=riscv64--": ("RISCV-assert", "-mattr=+m,+zbb,+zfh,+v")}
    for triple, (target, cpu) in triples.items():
        base = [triple, "-run-pass=legalizer", cpu]
        extra = ["-debug-only=legalizer-info", "-verbose-gisel-verify-legalizer-info"]
        if Counter(flags) in (Counter(base), Counter(base + extra)):
            return target, flags, True
    raise ValueError("unsupported legalizer flags")


def check_exit(proc, tool):
    reason = f"signal {-proc.returncode}" if proc.returncode < 0 else f"exit {proc.returncode}"
    if proc.returncode:
        detail = (proc.stderr or proc.stdout or b"")[:600].decode(errors="replace")
        raise ValueError(f"{tool} failed ({reason}): {detail}")


def negative_test(report, run, path):
    """Check an ordinary lit failure separately from any value proof."""
    run.update(status="SKIPPED", source="negative LLVM test",
               reason="expected llc failure, diagnostic not checked")
    if report and report.get("patchedTree") and path and gisel.llc_tokens(run["command"])[:2] == ["not", "llc"]:
        diagnostic_test(report, run, path, negative=True)


def negative_flags(command, mir):
    import shlex
    tokens = gisel.llc_tokens(command)
    require(tokens[:2] == ["not", "llc"] and tokens[-1:] == ["2>&1"]
            and tokens.count("2>&1") == 1 and tokens.count("%s") == 1,
            "expected not llc with merged diagnostic output")
    # Keep the actual output mode. Do not turn a failing codegen RUN into a
    # successful early snapshot or pass paths from a patch to a subprocess.
    args = tokens[2:-1]
    require(all(x in ("%s", "<", "-filetype=null", "-o", "-") or
                re.fullmatch(r"--?(?:global-isel(?:=1)?|global-isel-abort=[012]|mtriple=[A-Za-z0-9_.-]+|"
                             r"run-pass=[a-z0-9,-]+|O[0-3])", x) for x in args),
            "unsupported negative test argument")
    null = args.count("-filetype=null")
    require(null <= 1 and not (mir and null), "invalid negative output mode")
    flags = gisel.options(shlex.join(["llc", *(x for x in args if x != "-filetype=null")]), mir=mir)
    target = gisel.ir_backend(gisel.ir_triple(flags, "").partition("-")[0])
    require(target and not any(x.startswith("-stop-") for x in flags), "expected a supported target")
    return target, flags + ["-filetype=null"] * null, True


# Single-pass FileCheck diagnostics observed in pinned MIR tests. Keep the
# actual pass manager and backend together. These never select a proof cut.
MIR_SNAPSHOTS = {
    ("AArch64", "passes"): frozenset("""
        aarch64-condopt aarch64-copyelim aarch64-expand-pseudo aarch64-mi-peephole-opt
        aarch64-post-select-optimize aarch64-postlegalizer-combiner aarch64-postlegalizer-lowering
        early-machinelicm greedy load-store-opt localizer localstackalloc machine-cp machine-cse
        machine-scheduler peephole-opt post-ra-pseudos postmisched postra-machine-sink regallocfast
    """.split()),
    ("AArch64", "run-pass"): frozenset("""
        aarch64-condopt aarch64-copyelim aarch64-expand-pseudo aarch64-machine-sme-abi aarch64-mi-peephole-opt
        aarch64-post-select-optimize aarch64-postlegalizer-combiner aarch64-postlegalizer-lowering
        aarch64-prelegalizer-combiner block-placement early-machinelicm early-tailduplication finalize-isel
        greedy load-store-opt localizer localstackalloc machine-combiner machine-cp machine-cse machine-outliner
        machine-scheduler peephole-opt post-ra-pseudos postra-machine-sink prolog-epilog register-coalescer
        two-address-instruction
    """.split()),
    ("AMDGPU", "passes"): frozenset("""
        amdgpu-pre-ra-optimizations amdgpu-prelegalizer-combiner amdgpu-regbank-combiner early-machinelicm
        early-tailduplication finalize-isel gcn-dpp-combine machine-cp machine-cse machine-scheduler
        post-RA-hazard-rec post-RA-sched post-ra-pseudos postmisched postra-machine-sink prolog-epilog
        regallocfast si-fix-sgpr-copies si-fold-operands si-form-memory-clauses si-i1-copies
        si-insert-hard-clauses si-insert-waitcnts si-late-branch-lowering si-load-store-opt
        si-opt-vgpr-liverange si-optimize-exec-masking si-optimize-exec-masking-pre-ra si-peephole-sdwa
        si-post-ra-bundler si-pre-allocate-wwm-regs si-pre-emit-peephole si-shrink-instructions si-wqm
    """.split()),
    ("AMDGPU", "run-pass"): frozenset("""
        amdgpu-global-isel-divergence-lowering amdgpu-lower-vgpr-encoding amdgpu-postlegalizer-combiner
        amdgpu-pre-ra-optimizations amdgpu-prelegalizer-combiner amdgpu-regbank-combiner block-placement
        early-machinelicm early-tailduplication finalize-isel gcn-create-vopd gcn-dpp-combine greedy localizer
        localstackalloc machine-cp machine-cse machine-scheduler machine-sink peephole-opt post-RA-hazard-rec
        post-RA-sched post-ra-pseudos postmisched postra-machine-sink prolog-epilog regallocfast
        register-coalescer si-fix-sgpr-copies si-fold-operands si-form-memory-clauses si-i1-copies
        si-insert-hard-clauses si-insert-waitcnts si-late-branch-lowering si-load-store-opt si-lower-sgpr-spills
        si-opt-vgpr-liverange si-optimize-exec-masking si-optimize-exec-masking-pre-ra si-peephole-sdwa
        si-post-ra-bundler si-pre-allocate-wwm-regs si-pre-emit-peephole si-shrink-instructions si-wqm
        two-address-instruction
    """.split()),
    ("ARM", "passes"): frozenset("""
        arm-ldst-opt machine-cp machine-sink postmisched regallocfast
    """.split()),
    ("ARM", "run-pass"): frozenset("""
        arm-ldst-opt block-placement if-converter machine-cp machine-outliner machine-sink peephole-opt
        postmisched prolog-epilog regallocfast
    """.split()),
    ("Mips", "run-pass"): frozenset("""
        block-placement greedy machine-cp mips-prelegalizer-combiner
    """.split()),
    ("RISCV", "passes"): frozenset("""
        finalize-isel machine-sink post-ra-pseudos riscv-expand-pseudo-atomics riscv-expand-pseudo-post-ra
        riscv-expand-pseudo-pre-emit riscv-opt-w-instrs riscv-vector-peephole riscv-vl-optimizer
    """.split()),
    ("RISCV", "run-pass"): frozenset("""
        early-machinelicm finalize-isel machine-combiner machine-cp machine-outliner machine-scheduler
        machine-sink peephole-opt post-ra-pseudos prolog-epilog register-coalescer riscv-expand-pseudo-atomics
        riscv-expand-pseudo-post-ra riscv-expand-pseudo-pre-emit riscv-make-compressible riscv-move-merge
        riscv-opt-w-instrs riscv-vector-peephole riscv-vl-optimizer
    """.split()),
    ("X86", "passes"): frozenset("""
        break-false-deps machine-combiner machine-cse post-RA-sched post-ra-pseudos postra-machine-sink
        regallocfast x86-avoid-sfb x86-compress-evex x86-expand-pseudo x86-fast-pre-tile-config
        x86-flags-copy-lowering x86-wineh-unwindv2 xray-instrumentation
    """.split()),
    ("X86", "run-pass"): frozenset("""
        block-placement break-false-deps early-machinelicm early-tailduplication finalize-isel greedy
        machine-combiner machine-cp machine-outliner machine-scheduler machine-sink peephole-opt post-RA-sched
        post-ra-pseudos postra-machine-sink prolog-epilog regallocfast register-coalescer
        two-address-instruction x86-avoid-sfb x86-compress-evex x86-expand-pseudo x86-fast-pre-tile-config
        x86-fixup-inst-tuning x86-flags-copy-lowering x86-prelegalizer-combiner x86-wineh-unwindv2
        xray-instrumentation
    """.split()),
}


def mir_controls(target, stage):
    """Keep launch permissions narrower than the MIR expectation parser."""
    allowed = {"global-isel", "global-isel-abort", "verify-machineinstrs", "pass-remarks-missed"}
    if stage == "legalizer":
        allowed.add("enable-cse-in-legalizer")
        if target == "AMDGPU":
            allowed.update(("amdhsa-code-object-version", "allow-ginsert-as-artifact"))
        if target == "ARM":
            allowed.add("float-abi")
    elif stage in ("reg-bank-select", "regbankselect"):
        allowed.update(("regbankselect-fast", "regbankselect-greedy"))
        if target == "RISCV":
            allowed.add("disable-gisel-legality-check")
    elif stage == "instruction-select":
        allowed.add("code-model")
        if target == "AMDGPU":
            allowed.add("disable-gisel-legality-check")
    if target == "AMDGPU" and stage in ("instruction-select", "legalizer"):
        allowed.add("amdgpu-global-isel-new-legality")
    return allowed


# Additional diagnostic pipelines, keyed by backend and pass manager. Each line
# fixes the full pipeline and its sorted controls. Keep wrapped pass managers
# intact here even when expectation extraction can use a simpler pass name.
def pipelines(rows):
    return frozenset(tuple(line.split()) for line in rows.splitlines() if line.strip())


MIR_PIPELINES = {
    ("AArch64", "passes"): pipelines("""
        aarch64-ccmp aarch64-stress-ccmp
        early-ifcvt stress-early-ifcvt
        machine-cse
        machine-sink<enable-sink-fold>
        machinelicm
        prolog-epilog
        register-coalescer verify-coalescing
        require<profile-summary>,function(machine-function(block-placement)) O3
        require<profile-summary>,function(machine-function(branch-folder<enable-tail-merge>))
        require<profile-summary>,function(machine-function(instruction-select))
        shrink-wrap
        two-address-instruction verify-each
    """),
    ("AArch64", "run-pass"): pipelines("""
        aarch64-O0-prelegalizer-combiner O0 global-isel=1
        aarch64-ccmp
        aarch64-ccmp aarch64-stress-ccmp
        aarch64-expand-pseudo emit-call-site-info verify-machineinstrs
        aarch64-falkor-hwpf-fix-late
        aarch64-jump-tables
        aarch64-ldst-opt
        aarch64-ldst-opt O2
        aarch64-ldst-opt aarch64-load-store-renaming=true
        aarch64-ldst-opt aarch64-sve-vector-bits-max=128 aarch64-sve-vector-bits-min=128
        aarch64-ldst-opt debugify-and-strip-all-safe verify-machineinstrs
        aarch64-ldst-opt lsr-preferred-addressing-mode=preindexed
        aarch64-post-coalescer
        aarch64-post-coalescer force-streaming
        aarch64-postlegalizer-combiner global-isel
        aarch64-postlegalizer-combiner verify-machineinstrs
        aarch64-prelegalizer-combiner code-model=small
        aarch64-prelegalizer-combiner debugify-and-strip-all-safe global-isel verify-machineinstrs
        aarch64-prelegalizer-combiner debugify-and-strip-all-safe verify-machineinstrs
        aarch64-prelegalizer-combiner denormal-fp-math=ieee
        aarch64-ptrue-coalesce aarch64-enable-ptrue-coalescing
        aarch64-srlt-define-superregs enable-subreg-liveness
        branch-folder
        cfi-fixup
        early-ifcvt
        early-ifcvt early-ifcvt-max-region-instrs=3 enable-early-ifcvt-data-dependent verify-machine-dom-info
        early-ifcvt enable-early-ifcvt-data-dependent verify-machine-dom-info
        early-ifcvt stress-early-ifcvt
        greedy aarch64-stack-hazard-size=0
        greedy stress-regalloc=4 verify-regalloc
        greedy verify-regalloc
        greedy,machinelicm
        greedy,virt-reg-rewriter
        greedy,virt-reg-rewriter aarch64-enable-subreg-liveness-tracking
        greedy,virt-reg-rewriter debugify-and-strip-all-safe=0
        init-undef aarch64-enable-subreg-liveness-tracking=false
        instruction-select debugify-and-strip-all-safe verify-machineinstrs
        legalizer O0 code-model=large
        legalizer O0 debugify-and-strip-all-safe global-isel-abort=1
        legalizer O0 debugify-and-strip-all-safe verify-machineinstrs
        legalizer aarch64-neon-syntax=apple
        legalizer debugify-and-strip-all-safe verify-machineinstrs
        live-debug-values
        machine-combiner aarch64-search-limit=2
        machine-combiner acc-max-width=2
        machine-combiner machine-combiner-verify-pattern-order=true
        machine-cp enable-spill-copy-elim
        machine-cp mcp-use-is-copy-instr
        machine-cp,aarch64-redundantcondbranch mcp-use-is-copy-instr
        machine-outliner enable-machine-outliner
        machine-outliner machine-outliner-reruns=1
        machine-outliner outliner-benefit-threshold=10
        machine-outliner outliner-leaf-descendants=false
        machine-outliner verify-machineinstrs
        machine-scheduler enable-subreg-liveness force-streaming
        machine-sink
        machine-sink aarch64-enable-sink-fold=true
        machine-sink aarch64-enable-sink-fold=true verify-machineinstrs
        machinelicm
        mir-debugify debugify-and-strip-all-safe=0 verify-machineinstrs
        mir-strip-debug,early-tailduplication mir-strip-debugify-only=0
        mir-strip-debug,prolog-epilog,machine-outliner mir-strip-debugify-only=0 verify-machineinstrs
        patchable-function
        pipeliner
        pipeliner pipeliner-mve-cg
        post-ra-pseudos verify-machineinstrs
        postmisched
        postra-machine-sink opt-bisect-limit=0
        prolog-epilog aarch64-split-sve-objects aarch64-stack-hazard-in-non-streaming aarch64-streaming-hazard-size=1024
        prolog-epilog aarch64-stack-hazard-size=1024
        prolog-epilog frame-pointer=none
        prolog-epilog,aarch64-expand-pseudo
        reg-bank-select O0 debugify-and-strip-all-safe verify-machineinstrs
        reg-bank-select,instruction-select
        regallocfast
        regallocfast regalloc-fast-tied
        regallocfast,prolog-epilog
        register-coalescer terminal-rule=1
        register-coalescer verify-coalescing
        shrink-wrap
        tailduplication tail-dup-size=4
        virtregmap
    """),
    ("AMDGPU", "passes"): pipelines("""
        amdgpu-global-isel-divergence-lowering verify-each
        amdgpu-insert-delay-alu
        amdgpu-postlegalizer-combiner verify-each
        amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter
        amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec amdgpu-anti-hints-rules=mfma-war
        amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts amdgpu-anti-hints-for-addr=true amdgpu-anti-hints-rules=mem-addr-war amdgpu-expert-scheduling-mode=true
        amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts amdgpu-anti-hints-for-va-vdst=true amdgpu-anti-hints-rules=va-vdst-war amdgpu-expert-scheduling-mode=true
        amdgpu-pre-ra-optimizations,two-address-instruction,greedy,virt-reg-rewriter,post-RA-hazard-rec amdgpu-anti-hints-rules=swmmac-war-index
        amdgpu-pre-ra-optimizations,two-address-instruction,greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts amdgpu-anti-hints-for-addr=true amdgpu-anti-hints-for-va-vdst=true amdgpu-expert-scheduling-mode=true
        amdgpu-prepare-agpr-alloc
        branch-relaxation amdgpu-s-branch-bits=5
        detect-dead-lanes
        early-machinelicm
        finalizebundle-test
        function(machine-function(machine-sink))
        greedy,amdgpu-mark-last-scratch-load
        greedy,virt-reg-rewriter,post-RA-hazard-rec
        greedy<sgpr>
        greedy<sgpr>,virt-reg-rewriter
        greedy<sgpr>,virt-reg-rewriter<no-clear-vregs> enable-new-pm stress-regalloc=4 verify-regalloc
        greedy<vgpr> stress-regalloc=4 verify-regalloc
        greedy<wwm> stress-regalloc=2
        greedy<wwm> stress-regalloc=3 verify-regalloc
        greedy<wwm> verify-regalloc
        machine-scheduler amdgpu-use-amdgpu-trackers misched-prera-direction=topdown verify-misched
        machine-scheduler verify-misched
        peephole-opt
        post-RA-hazard-rec
        post-RA-hazard-rec amdgpu-xnack=false
        postmisched,gcn-create-vopd
        process-implicit-defs
        regallocfast,si-lower-sgpr-spills
        register-coalescer verify-coalescing
        register-coalescer,rename-independent-subregs
        rename-independent-subregs,amdgpu-rewrite-partial-reg-uses
        require<live-intervals>,phi-node-elimination
        require<live-intervals>,phi-node-elimination verify-each
        require<live-intervals>,phi-node-elimination,two-address-instruction verify-each
        require<live-intervals>,si-lower-control-flow
        require<live-intervals>,two-address-instruction verify-each
        require<profile-summary>,function(machine-function(block-placement<tail-merge>))
        si-fix-vgpr-copies,si-optimize-exec-masking
        si-fold-operands
        si-fold-operands,si-shrink-instructions
        si-form-memory-clauses amdgpu-xnack=true
        si-insert-hard-clauses
        si-insert-waitcnts
        si-lower-sgpr-spills amdgpu-spill-sgpr-to-vgpr=true
        si-mode-register
        si-pre-emit-peephole
        si-shrink-instructions
        two-address-instruction verify-each
    """),
    ("AMDGPU", "run-pass"): pipelines("""
        amdgpu-insert-delay-alu
        amdgpu-postlegalizer-combiner denormal-fp-math=preserve-sign
        amdgpu-prelegalizer-combiner denormal-fp-math=preserve-sign
        amdgpu-reg-bank-legalize
        amdgpu-reg-bank-select
        amdgpu-reg-bank-select,amdgpu-reg-bank-legalize amdgpu-global-isel-new-legality
        amdgpu-reg-bank-select,amdgpu-reg-bank-legalize amdgpu-mfma-vgpr-form=0
        amdgpu-reg-bank-select,amdgpu-reg-bank-legalize regbankselect-fast
        amdgpu-reg-bank-select,amdgpu-reg-bank-legalize regbankselect-greedy
        amdgpu-wait-sgpr-hazards
        block-placement tail-dup-placement-threshold=2
        branch-folder
        branch-relaxation amdgpu-s-branch-bits=5
        dead-mi-elimination
        detect-dead-lanes
        early-machinelicm,si-wqm
        gcn-create-vopd,amdgpu-insert-delay-alu
        greedy amdgpu-vgpr-index-mode stress-regalloc=16
        greedy stress-regalloc=2
        greedy verify-regalloc
        greedy,amdgpu-nsa-reassign,virt-reg-rewriter,si-shrink-instructions
        greedy,amdgpu-rewrite-agpr-copy-mfma
        greedy,virt-reg-rewriter
        greedy,virt-reg-rewriter stress-regalloc=3
        greedy,virt-reg-rewriter verify-regalloc
        greedy,virt-reg-rewriter,post-RA-sched
        greedy,virt-reg-rewriter,stack-slot-coloring stress-regalloc=1
        instruction-select amdgpu-vgpr-index-mode
        instruction-select denormal-fp-math-f32=ieee
        instruction-select,machineverifier
        liveintervals
        liveintervals,phi-node-elimination
        liveintervals,si-lower-control-flow
        liveintervals,si-lower-control-flow,si-lower-control-flow
        liveintervals,two-address-instruction
        liveintervals,two-address-instruction,register-coalescer
        liveintervals,two-address-instruction,register-coalescer verify-coalescing
        liveintervals,virtregmap,si-lower-wwm-copies
        machine-loops,liveintervals,phi-node-elimination no-phi-elim-live-out-early-exit
        machine-scheduler amdgpu-barrier-signal-wait-latency=0 amdgpu-sched-strategy=coexec verify-misched
        machine-scheduler amdgpu-block-carried-latency=fence amdgpu-sched-strategy=coexec
        machine-scheduler amdgpu-block-carried-latency=fence amdgpu-sched-strategy=coexec verify-misched
        machine-scheduler amdgpu-disable-unclustered-high-rp-reschedule
        machine-scheduler amdgpu-rewrite-mfma-form-sched-stage=true
        machine-scheduler amdgpu-sched-strategy=coexec amdgpu-stress-agpr=8
        machine-scheduler amdgpu-sched-strategy=max-ilp verify-misched
        machine-scheduler amdgpu-stress-vgpr=3
        machine-scheduler misched-cluster=false misched-prera-direction=topdown schedmodel=1
        machine-scheduler misched-cluster=false verify-misched
        machine-scheduler verify-misched
        machine-sink sink-insts-to-avoid-spills=1
        machineverifier
        mir-debugify,si-optimize-exec-masking,mir-strip-debug verify-machineinstrs
        peephole-opt debugify-and-strip-all-safe verify-machineinstrs
        peephole-opt,si-fold-operands
        pipeliner pipeliner-force-ii=8
        post-RA-hazard-rec amdgpu-xnack=true
        post-RA-hazard-rec,amdgpu-lower-vgpr-encoding
        post-RA-hazard-rec,amdgpu-wait-sgpr-hazards
        post-RA-sched amdgpu-xnack=false
        post-ra-pseudos,si-shrink-instructions
        postmisched amdgpu-sched-strategy=coexec
        postmisched misched-cluster=false verify-misched
        postmisched misched-postra-direction=bottomup verify-misched
        postmisched,gcn-create-vopd
        postmisched,gcn-create-vopd,amdgpu-lower-vgpr-encoding
        postmisched,post-RA-hazard-rec
        postmisched,post-RA-hazard-rec misched-postra-direction=topdown verify-misched
        postmisched,post-RA-hazard-rec verify-misched
        process-implicit-defs asm-verbose=0
        prolog-epilog amdgpu-spill-sgpr-to-vgpr=0
        prolog-epilog amdgpu-spill-vgpr-to-agpr=0
        prolog-epilog,machine-cp
        prolog-epilog,post-ra-pseudos
        regallocfast,prolog-epilog
        regallocfast,si-lower-sgpr-spills
        register-coalescer verify-coalescing
        register-coalescer verify-machineinstrs
        register-coalescer,rename-independent-subregs
        si-fix-sgpr-copies verify-machine-dom-info
        si-fix-sgpr-copies verify-machineinstrs
        si-fix-sgpr-copies,liveintervals,phi-node-elimination
        si-fix-sgpr-copies,si-fold-operands,dead-mi-elimination
        si-fix-sgpr-copies,si-i1-copies
        si-fold-operands,dead-mi-elimination
        si-fold-operands,si-shrink-instructions
        si-form-memory-clauses amdgpu-xnack=true
        si-form-memory-clauses,greedy,virt-reg-rewriter
        si-insert-hard-clauses debugify-and-strip-all-safe verify-machineinstrs
        si-insert-waitcnts O2
        si-insert-waitcnts amdgpu-expert-scheduling-mode
        si-insert-waitcnts debugify-and-strip-all-safe verify-machineinstrs
        si-insert-waitcnts verify-machineinstrs
        si-insert-waitcnts,post-RA-hazard-rec
        si-load-store-opt verify-machineinstrs
        si-lower-control-flow
        si-lower-control-flow amdgpu-remove-redundant-endcf
        si-lower-sgpr-spills amdgpu-spill-sgpr-to-vgpr=true
        si-lower-sgpr-spills,greedy,si-lower-wwm-copies,virt-reg-rewriter,prolog-epilog
        si-memory-legalizer
        si-mode-register
        si-opt-vgpr-liverange,phi-node-elimination
        si-post-ra-16bit-mov-folding
        si-pre-allocate-wwm-regs amdgpu-prealloc-sgpr-spill-vgprs
        si-shrink-instructions debugify-and-strip-all-safe verify-machineinstrs
    """),
    ("ARM", "passes"): pipelines("""
        arm-prera-ldst-opt
        post-RA-sched
    """),
    ("ARM", "run-pass"): pipelines("""
        arm-cp-islands
        arm-cp-islands verify-machine-dom-info
        arm-prera-ldst-opt
        arm-pseudo
        arm-pseudo float-abi=hard
        block-placement force-loop-cold-block
        branch-folder
        live-debug-values
        liveintervals,two-address-instruction
        reg-bank-select debugify-and-strip-all-safe=0
        register-coalescer
        register-coalescer verify-coalescing
    """),
    ("Mips", "run-pass"): pipelines("""
        mips-delay-slot-filler
        mips-micromips-reduce-size
        register-coalescer verify-coalescing
    """),
    ("RISCV", "passes"): pipelines("""
        init-undef,verify enable-subreg-liveness
    """),
    ("RISCV", "run-pass"): pipelines("""
        branch-relaxation
        finalize-isel riscv-v-vector-bits-min=128
        greedy,virt-reg-rewriter,stack-slot-coloring
        init-undef
        init-undef enable-subreg-liveness
        legalizer code-model=small
        liveintervals,riscv-insert-vsetvli
        liveintervals,two-address-instruction,register-coalescer verify-coalescing
        machine-cp mcp-use-is-copy-instr
        mir-strip-debug,machine-outliner mir-strip-debugify-only=0 verify-machineinstrs
        phi-node-elimination,register-coalescer,riscv-insert-vsetvli
        post-ra-pseudos,riscv-move-merge
        riscv-copyelim
        riscv-expand-pseudo-pre-ra
        riscv-fold-mem-offset
        riscv-insert-vsetvli
        riscv-load-store-opt
        riscv-merge-base-offset
        riscv-prelegalizer-combiner denormal-fp-math=ieee
        riscv-vmv0-elimination
    """),
    ("X86", "passes"): pipelines("""
        dead-mi-elimination
        fentry-insert
        fixup-statepoint-caller-saved fixup-allow-gcptr-in-csr=false
        implicit-null-checks
        machine-sink
        opt-phis
        process-implicit-defs
        process-implicit-defs,unreachable-mbb-elimination
        register-coalescer O0
        register-coalescer enable-subreg-liveness verify-coalescing
        require<live-intervals>,phi-node-elimination verify-each
        require<live-intervals>,phi-node-elimination,two-address-instruction verify-each
        require<live-intervals>,two-address-instruction
        require<profile-summary>,function(machine-function(block-placement)) O3
        require<profile-summary>,function(machine-function(branch-folder<enable-tail-merge>))
        require<profile-summary>,function(machine-function(x86-fixup-leas))
        require<slot-indexes>,early-machinelicm
        reset-machine-function emit-call-site-info
        stack-coloring
        x86-cf-opt
        x86-domain-reassignment
        x86-insert-x87-wait
        x86-prelegalizer-combiner-pass
    """),
    ("X86", "run-pass"): pipelines("""
        X86-postlegalizer-combiner
        block-placement emit-call-site-info tail-dup-placement-threshold=4
        block-placement profile-likely-prob=80
        branch-folder
        branch-folder O3
        early-machinelicm hoist-const-stores
        early-tailduplication tail-dup-pred-size=3 tail-dup-succ-size=3
        fixup-statepoint-caller-saved
        fixup-statepoint-caller-saved fixup-allow-gcptr-in-csr=false
        greedy O3
        greedy stress-regalloc=2 verify-regalloc
        implicit-null-checks
        liveintervals,phi-node-elimination
        liveintervals,phi-node-elimination verify-machineinstrs
        liveintervals,two-address-instruction
        machine-cse
        machine-scheduler verify-misched
        machine-sink machine-sink-load-instrs-threshold=2
        machinelicm
        opt-phis
        postmisched enable-post-misched
        process-implicit-defs
        reg-bank-select,instruction-select
        register-coalescer O0 verify-coalescing
        register-coalescer enable-subreg-liveness verify-coalescing
        register-coalescer verify-coalescing
        scavenger-test
        shrink-wrap
        stack-coloring
        stack-coloring no-stack-coloring=false
        tailduplication tail-dup-pred-size=1 tail-dup-succ-size=1
        x86-cf-opt
        x86-domain-reassignment
        x86-fast-pre-tile-config,regallocfast,x86-fast-tile-config
        x86-fixup-leas
        x86-flags-copy-lowering x86-enable-apx-for-relocation=true
        x86-fp-stackifier O2
        x86-optimize-leas
        x86-return-thunks
    """),
}

# Extra llc switches observed on GlobalISel assembly and early IR captures.
IR_SWITCHES = {
    "AArch64": frozenset("""
        aarch64-elf-ldtls-generation=1 aarch64-enable-atomic-cfg-tidy=0 aarch64-enable-collect-loh=0
        aarch64-enable-collect-loh=false aarch64-enable-gisel-sve aarch64-enable-gisel-sve=1
        aarch64-enable-gisel-sve=true aarch64-enable-sink-fold=true aarch64-min-jump-table-entries=1
        aarch64-min-jump-table-entries=4 aarch64-neon-syntax=apple arm64ec-generate-thunks=false
        asm-verbose=false code-model=tiny disable-expand-reductions enable-machine-outliner fast-isel=0
        force-legal-indexing relocation-model=pic relocation-model=static tailcallopt
        trap-unreachable=false use-constant-int-for-fixed-length-splat=false
        use-constant-int-for-scalable-splat
    """.split()),
    "AMDGPU": frozenset("""
        amdgpu-codegenprepare-disable-idiv-expansion amdgpu-codegenprepare-mul24=0
        amdgpu-enable-delay-alu=0 amdgpu-enable-lower-module-lds=0 amdgpu-enable-vopd=0
        amdgpu-ir-lower-kernel-arguments=0 amdgpu-memcpy-loop-unroll=2 amdgpu-xnack=false fast-isel=0
        mem-intrinsic-expand-size=3 mem-intrinsic-expand-size=35 regbankselect-fast regbankselect-greedy
        show-mc-encoding stress-regalloc=10
    """.split()),
    "ARM": frozenset("""
        enable-arm-gisel-bigendian float-abi=hard
    """.split()),
    "Mips": frozenset("""
        relocation-model=pic
    """.split()),
    "RISCV": frozenset("""
        fast-isel=0 target-abi=ilp32 target-abi=ilp32f target-abi=lp64
    """.split()),
    "X86": frozenset("""
        enable-new-pm fast-isel=0 relocation-model=pic trap-unreachable
    """.split()),
}


def switches(options, exclude):
    return sorted(key if value is None else key + "=" + value
                  for key, value in options.items() if key not in exclude)


def ir_capture(target, options, cuts):
    """Recognize final assembly and the generic pass stops used by IR tests."""
    if not cuts:
        return True
    if len(cuts) != 1:
        return False
    cut, = cuts
    stage = options[cut]
    if cut == "stop-before":
        return stage == "legalizer"
    return stage in ("ir-translator", "legalizer", "localizer") or stage in {
        "AArch64": ("aarch64-prelegalizer-combiner", "aarch64-postlegalizer-combiner"),
        "AMDGPU": (gisel.BANK_LEGALIZE,),
        "RISCV": ("riscv-prelegalizer-combiner",),
    }.get(target, ())


def snapshot_flags(tokens, mir, *, fixture=None):
    """Recognize diagnostic-only LLVM pipelines. No free-form pass lists."""
    require(tokens[:1] == ["llc"] and tokens.count("%s") == 1, "expected llc fixture")
    merged = tokens[-1:] == ["2>&1"]
    stdin = "<" in tokens
    args = iter(tokens[1:-1] if merged else tokens[1:])
    flags, options, controls = [], {}, set()
    output = False
    for arg in args:
        if arg == "<":
            require(next(args, "") == "%s", "expected stdin fixture")
            continue
        if arg == "%s":
            continue
        if arg == "-o":
            require(not output and next(args, "") == "-", "expected stdout")
            output = True
            continue
        match = re.fullmatch(r"--?([a-zA-Z0-9-]+)(?:=(.+))?", arg)
        require(match, "unsupported snapshot argument")
        key, value = match.groups()
        flags.append(arg)
        if key in ("mtriple", "run-pass", "passes") and value is None:
            value = next(args, "")
            flags.append(value)
        require(key not in options or key == "mattr", "duplicate snapshot argument")
        if key in ("mtriple", "mcpu", "mattr", "O0", "O1", "O2", "O3", "global-isel", "global-isel-abort"):
            gisel.codegen_option(key, value, iter(()))
        elif key in ("verify-machineinstrs", "enable-cse-in-legalizer", "regbankselect-greedy",
                     "regbankselect-fast", "amdgpu-global-isel-new-legality", "amdhsa-code-object-version",
                     "float-abi", "code-model"):
            require(gisel.control_option(key, value, controls), "invalid snapshot control")
        elif key == "disable-gisel-legality-check":
            require(value is None, "expected bare legality switch")
        elif key == "allow-ginsert-as-artifact":
            require(value == "0", "expected disabled G_INSERT artifact")
        elif key == "pass-remarks-missed":
            require(value in ("gisel", "gisel*", "gisel.*"), "unsupported pass remark filter")
        elif key == "relocation-model":
            require(value in ("pic", "ropi", "static"), "unsupported relocation model")
        elif key in ("simplify-mir", "verify-each"):
            require(value is None, "expected bare " + key)
        elif key == "amdgpu-atomic-optimizer-strategy":
            require(value in ("DPP", "None"), "unsupported atomic strategy")
        # All remaining switches must match a literal profile below. In
        # particular, accepting a switch in gisel.options is insufficient.
        options[key] = value
    triple = options.get("mtriple", "")
    if not triple and fixture is not None and fixture.is_file():
        # Select a compiler from the original embedded module. Never synthesize
        # a -mtriple flag or guess a target from the host or fixture directory.
        source = fixture.read_text()
        if not mir:
            triple = gisel.target_fields(source)["triple"]
        elif YAML_START.match(source.removeprefix("\ufeff")):
            triple = gisel.target_fields(source, indicators=True)["triple"]
    target = gisel.ir_backend(triple.partition("-")[0])
    require(target, "expected diagnostic target")
    base = {"mtriple", "mattr"}
    levels = {"O0", "O1", "O2", "O3"}
    require(len(options.keys() & levels) <= 1, "multiple optimization levels")
    if mir:
        require(not stdin, "expected MIR file")
        if options.get("passes") == "print<gisel-value-tracking>":
            require(target in ("AArch64", "AMDGPU") and merged and
                    (options.get("filetype") == "null" and not output or output and "filetype" not in options)
                    and options.keys() <= base | {"passes", "filetype"}, "unsupported analysis printer")
        else:
            manager = "passes" if "passes" in options else "run-pass"
            stage = options.get(manager)
            if "x" in options:
                require(options["x"] == "mir", "expected MIR language")
            extra = switches(options, base | {manager, "mcpu", "simplify-mir", "x"})
            if (stage, *extra) in MIR_PIPELINES.get((target, manager), ()):
                require(output and not merged, "expected stdout snapshot")
                return target, flags, merged, stdin
            allowed = base | {"O0", manager, "mcpu", "relocation-model", "simplify-mir"}
            if manager == "run-pass" and stage in ("legalizer", "reg-bank-select", "regbankselect",
                                                    "instruction-select"):
                allowed.update(mir_controls(target, stage))
            elif target == "AMDGPU" and stage == gisel.BANK_SELECT + "," + gisel.BANK_LEGALIZE:
                if manager == "passes":
                    allowed.add("verify-each")
            else:
                require(stage in MIR_SNAPSHOTS.get((target, manager), ()), "unsupported snapshot pass")
                if stage in ("aarch64-prelegalizer-combiner", "aarch64-postlegalizer-lowering", "load-store-opt"):
                    allowed.update(("global-isel", "global-isel-abort"))
                if stage == "block-placement":
                    allowed.add("O3")
                if stage == "machine-cp":
                    allowed.add("O1")
            require(merged == ("pass-remarks-missed" in options), "unexpected diagnostic stream")
            if merged and not output:
                require(options.get("filetype") == "null", "expected null remark output")
                allowed.add("filetype")
            else:
                require(output, "expected stdout snapshot")
            require(options.keys() <= allowed, "unsupported MIR snapshot")
    else:
        cuts = options.keys() & {"stop-after", "stop-before"}
        if ir_capture(target, options, cuts):
            common = base | cuts | levels | {"mcpu", "global-isel", "global-isel-abort", "verify-machineinstrs"}
            require("global-isel" in options and not merged and (stdin or output), "expected GlobalISel stdout")
            require(set(switches(options, common)) <= IR_SWITCHES.get(target, set()), "unsupported IR switch")
            return target, flags, merged, stdin
        require(len(cuts) == 1 and "global-isel" in options and
                options.keys() <= base | cuts | {"O0", "global-isel", "global-isel-abort",
                                                 "amdgpu-atomic-optimizer-strategy"}, "unsupported IR capture")
        cut = next(iter(cuts))
        stage = options[cut]
        require(stage == "instruction-select" or cut == "stop-after" and (
            stage in ("reg-bank-select", "regbankselect", "finalize-isel")
            or target == "AArch64" and stage == "aarch64-expand-pseudo"
            or target == "AMDGPU" and stage == "si-memory-legalizer"), "unsupported snapshot cut")
        require(target == "AMDGPU" or "amdgpu-atomic-optimizer-strategy" not in options,
                "unexpected atomic target")
    return target, flags, merged, stdin


def diagnostic_targets(report):
    if report.get("_sandboxChecks") and "_tools" not in report:
        return {*compilers.TARGETS, *(t + "-assert" for t in compilers.TARGETS)}
    manifest = report.get("_tools")
    targets = manifest.get(report.get("patchedTree")) if isinstance(manifest, dict) else None
    return targets if isinstance(targets, dict) and "FileCheck" in targets else None


def diagnostic_tools(report, target, path):
    revision = report["patchedTree"]
    if "_tools" in report:
        binary = live_ir.trusted_tool(report, revision, target)
        checker = live_ir.trusted_tool(report, revision, "FileCheck")
        require(binary.get("version") == checker.get("version"), "llc and FileCheck versions differ")
        return binary, checker
    binary = compilers.compiler(revision, target.removesuffix("-assert"), path.parent,
                                assertions=target.endswith("-assert"))
    def isolated(tool):
        return dict(revision=revision, path=str(tool), sha256=gisel.sha(tool), sandboxed=True)
    return isolated(binary), isolated(binary.with_name("FileCheck"))


def diagnostic_argv(tool, path, args):
    if not tool.get("sandboxed"):
        return [tool["path"], *args]
    name = "/" + Path(tool["path"]).name
    fixture = "/test" + path.suffix
    return [*compilers.sandbox(), "--ro-bind", tool["path"], name, "--ro-bind", str(path), fixture,
            "--chdir", "/tmp", "--", name, *(fixture if a == str(path) else a for a in args)]


def snapshot_test(report, run, path):
    """Attach FileCheck evidence to an unsupported RUN, preserving the proof gap."""
    if not report or not path or not (targets := diagnostic_targets(report)):
        return
    try:
        recipe = snapshot_flags(gisel.llc_tokens(run["command"]), path.suffix == ".mir", fixture=path)
        from live_pr import filecheck_prefixes
        filecheck_prefixes(run["command"], discover=True)
    except ValueError:
        return
    if recipe[0] in targets:
        reason, stage, kind = run.get("reason"), run.get("stage"), run.get("failureKind")
        diagnostic_test(report, run, path, snapshot=recipe)
        if kind and stage == "build":
            if "failureKind" in run:
                run["diagnosticFailureKind"] = run["failureKind"]
            run["failureKind"] = kind
        if run.get("stage") == "diagnostic regression" and reason:
            run["reason"] = reason + "; " + run["reason"]
            if stage:
                run["stage"] = stage


def diagnostic_test(report, run, path, *, negative=False, snapshot=None):
    """Replay allowlisted fixtures with the patched tool pair only."""
    import shlex
    from live_pr import filecheck_prefixes

    path = path.absolute()
    if run.get("stage") == "diagnostic regression":
        run.pop("stage")
    for field in ("regression", "compiler", "fileCheck", "compilerExit", "fileCheckExit", "fileCheckInputSHA256",
                  "passCompatibility", "argv", "failureKind", "diagnosticFailureKind"):
        run.pop(field, None)
    targets = diagnostic_targets(report)
    if not targets:
        return
    step = "diagnostic command"
    kind = "RUN_COMMAND"
    try:
        cmd = run["command"]
        checks = [s for s in shlex.split(cmd.partition("|")[2])[1:] if s != "%s"]
        # Check -D uses against the fixture, not a substring of a prefix name.
        source = path.read_text() if any(s.startswith("-D") for s in checks) else None
        prefixes = filecheck_prefixes(cmd, source)
        if report.get("_sandboxChecks"):
            from live_pr import check_directive
            find = check_directive(prefixes.split(","))
            if not any(find(line) for line in (source or path.read_text()).splitlines()):
                return
        stdin = False
        if snapshot:
            target, flags, merged, stdin = snapshot
        elif negative:
            target, flags, merged = negative_flags(cmd, path.suffix == ".mir")
        else:
            target, flags, merged = diagnostic_command(gisel.llc_tokens(cmd), run["reason"])
        if target.endswith("-assert") and target not in targets:
            run["regression"] = "NO_ASSERT_BUILD"
            return
        step, kind = "diagnostic tools", "TOOLCHAIN"
        binary, checker = diagnostic_tools(report, target, path)
        run.update(compiler=binary, fileCheck=checker)
        step, kind = "diagnostic llc", "LLC_ERROR"
        argv = diagnostic_argv(binary, path, [*flags, "-" if stdin else str(path), "-o", "-"])
        output = gisel.run_compatible(argv, run, negative=negative,
                                     input=path.read_bytes() if stdin else None, stdout=subprocess.PIPE, timeout=90,
                                     stderr=subprocess.STDOUT if merged else subprocess.PIPE, cwd=path.parent)
        run["compilerExit"] = output.returncode
        errors = output.stdout if merged else output.stderr or b""
        kind = gisel.llc_failure(errors, path.suffix == ".mir")
        if negative:
            if output.returncode != 1:
                check_exit(output, step)
                raise ValueError("expected llc failure but compilation succeeded")
            require(not re.search(rb"LLVM ERROR:|PLEASE submit a bug report|Stack dump:|Assertion .*failed",
                                  output.stdout), "fatal llc error instead of expected diagnostic")
        else:
            check_exit(output, step)
        if warning := gisel.ignored_subtarget(errors):
            raise ValueError("unrecognized llc subtarget: " + warning)
        require(output.stdout.strip(), "empty diagnostic llc output")
        step, kind = "FileCheck", "FILECHECK_ERROR"
        run["fileCheckInputSHA256"] = hashlib.sha256(output.stdout).hexdigest()
        result = subprocess.run(diagnostic_argv(checker, path, [str(path), *checks]), input=output.stdout,
                                capture_output=True, cwd=path.parent, timeout=90)
        run["fileCheckExit"] = result.returncode
        if result.returncode == 1:
            kind = "FILECHECK_MISMATCH"
        check_exit(result, step)
        run["regression"] = "PASSED"
        if negative:
            run["reason"] = "expected llc failure and FileCheck diagnostics confirmed"
    except (OSError, subprocess.SubprocessError) as exc:
        run.update(status="TOOL_ERROR", stage="diagnostic regression", failureKind=kind, reason=f"{step}: {exc}")
    except ValueError as exc:
        run.update(status="TOOL_ERROR", stage="diagnostic regression", failureKind=kind, reason=str(exc))
