"""Compare GlobalISel snapshots across builds or pass boundaries."""
from collections import Counter
from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
from urllib.parse import quote

import combiner_rules
from mir import REGISTER, TYPE, Invalid, Unsupported, read_rewrite
from slices import check_p0_layout, check_vector_indices, is_amdgpu, lower_instructions, memory_change, project
from target import DOCUMENT, LITERAL, literal_indent, byte_order, same_target, subtargets, target_fields, yaml_breaks
from worker import BIN, require
from verdict import summary

# Parse lit data, never execute a RUN string. In particular no plugins, response
# files, arbitrary pass pipelines, redirections or output paths from a PR.
TARGET_OPTIONS = {"mtriple", "mcpu", "mattr", "target-abi"}
DENORMAL = {"ieee", "dynamic", "preserve-sign", "positive-zero"}
CODEGEN_VALUES = {
    "global-isel-abort": {"0", "1", "2"},
    "frame-pointer": {"all", "non-leaf", "non-leaf-no-reserve", "none", "reserved"},
    "denormal-fp-math": DENORMAL,
    "denormal-fp-math-f32": DENORMAL,
    "enable-machine-outliner": {None, "always", "never", "optimistic-pgo", "conservative-pgo"},
    "amdgpu-lower-module-lds-strategy": {"table", "module", "kernel", "hybrid"},
    "aarch64-neon-syntax": {"apple", "generic"},
}


def decimal_value(value, bits):
    return value and re.fullmatch("[0-9]{1,19}", value) and int(value) < 2**bits


def codegen_option(key, value, it):
    if key in TARGET_OPTIONS:
        value = value or next(it, "")
        if key == "mattr":
            features = [f for f in value.split(",") if f]
            valid = features and all(re.fullmatch(r"[+-]?[a-zA-Z0-9_][a-zA-Z0-9_.-]*", f)
                                     and f != "help" for f in features)
        else:
            valid = re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_.-]*", value) and value != "help"
    elif key in CODEGEN_VALUES:
        choices = CODEGEN_VALUES[key]
        if value is None and None not in choices:
            value = next(it, "")
        valid = value in choices
    elif key == "aarch64-min-jump-table-entries":
        value = value or next(it, "")
        valid = decimal_value(value, 32)
    elif key == "global-isel":
        require(value in (None, "true", "1"), "disabled GlobalISel")
        valid = True
    elif key in ("O0", "O1", "O2", "O3"):
        valid = value is None
    else:
        raise ValueError("unsupported option " + key)
    require(valid, "invalid " + key)
    return "-" + key + ("=" + value if value else "")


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


def llc_tokens(line):
    # Parse only the compiler side. The FileCheck options have their own parser.
    return shlex.split(re.sub(r"<(?=[ \t]*%s)", " < ", line.partition("|")[0]))


def expected_failure(command):
    tokens = llc_tokens(command)
    return tokens[:2] == ["not", "llc"] or tokens[:3] == ["not", "--crash", "llc"]


def run_lines(text):
    text = text.removeprefix("\ufeff")
    commands = "\n".join(re.findall(r"^[ \t]*[;#][ \t]*RUN:[ \t]*(.*)", yaml_breaks(text), re.M))
    return re.sub(r"\\[ \t]*\n", " ", commands).split("\n")


def runs(text, mir=False, *, filecheck=False):
    if mir:
        key = r"(?:run-pass|passes)" if filecheck else "run-pass"
        pattern = re.compile(r"--?" + key + r"(?:=.*)?")
    else:
        pattern = re.compile(r"--?global-isel(?:=(?:true|1))?")
    for line in run_lines(text):
        try:
            tokens = llc_tokens(line)
        except ValueError:
            # Keep malformed candidates visible. options() will diagnose this
            # RUN separately without discarding its well-formed siblings.
            tokens = line.partition("|")[0].replace('"', '').replace("'", "").split()
        if any(pattern.fullmatch(token) for token in tokens):
            yield line.strip()


# Reading an expectation never authorizes llc replay.
COMBINERS = {owner + suffix: stage for stage, owner in combiner_rules.OWNERS.items()
             for suffix in ("-only-enable-rule", "-disable-rule")}
RUN_RULES = {
    "aarch64-prelegalizer-combiner": {"load_and_mask"},
    "aarch64-postlegalizer-combiner": {"simplify_demanded_bits", "bitfield_extract_from_and"},
    "amdgpu-postlegalizer-combiner": {"simplify_demanded_bits"},
}
# The only observed multi-rule filters. Do not infer arbitrary lists
# from the presence of individual names.
CHECK_RULES = {
    "amdgpu-postlegalizer-combiner": {"simplify_demanded_bits,intrinsic_demanded_bits"},
    "aarch64-prelegalizer-combiner": {
        "match_addos_saddo,match_addos_uaddo", "mulo_by_0_umulo,mulo_by_0_smulo",
        "mulo_by_2_umulo,mulo_by_2_smulo",
    },
    "aarch64-postlegalizer-combiner": {"mutate_anyext_to_zext_icmp,mutate_anyext_to_zext_fcmp"},
}


def replay_rule(key, value):
    return key.endswith("-only-enable-rule") and value in RUN_RULES.get(COMBINERS[key], ())


def rule_target(stage, arch, rule):
    if stage.startswith("amdgpu-"):
        return is_amdgpu(arch)
    if stage.startswith("riscv-"):
        return arch in ("riscv32", "riscv64")
    if stage.lower().startswith("x86-"):
        return check_backend(arch) == "x86"
    return arch in ("aarch64", "arm64") or (
        rule in ("load_or_combine", "load_and_mask") and arch in ("arm64eb", "aarch64_be"))


# Target and pipeline controls exercised by the LLVM GlobalISel tests.
# Preserve the exact option at the compiler boundary. Never forward paths,
# pipeline fragments or arbitrary strings via these controls.
BOOLEAN = (None, "true", "false", "0", "1")
BOOL_CONTROLS = frozenset("""
verify-machineinstrs enable-cse-in-ir-translator enable-misched
amdgpu-enable-delay-alu amdgpu-codegenprepare-idiv-expansion
amdgpu-bypass-slow-div amdgpu-codegenprepare-disable-idiv-expansion
amdgpu-codegenprepare-disable-fdiv-expansion amdgpu-enable-vopd
amdgpu-global-isel-new-legality amdgpu-enable-lower-module-lds
amdgpu-codegenprepare-mul24 amdgpu-load-store-vectorizer
disable-promote-alloca-to-vector disable-promote-alloca-to-lds aarch64-enable-gisel-sve
lower-interleaved-accesses aarch64-use-featcpa-codegen
aarch64-enable-atomic-cfg-tidy aarch64-enable-sink-fold
enable-new-pm force-legal-indexing debugify-and-strip-all-safe show-mc-encoding enable-cse-in-legalizer
use-constant-int-for-fixed-length-splat use-constant-int-for-scalable-splat
enable-arm-gisel-bigendian emulated-tls disable-expand-reductions cgp-delete-phis
aarch64-postlegalizer-consecutive-memops amdgpu-dpp-combine amdgpu-mfma-vgpr-form
amdgpu-ir-lower-kernel-arguments amdgpu-enable-remove-incompatible-functions
amdgpu-xnack amdgpu-vgpr-index-mode
aarch64-elf-ldtls-generation aarch64-enable-ccmp aarch64-stress-ccmp
aarch64-enable-collect-loh aarch64-redzone arm64ec-generate-thunks
amdgpu-codegenprepare-fdiv-expansion amdgpu-enable-object-linking
amdgpu-enable-uniform-intrinsic-combine amdgpu-sdwa-peephole
asm-verbose disable-strictnode-mutation enable-ipra enable-post-misched
misched-cluster tailcallopt trap-unreachable
""".split())
CONTROL_VALUES = {
    "relocation-model": {"static", "pic", "ropi", "rwpi", "ropi-rwpi"},
    "code-model": {"tiny", "small", "medium", "large"},
    "fast-isel": {"0", "false"},
    "tls-size": {"12", "24", "32", "48"},
    "float-abi": {"hard", "soft"},
    "amdgpu-atomic-optimizer-strategy": {"None", "DPP"},
    "amdhsa-code-object-version": {"4", "6"},
    "regbankselect-fast": {None},
    "regbankselect-greedy": {None},
}


def control_option(key, value, seen):
    if key in BOOL_CONTROLS:
        valid = value in BOOLEAN
    elif key in CONTROL_VALUES:
        valid = value in CONTROL_VALUES[key]
    elif key in ("amdgpu-assume-dynamic-stack-object-size", "stress-regalloc"):
        valid = decimal_value(value, 32)
    else:
        return False
    group = "regbankselect" if key.startswith("regbankselect-") else key
    require(valid and group not in seen, "invalid or repeated " + group)
    seen.add(group)
    return True


# Both boundaries of each pass have the same legalization state.
# RegBankSelect and later stages are not generic unbanked endpoints.
BANK_SELECT = "amdgpu-reg-bank-select"
BANK_LEGALIZE = "amdgpu-reg-bank-legalize"
BANKED_CUTS = {BANK_LEGALIZE, "after-" + BANK_SELECT, "after-" + BANK_LEGALIZE}
PRE_LEGALIZER = {
    "localizer", "aarch64-prelegalizer-combiner", "aarch64-O0-prelegalizer-combiner",
    "riscv-prelegalizer-combiner", "riscv-O0-prelegalizer-combiner", "amdgpu-prelegalizer-combiner",
    "x86-prelegalizer-combiner", "mips-prelegalizer-combiner",
}
POST_LEGALIZER = {
    "aarch64-postlegalizer-combiner", "aarch64-postlegalizer-lowering", "amdgpu-postlegalizer-combiner",
    "amdgpu-global-isel-divergence-lowering", "riscv-postlegalizer-combiner",
    "X86-postlegalizer-combiner", "mips-postlegalizer-combiner",
}


def ir_backend(arch):
    """Map LLVM triple spellings to build targets, preserving the original compiler arguments."""
    if arch in ("aarch64", "arm64", "arm64ec", "arm64e", "arm64_32", "aarch64_32",
                "aarch64_be", "arm64eb", "aarch64_lfi"):
        return "AArch64"
    if arch in ("riscv32", "riscv64"):
        return "RISCV"
    if arch in ("x86_64", "amd64", "x86_64h", "x86_64_lfi") or re.fullmatch(r"i[3-9]86", arch):
        return "X86"
    if re.fullmatch(r"(?:arm|thumb)(?:eb)?(?:v[4-9][a-z0-9.]*)?", arch):
        return "ARM"
    if arch in ("mips", "mipsel", "mipseb", "mips64", "mips64el", "mips64eb",
                "mipsallegrex", "mipsallegrexel", "mipsisa32r6", "mipsisa32r6el", "mipsr6", "mipsr6el",
                "mipsisa64r6", "mipsisa64r6el", "mips64r6", "mips64r6el",
                "mipsn32", "mipsn32el", "mipsn32r6", "mipsn32r6el"):
        return "Mips"
    if is_amdgpu(arch):
        return "AMDGPU"


# These new-PM forms describe the expected output only. Match the whole
# pipeline, including its prerequisites, before identifying the MIR stage.
PROFILE = "require<profile-summary>,function(machine-function({}))"
LIBCALL = "require<libcall-lowering-info>,function(machine-function({}))"
INTERVALS = "require<live-intervals>,"
LEGACY_SEQUENCES = {
    "liveintervals,two-address-instruction": "amd",
    "greedy,amdgpu-mark-last-scratch-load": "amd",
    "greedy,virt-reg-rewriter": "arm arm32",
    "liveintervals,si-lower-control-flow": "amd",
    "machine-outliner,aarch64-ptrauth": "arm",
    "process-implicit-defs,unreachable-mbb-elimination": "x86",
    "prolog-epilog,machine-outliner": "arm arm32",
    "stack-protector,prolog-epilog": "arm32",
    "register-coalescer,regallocbasic,virt-reg-rewriter": "x86",
}
CHECK_PIPELINES = {
    PROFILE.format("branch-folder<enable-tail-merge>"): ("arm x86", "branch-folder"),
    "greedy<wwm>": ("amd", "greedy"),
    "greedy<sgpr>": ("amd", "greedy"),
    "greedy<vgpr>": ("amd", "greedy"),
    "greedy<sgpr>,virt-reg-rewriter": ("amd", "greedy,virt-reg-rewriter"),
    "greedy<sgpr>,virt-reg-rewriter<no-clear-vregs>": ("amd", "greedy,virt-reg-rewriter"),
    "require<slot-indexes>,early-machinelicm": ("x86", "early-machinelicm"),
    "require<slot-indexes>,si-pre-emit-peephole,require<slot-indexes>": ("amd", "si-pre-emit-peephole"),
    "machine-function(verify)": ("amd", "verify"),
    "machine-sink<enable-sink-fold>": ("arm", "machine-sink"),
    PROFILE.format("instruction-select"): ("arm", "instruction-select"),
    PROFILE.format("block-placement"): ("arm x86", "block-placement"),
    PROFILE.format("block-placement<tail-merge>"): ("amd", "block-placement"),
    PROFILE.format("x86-fixup-bw-insts"): ("x86", "x86-fixup-bw-insts"),
    PROFILE.format("x86-fixup-leas"): ("x86", "x86-fixup-leas"),
    LIBCALL.format("aarch64-prelegalizer-combiner"): ("arm", "aarch64-prelegalizer-combiner"),
    LIBCALL.format("aarch64-O0-prelegalizer-combiner"): ("arm", "aarch64-O0-prelegalizer-combiner"),
    INTERVALS + "two-address-instruction": ("amd x86", "two-address-instruction"),
    INTERVALS + "phi-node-elimination": ("amd x86", "phi-node-elimination"),
    INTERVALS + "phi-node-elimination,two-address-instruction": ("amd x86", "phi-node-elimination,two-address-instruction"),
    INTERVALS + "require<virtregmap>,si-lower-wwm-copies": ("amd", "si-lower-wwm-copies"),
    INTERVALS + "si-lower-control-flow": ("amd", "si-lower-control-flow"),
    "function(machine-function(machine-sink))": ("amd", "machine-sink"),
    "mir-debugify,function(machine-function(machine-sink)),mir-strip-debug": ("x86", "machine-sink"),
}


def check_backend(arch):
    if is_amdgpu(arch):
        return "amd"
    if arch in ("aarch64", "arm64"):
        return "arm"
    if re.fullmatch(r"(?:arm|thumb)(?:eb)?(?:v[4-9][a-z0-9.]*)?", arch):
        return "arm32"
    if re.fullmatch(r"x86_64|i[3-6]86", arch):
        return "x86"
    return ""


# MIR FileCheck only. Each entry requires one of the listed passes in the
# pipeline and an observed argument (None is the bare switch). These settings
# neither change the supported value models nor authorize compiler replay.
MIR_CONTROLS = {
    "late-remat-update-threshold": ("register-coalescer", {"0", "1"}),
    "enable-pipeliner": ("pipeliner", {None}),
    "pipeliner-enable-copytophi": ("pipeliner", {"0", "1"}),
    "pipeliner-max-mii": ("pipeliner", {"100", "256"}),
    "amdgpu-lirp-reschedule": ("machine-scheduler", {"false", "true"}),
    "misched-only-block": ("machine-scheduler", {"1", "2"}),
    "misched-cutoff": ("machine-scheduler", {"1"}),
    "precompute-phys-liveness": ("two-address-instruction", {None}),
    "verify-cfiinstrs": ("cfi-instr-inserter", {None}),
    "opt-bisect-limit": ("postra-machine-sink", {"0"}),
    "aarch64-enable-ptrue-coalescing": ("aarch64-ptrue-coalesce", {None, "false"}),
    "aarch64-enable-subreg-liveness-tracking": ("greedy init-undef register-coalescer", {None, "false", "true"}),
    "aarch64-load-store-renaming": ("aarch64-ldst-opt", {"false", "true"}),
    "aarch64-search-limit": ("machine-combiner", {"2"}),
    "aarch64-split-sve-objects": ("prolog-epilog", {None}),
    "aarch64-stack-hazard-in-non-streaming": ("prolog-epilog", {None}),
    "aarch64-stack-hazard-size": ("greedy prolog-epilog", {"0", "1024"}),
    "aarch64-streaming-hazard-size": ("prolog-epilog", {"1024"}),
    "aarch64-sve-vector-bits-max": ("aarch64-ldst-opt", {"128"}),
    "aarch64-sve-vector-bits-min": ("aarch64-ldst-opt", {"128"}),
    "acc-max-width": ("machine-combiner", {"2"}),
    "acc-min-depth": ("machine-combiner", {"100"}),
    "amdgpu-anti-hints": ("amdgpu-pre-ra-optimizations", {"false"}),
    "amdgpu-anti-hints-for-addr": ("amdgpu-pre-ra-optimizations", {"true"}),
    "amdgpu-anti-hints-for-va-vdst": ("amdgpu-pre-ra-optimizations", {"true"}),
    "amdgpu-anti-hints-rules": ("amdgpu-pre-ra-optimizations", {
        "mem-addr-war", "mfma-war", "mfma-waw", "none", "swmmac-war-index", "trans-war",
        "va-vdst-war", "wmma-war-ab", "wmma-war-ab,trans-war,mem-addr-war", "wmma-waw",
    }),
    "amdgpu-barrier-signal-wait-latency": ("machine-scheduler", {"0", "30"}),
    "amdgpu-block-carried-latency": ("machine-scheduler", {"all", "fence"}),
    "amdgpu-disable-unclustered-high-rp-reschedule": ("machine-scheduler", {None}),
    "amdgpu-expert-scheduling-mode": ("si-insert-waitcnts", {None, "true"}),
    "amdgpu-igrouplp-exact-solver": ("machine-scheduler", {None}),
    "amdgpu-prealloc-sgpr-spill-vgprs": ("si-pre-allocate-wwm-regs", {None}),
    "amdgpu-remove-redundant-endcf": ("si-lower-control-flow", {None}),
    "amdgpu-rewrite-mfma-form-sched-stage": ("machine-scheduler", {"true"}),
    "amdgpu-s-branch-bits": ("branch-relaxation", {"5"}),
    "amdgpu-sched-strategy": ("machine-scheduler postmisched", {"coexec", "max-ilp"}),
    "amdgpu-spill-sgpr-to-vgpr": ("prolog-epilog si-lower-sgpr-spills", {"0", "true"}),
    "amdgpu-spill-vgpr-to-agpr": ("prolog-epilog", {"0", "1", "true"}),
    "amdgpu-stress-agpr": ("machine-scheduler", {"8"}),
    "amdgpu-stress-vgpr": ("machine-scheduler", {"18", "3"}),
    "amdgpu-use-amdgpu-trackers": ("machine-scheduler", {None}),
    "debug-entry-values": ("none", {None}),
    "early-ifcvt-max-region-instrs": ("early-ifcvt", {"12", "3"}),
    "emit-call-site-info": ("aarch64-expand-pseudo block-placement none reset-machine-function", {None}),
    "enable-early-ifcvt-data-dependent": ("early-ifcvt", {None}),
    "enable-spill-copy-elim": ("machine-cp", {None}),
    "enable-subreg-liveness": ("aarch64-post-coalescer aarch64-srlt-define-superregs "
                               "arm-low-overhead-loops init-undef machine-scheduler register-coalescer", {None}),
    "enable-tail-merge": ("branch-folder", {None}),
    "fixup-allow-gcptr-in-csr": ("fixup-statepoint-caller-saved", {"false"}),
    "force-loop-cold-block": ("block-placement", {None}),
    "force-streaming": ("aarch64-post-coalescer machine-scheduler", {None}),
    "hoist-const-stores": ("early-machinelicm", {None}),
    "lsr-preferred-addressing-mode": ("aarch64-ldst-opt", {"preindexed"}),
    "machine-combiner-verify-pattern-order": ("machine-combiner", {"true"}),
    "machine-outliner-reruns": ("machine-outliner", {"0", "1", "3"}),
    "machine-sink-load-instrs-threshold": ("machine-sink", {"2"}),
    "mcp-use-is-copy-instr": ("machine-cp", {None}),
    "mir-strip-debugify-only": ("mir-strip-debug", {"0"}),
    "misched": ("machine-scheduler", {"shuffle"}),
    "misched-postra-direction": ("postmisched", {"bottomup", "topdown"}),
    "misched-prera-direction": ("machine-scheduler", {"topdown"}),
    "no-phi-elim-live-out-early-exit": ("liveintervals", {None}),
    "no-stack-coloring": ("stack-coloring", {"false"}),
    "no-stack-slot-sharing": ("greedy", {None}),
    "outliner-benefit-threshold": ("machine-outliner", {"10"}),
    "outliner-leaf-descendants": ("machine-outliner", {"false"}),
    "partial-reg-update-clearance": ("break-false-deps", {"1"}),
    "pipeliner-force-ii": ("pipeliner", {"12", "8"}),
    "pipeliner-force-issue-width": ("pipeliner", {"10"}),
    "pipeliner-mve-cg": ("pipeliner", {None}),
    "profile-likely-prob": ("block-placement", {"80"}),
    "regalloc-csr-cost-scale": ("greedy", {"100"}),
    "regalloc-fast-tied": ("regallocfast", {None}),
    "riscv-v-vector-bits-min": ("finalize-isel", {"128"}),
    "schedmodel": ("machine-scheduler", {"0", "1"}),
    "sink-insts-to-avoid-spills": ("machine-sink", {None, "1"}),
    "stress-early-ifcvt": ("early-ifcvt", {None}),
    "tail-dup-placement-threshold": ("block-placement", {"2", "4"}),
    "tail-dup-pred-size": ("early-tailduplication tailduplication", {"1", "3", "4"}),
    "tail-dup-size": ("tailduplication", {"4"}),
    "tail-dup-succ-size": ("early-tailduplication tailduplication", {"1", "3", "4"}),
    "tail-predication": ("arm-low-overhead-loops", {"enabled"}),
    "terminal-rule": ("register-coalescer", {"1"}),
    "verify-coalescing": ("register-coalescer", {None}),
    "verify-machine-dom-info": ("arm-cp-islands early-ifcvt si-fix-sgpr-copies", {None}),
    "verify-misched": ("machine-scheduler postmisched", {None}),
    "verify-regalloc": ("greedy", {None}),
    "x86-enable-apx-for-relocation": ("x86-flags-copy-lowering x86-suppress-apx-for-relocation", {"true"}),
    "x86-fixup-leas-search-distance-threshold": ("x86-fixup-leas", {"5"}),
}


def validate_mir_control(key, arch, stage):
    passes = MIR_CONTROLS[key][0].split()
    require(not set(passes).isdisjoint(stage.split(",")), "unexpected pass for " + key)
    target = key.partition("-")[0]
    if target == "riscv":
        require(arch in ("riscv64", "riscv32"), "expected RISC-V for " + key)
    elif target in ("aarch64", "amdgpu", "x86"):
        backend = {"aarch64": "arm", "amdgpu": "amd", "x86": "x86"}[target]
        require(check_backend(arch) == backend, "unexpected target for " + key)


LATE_TARGETS = {"-stop-after=si-memory-legalizer": "AMDGPU", "-stop-after=aarch64-expand-pseudo": "AArch64"}
LATE_STOPS = {"-stop-after=finalize-isel", "-stop-after=instruction-select",
              "-stop-before=instruction-select", "-stop-after=reg-bank-select",
              "-stop-after=regbankselect", *LATE_TARGETS}


def options(line, mir=False, *, expectation=False, embedded_arch=""):
    require(mir or not expectation, "expected MIR input")
    tokens = llc_tokens(line)
    require(tokens and tokens[0] == "llc" and tokens.count("%s") == 1, "expected llc with one %s")
    out, rules = [], []
    controls = set()
    output = language = simple = stderr = discard = False
    wrapped = None
    it = iter(tokens[1:])
    for arg in it:
        # Some lit commands merge stderr into the FileCheck stream. Keep
        # diagnostics separate from the MIR we parse.
        if arg == "-" and tokens.count("<") == 1 and "stdin" not in controls:
            controls.add("stdin")
            continue
        if not mir and arg == ">":
            require(not discard and next(it, "") == "/dev/null", "unsupported stdout redirection")
            discard = True
            continue
        if arg == "<":
            require(next(it, None) == "%s", "expected stdin from %s")
            continue
        if arg == "%s":
            continue
        if arg.startswith("2>"):
            # Recognize lit temporary sinks without opening any files.
            sink = arg[2:] or next(it, "")
            require(not stderr and (arg == "2>&1" or sink in ("%t", "%t.err")), "unsupported stderr destination")
            stderr = True
            continue
        if (expectation or not mir) and (stream := re.fullmatch(r"--?([ox])(?:=(.*))?", arg)):
            value = stream[2] if stream[2] is not None else next(it, None)
            if stream[1] == "o":
                allowed = ("-",) if mir else ("-", "/dev/null", "%t.out", "%t.le", "%t.be")
                require(not output and value in allowed,
                        "expected one stdout destination" if mir else "unsupported output")
                output = True
            else:
                require(not language and value == ("mir" if mir else "ir"), "unexpected input language")
                language = True
            continue
        if mir and arg == "-o":
            require(not output and next(it, None) in ("-", "/dev/null"), "unsupported output")
            output = True
            continue
        if expectation and arg.partition("=")[0] in ("-passes", "--passes") and "=" in arg:
            key, value = "passes", arg.partition("=")[2]
        else:
            match = re.fullmatch(r"--?([\w.-]+)(?:=([\w.,+*-]+))?", arg)
            require(match, "unsupported RUN argument " + arg)
            key, value = match.groups()
        if not mir and key == "filetype":
            value = value or next(it, "")
            require(value in ("asm", "obj") and key not in controls, "invalid or repeated filetype")
            controls.add(key)
            out.append("-filetype=" + value)
            continue
        if expectation and key in MIR_CONTROLS:
            require(value in MIR_CONTROLS[key][1] and key not in controls, "invalid or repeated " + key)
            controls.add(key)
            out.append("-" + arg.lstrip("-"))
            continue
        if control_option(key, value, controls):
            out.append("-" + arg.lstrip("-"))
            continue
        if expectation and key == "simplify-mir":
            require(not simple and value is None, "expected one bare simplify-mir")
            simple = True
            continue
        if key in ("stop-before", "stop-after", "simplify-mir"):
            require(not mir, "unexpected cut on MIR input")
            if key == "simplify-mir":
                require(value in BOOLEAN and not simple, "invalid simplify-mir")
                simple = True
            else:
                value = value or next(it, "")
                require(f"-{key}={value}" in LATE_STOPS or value in PRE_LEGALIZER | POST_LEGALIZER
                        or (key, value) in {
                    ("stop-after", "ir-translator"), ("stop-before", "legalizer"),
                    ("stop-after", "legalizer"), ("stop-before", "reg-bank-select"),
                    ("stop-before", "regbankselect"),
                    ("stop-before", BANK_SELECT), ("stop-after", BANK_SELECT),
                    ("stop-before", BANK_LEGALIZE), ("stop-after", BANK_LEGALIZE)}, "unsupported pass boundary " + value)
                require(not any(x.startswith("-stop-") for x in out), "multiple pass boundaries")
                out.append(f"-{key}={value}")
            continue
        if mir and (key == "run-pass" or (expectation and key == "passes")):
            if value is None:
                value = next(it, "")
            if key == "passes" and value in CHECK_PIPELINES:
                wrapped = value
                value = CHECK_PIPELINES[value][1]
            require(re.fullmatch(r"[A-Za-z0-9_][\w-]*(?:,[A-Za-z0-9_][\w-]*)*", value), "invalid pass list")
            out.append(f"-{key}={value}")
            continue
        if expectation and key == "allow-ginsert-as-artifact":
            require(value == "0" and "-allow-ginsert-as-artifact=0" not in out,
                    "expected one allow-ginsert-as-artifact=0")
            out.append("-allow-ginsert-as-artifact=0")
            continue
        if expectation and key == "disable-gisel-legality-check":
            require(value is None and "-disable-gisel-legality-check" not in out, "invalid legality flag")
            out.append("-disable-gisel-legality-check")
            continue
        if expectation and key == "verify-each":
            require(value is None and "-verify-each" not in out, "expected one bare verify-each")
            out.append("-verify-each")
            continue
        if mir and key in COMBINERS:
            stage = COMBINERS[key]
            if expectation and value is None:
                value = next(it, "")
                arg += "=" + value
            require(replay_rule(key, value) or expectation and (
                value in combiner_rules.RULES[stage] or
                key.endswith("-only-enable-rule") and value in CHECK_RULES.get(stage, ())),
                "unsupported combiner rule")
            rules.append((stage, value))
            out.append(arg)
            continue
        if key == "pass-remarks-missed" and value in ("gisel*", "gisel", "gisel.*"):
            out.append(arg)
            continue
        if not mir and key in ("amdgpu-memcpy-loop-unroll", "mem-intrinsic-expand-size"):
            bits = 32 if key == "amdgpu-memcpy-loop-unroll" else 63
            require(decimal_value(value, bits), "expected integer for " + key)
            out.append(arg)
            continue
        if not mir and key == "M":
            alias = next(it, "") if value is None else value
            require(alias == "no-aliases" and "-M=no-aliases" not in out, "invalid assembly alias option")
            out.append("-M=no-aliases")
            continue
        out.append(codegen_option(key, value, it))
    if "-M=no-aliases" in out:
        require(any(re.fullmatch(r"-mtriple=riscv(?:32|64)(?:-.*)?", a) for a in out),
                "expected RISC-V assembly aliases")
    if mir:
        passes = [a for a in out if a.startswith(("-run-pass=", "-passes="))]
        arches = [a.split("=")[1].partition("-")[0] for a in out if a.startswith("-mtriple=")]
        require(len(arches) <= 1, "conflicting target triples")
        arch = arches[0] if arches else embedded_arch
        if wrapped:
            require(check_backend(arch) in CHECK_PIPELINES[wrapped][0].split(), "unexpected pipeline target")
        if expectation and len(passes) > 1 and all(p.startswith("-run-pass=") for p in passes):
            sequence = ",".join(p.partition("=")[2] for p in passes)
            require(check_backend(arch) in LEGACY_SEQUENCES.get(sequence, "").split(),
                    "unexpected legacy pipeline target")
            out = [arg for arg in out if not arg.startswith("-run-pass=")]
            passes = ["-run-pass=" + sequence]
            out.extend(passes)
        require(len(passes) == 1, "expected one pass list")
        stage = passes[0].split("=")[1]
        for key in sorted(controls.intersection(MIR_CONTROLS)):
            validate_mir_control(key, arch, stage)
        if "-allow-ginsert-as-artifact=0" in out:
            require(stage == "legalizer" and is_amdgpu(arch),
                    "expected AMDGPU legalizer for allow-ginsert-as-artifact")
        if "-disable-gisel-legality-check" in out:
            require(stage == "instruction-select" and is_amdgpu(arch), "expected AMDGPU instruction selection")
        if "-verify-each" in out:
            require((wrapped in {INTERVALS + "two-address-instruction", INTERVALS + "phi-node-elimination",
                                 INTERVALS + "phi-node-elimination,two-address-instruction"}) or
                    passes[0].startswith("-passes=") and (
                        stage == "two-address-instruction" and check_backend(arch) in ("amd", "arm", "x86") or
                        stage == "early-ifcvt" and check_backend(arch) == "arm") or
                    passes[0].startswith("-passes=") and is_amdgpu(arch) and stage in {
                "amdgpu-postlegalizer-combiner", "amdgpu-global-isel-divergence-lowering",
                "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize",
            }, "unsupported verify-each pipeline")
        if rules:
            owner, name = rules[0]
            if owner.startswith("amdgpu-") and "," in name:
                require(arches, "expected explicit AMDGPU triple for combined rule names")
            expected = combiner_rules.NEW_PM.get(owner, owner) if passes[0].startswith("-passes=") else owner
            require(len(rules) == 1 and expected == stage, "expected one matching combiner rule")
            # Only the existing demanded-bits replay may infer the target from the file.
            if expectation or arches or name != "simplify_demanded_bits":
                require(rule_target(owner, arch, name), "expected matching combiner target")
    else:
        require(sum(x.startswith("-mtriple=") for x in out) <= 1, "conflicting target triples")
        require(any(x.split("=")[0] == "-global-isel" for x in out), "missing GlobalISel")
    return out


def pass_hints(paths):
    stages = set()
    for path in paths:
        if path in ("llvm/include/llvm/Target/GlobalISel/Combine.td",
                    "llvm/utils/TableGen/GlobalISelCombinerEmitter.cpp"):
            stages.update(("legalizer", "post"))
            continue
        if not path.startswith(("llvm/lib/", "llvm/include/llvm/CodeGen/GlobalISel/")):
            continue
        name = Path(path).name.lower()
        stem = Path(name).stem
        if name in ("simemorylegalizer.cpp", "machinecombiner.cpp"):
            continue
        if "/GlobalISel/" in path and stem in ("utils", "cseinfo", "csemirbuilder", "machineirbuilder"):
            stages.update(("ir-translator", "legalizer", "after-legalizer", "post"))
        elif stem.endswith(("calllowering", "inlineasmlowering")):
            stages.update(("ir-translator", "legalizer", "post"))
        elif "/GlobalISel/" in path and stem == "localizer":
            stages.add("legalizer")
        elif ("/GlobalISel/" in path and stem == "loadstoreopt") or (
                path.startswith("llvm/lib/Target/") and name.endswith("combine.td")):
            stages.update(("legalizer", "post"))
        elif "irtranslator" in name:
            stages.add("ir-translator")
        elif path.startswith("llvm/lib/Target/AMDGPU/") and "regbanklegaliz" in stem:
            stages.update(("post", "after-" + BANK_SELECT, "after-" + BANK_LEGALIZE))
        elif path.startswith("llvm/lib/Target/AMDGPU/") and stem.startswith("amdgpulegalizerinfo"):
            # A type accepted here can first fail during bank legalization.
            # Keep the original legalizer cuts. The live path also captures
            # the patched input to the downstream pass if main fails there.
            stages.update(("legalizer", "after-legalizer", "after-" + BANK_LEGALIZE))
        elif "prelegalizer" in name:
            stages.add("legalizer")
        elif "postlegalizer" in name:
            stages.add("post")
        elif "legalizer" in name or name in ("legalitypredicates.cpp", "legalizemutations.cpp", "legalizationartifactcombiner.h"):
            # The artifact combiner runs inside Legalizer, before the
            # independent post-legalizer combiner and register bank selection.
            stages.update(("legalizer", "after-legalizer"))
        elif "combiner" in name:
            stages.update(("legalizer", "post"))
    return sorted(stages)


def ir_triple(args, text):
    """Resolve the same target for compiler selection and pass boundaries."""
    for arg in reversed(args):
        if arg.startswith("-mtriple="):
            return arg.partition("=")[2]
    return target_fields(text)["triple"]


def cuts(args, text, hints=()):
    # A lit test may inspect selected instructions. The generic comparison
    # must stop earlier, and its report must identify that earlier cut.
    if late := LATE_STOPS.intersection(args):
        arch = ir_triple(args, text).partition("-")[0]
        for flag in late:
            require(flag not in LATE_TARGETS or ir_backend(arch) == LATE_TARGETS[flag],
                    "late pass boundary does not match target")
        return [BANK_SELECT if is_amdgpu(arch) else "reg-bank-select"]
    for flag in args:
        if flag.startswith(("-stop-before=", "-stop-after=")):
            stage = flag.partition("=")[2]
            if stage in (BANK_SELECT, BANK_LEGALIZE):
                require(is_amdgpu(ir_triple(args, text).partition("-")[0]),
                        "pass boundary does not match target")
            if stage != "localizer" and stage in PRE_LEGALIZER | POST_LEGALIZER:
                arch = ir_triple(args, text).partition("-")[0]
                require(not arch or (ir_backend(arch) or "").lower() == stage.partition("-")[0].lower(),
                        "pass boundary does not match target")
            if flag.startswith("-stop-before=") or stage == "ir-translator":
                return [stage]
            return ["after-" + stage]
    if passes := [a for a in args if a.startswith("-run-pass=")]:
        return passes
    triple = ir_triple(args, text)
    bank = BANK_SELECT if is_amdgpu(triple.partition("-")[0]) else "reg-bank-select"
    if hints:
        cuts = [bank if s == "post" else s for s in
                ("ir-translator", "legalizer", "after-legalizer", "post") if s in hints]
        if bank == BANK_SELECT:
            cuts.extend(s for s in ("after-" + BANK_SELECT, "after-" + BANK_LEGALIZE) if s in hints)
        return cuts
    return ["legalizer", bank]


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


@dataclass
class MIRDocument:
    # Old lines retain head coordinates (None for deleted lines).
    start: int | None
    name: str | None = None
    flags: dict = field(default_factory=dict)
    rows: list = field(default_factory=list)
    body: list | None = None


YAML_PROPERTY = r"(?:!!(?:bool|str)|&[\w.-]+)[ \t]+"


def yaml_properties(raw):
    """Read at most one tag and one anchor, in either order."""
    anchor = tag = None
    while prop := re.match(YAML_PROPERTY, raw):
        token = prop[0].rstrip()
        if token.startswith("&"):
            require(not anchor, "duplicate YAML anchor")
            anchor = token[1:]
        else:
            require(not tag, "duplicate YAML tag")
            tag = token
        raw = raw[prop.end():]
    return raw, anchor, tag


def yaml_scalar(raw):
    """Decode a single scalar, keeping a quoted # distinct from a comment."""
    raw, _, _ = yaml_properties(raw)
    if raw.startswith("'"):
        match = re.fullmatch(r"'((?:[^']|'')*)'(?:[ \t]+(?:#.*)?)?", raw)
        require(match, "ambiguous YAML scalar")
        value = match[1].replace("''", "'")
    elif raw.startswith('"'):
        match = re.fullmatch(r'"((?:[^"\\]|\\.)*)"(?:[ \t]+(?:#.*)?)?', raw)
        require(match, "ambiguous YAML scalar")

        def decode(escape):
            token = escape[1]
            if token in ('"', "\\", "/", " "):
                return token
            require(re.fullmatch(r"x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}", token),
                    "unsupported YAML escape")
            number = int(token[1:], 16)
            require(number <= 0x10ffff, "invalid YAML code point")
            return chr(number)
        value = re.sub(r"\\(x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}|.)", decode, match[1])
    else:
        value = re.split(r"[ \t]+#", raw, maxsplit=1)[0].rstrip()
        require(value and value[0] not in "#!*&|>{[", "ambiguous YAML scalar")
    require(value and value.isprintable(), "invalid YAML scalar")
    return value


MIR_KEYS = {"name", "body", "isSSA", "failedISel", "selected", "legalized", "regBankSelected"}
MAPPING = re.compile(rf"""((?:{YAML_PROPERTY})*(?:[\w.-]+|'(?:[^']|'')*'|"(?:[^"\\]|\\.)*"))[ \t]*:([ \t]*)(.*)""")
YAML_BOOL = {form: canonical for canonical, spellings in (
    ("true", ("true", "yes", "y", "on")), ("false", ("false", "no", "n", "off")))
    for word in spellings for form in (word, word.upper(), word.capitalize())}


def mir_documents(rows):
    """Scan top-level MIR mappings while retaining original body coordinates."""
    doc = MIRDocument(0)
    seen = set()
    in_body = embedded = scalar = False
    booleans = {}
    anchors = set()
    indent = column = pending = explicit = None
    for index, (pos, line) in enumerate(rows):
        if not index:
            line = line.removeprefix("\ufeff")
        if line.startswith(("---", "...")):
            marker = DOCUMENT.fullmatch(line)
            require(marker and not (marker[1] == "..." and marker[2]), "invalid MIR document marker")
            require(not pending and not explicit, "incomplete MIR property")
            if doc is not None:
                require(doc.body is None or doc.name, "missing MachineFunction name")
                if doc.name:
                    yield doc
            embedded = bool(marker[2])
            doc = MIRDocument(pos) if marker[1] == "---" and not embedded else None
            in_body = scalar = False
            booleans.clear()
            anchors.clear()
            indent = column = None
            continue
        if doc is None:
            require(embedded or not line.strip() or line.lstrip().startswith("#"), "missing MIR document marker")
            if embedded:
                require(not line.startswith(("name:", "body:")), "missing MIR document marker")
            continue
        doc.rows.append((pos, line))
        content = line.lstrip(" ")
        spaces = len(line) - len(content)
        if not content.strip():
            continue
        if in_body and spaces > column:
            if indent is None:
                indent = spaces
            require(spaces >= indent, "invalid MIR body indentation")
            doc.body.append((pos, line))
            continue
        if content.startswith("#"):
            continue
        # A key, nested field or non-boolean scalar can shadow a flag's
        # anchor. Refuse ambiguous alias resolution within this document.
        for anchor in re.findall(r"(?:^|[ \t,{\[])&([\w.-]+)(?=[ \t]|$)", content.partition("#")[0]):
            require(anchor not in anchors, "duplicate MIR anchor")
            anchors.add(anchor)
        if column is None:
            column = spaces
        require(spaces >= column and not content.startswith("\t"), "invalid MIR mapping indentation")
        if pending:
            require(spaces > column, "missing MIR property value")
            key, raw, pending = pending, content, None
        elif spaces > column:
            require(not scalar, "unexpected continuation of MIR scalar")
            continue  # nested metadata
        else:
            scalar = False
            if explicit:
                require(re.match(r":(?:[ \t]|$)", content), "missing explicit MIR value")
                key, raw, explicit = explicit, content[1:].lstrip(), None
            elif content.startswith(("? ", "?\t")):
                explicit = yaml_scalar(content[2:].lstrip())
                in_body = False
                continue
            else:
                match = MAPPING.fullmatch(content)
                require(not in_body or (match and not content.startswith("bb.")),
                        "invalid MIR body indentation")
                if not match:
                    continue
                key, raw = yaml_scalar(match[1]), match[3]
                require(key not in MIR_KEYS or not raw or match[2], "missing MIR mapping separator")
            in_body = False
            if key not in MIR_KEYS:
                continue
            if not raw or raw.startswith("#"):
                pending = key
                continue
        scalar = key != "body"
        if key == "name":
            value = yaml_scalar(raw)
            require(doc.name is None and value not in seen, "duplicate MachineFunction")
            doc.name = value
            seen.add(value)
        elif key == "body":
            header, _, tag = yaml_properties(raw)
            require(tag in (None, "!!str"), "invalid MIR body tag")
            value = header.partition("#")[0].rstrip()
            require(doc.body is None and LITERAL.fullmatch(value), "expected a single literal MIR body")
            digit = literal_indent(value)
            indent = column + digit if digit else None
            doc.body = []
            in_body = True
        else:
            token, anchor, _ = yaml_properties(raw)
            if alias := re.fullmatch(r"\*([\w.-]+)(?:[ \t]+(?:#.*)?)?", token):
                require(not anchor and alias[1] in booleans, "unknown MIR boolean alias")
                value = booleans[alias[1]]
            else:
                value = yaml_scalar(token)
            require(key not in doc.flags and value in YAML_BOOL, "invalid MIR flag " + key)
            doc.flags[key] = YAML_BOOL[value]
            if anchor:
                booleans[anchor] = value
    require(not pending and not explicit, "incomplete MIR property")
    if doc is not None:
        require(doc.body is None or doc.name, "missing MachineFunction name")
        if doc.name:
            yield doc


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
            early = cut in ("ir-translator", "legalizer") or cut.removeprefix("after-") in PRE_LEGALIZER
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
    if LATE_STOPS.intersection(args):
        require(cut in ("reg-bank-select", BANK_SELECT), "expected pre-bank capture")
        if any(x.startswith("-mtriple=") for x in args):
            require(cuts(args, "") == [cut], "wrong target for pre-bank capture")
        args = [x for x in args if x not in LATE_STOPS]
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
    from region_graph import read_functions
    from region_capture import instruction_lines
    result = functions(text, "dump", forward=True)
    names = re.findall(r"^# Machine code for function (.+?): .*", text, re.M)
    if not names:
        return result
    ends = re.findall(r"^# End machine code for function (.+)\.$", text, re.M)
    require(not result and names == ends and len(set(names)) == len(names), "ambiguous machine dump")
    parsed = read_functions(text)
    require(list(parsed) == names, "inconsistent machine dump")
    for name, function in parsed.items():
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
        return
    if capture is None:
        with batch.clock("capture_ms"):
            hashes = [store(batch.directory, t.encode()) for t in texts]
            capture = document(
                pairing=pairing(name, source=source), source="supplied",
                snapshots={k: dict(sha256=h) for k, h in zip(reversed(comparison.split("_refines_")), hashes)},
                pair=dict(status="not-run", checks={}), structural=structural_checks(*texts, name))
    batch.add(texts, name, capture, comparison, lambda row: results.update({key: row}), limit,
              selected=selected)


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
    require(stage in PRE_LEGALIZER | POST_LEGALIZER | {"legalizer", BANK_SELECT, BANK_LEGALIZE,
                                                       "reg-bank-select", "instruction-select"},
            "expected a supported GlobalISel machine pass for --pass")
    for flag in flags:
        if flag.startswith("-stop-"):
            require(flag.partition("=")[2] == stage, "RUN boundary conflicts with --pass")
    args = [flag for flag in flags if not flag.startswith("-stop-")]
    require(ir_backend(ir_triple(args, text).partition("-")[0]), "expected an explicit GlobalISel target")
    # Reuse target checks without redirecting late boundaries to an earlier comparison.
    cuts([*args, "-stop-before=" + stage], text)
    return args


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
    argv = [str(llc), *argv, "-o", "/dev/null", str(path)]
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
