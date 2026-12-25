"""Selected SSA arithmetic. Resolve every operand at the physical COPY boundary."""
from dataclasses import dataclass
import re

BLOCK = "BoundaryBlock/v1"
ASSUMPTIONS = [
    "ordinary physical live-ins have arbitrary defined bits shared until redefinition",
    "incoming frame cells have shared defined bits preserved on inactive hardware lanes",
    "one ready gfx1250 Wave32, bank zero, full allocation, EXEC covered by the VGPR write mask",
    "no external writes or observations of intermediate states",
]
VGPR = r"\$vgpr(0|[1-9][0-9]*)"
SSA = r"(%(?:0|[1-9][0-9]*))"
# Both no-carry register encodings. Only e64 has a clamp operand.
OPERANDS = SSA + ", " + SSA
ADD = {"G_ADD": OPERANDS,
       "V_ADD_U32_e32": OPERANDS + r", implicit \$exec",
       "V_ADD_U32_e64": OPERANDS + r", 0, implicit \$exec"}
INLINE = r"(0|[1-9][0-9]*)"


def physical(text):
    from region_core.canon import require
    m = re.fullmatch(VGPR, text)
    require(m and int(m[1]) < 256, "missing whole VGPR mapping: " + text)
    return int(m[1])


def suffix(line, outputs):
    """The two supported scalar effects. No modifiers, literal words or other defs."""
    from region_core.canon import require
    if m := re.fullmatch(VGPR + " = V_WRITELANE_B32 " + INLINE + ", " + INLINE + r", \$vgpr\1", line):
        r, x, lane = map(int, m.groups())
        require(r in outputs and x <= 64 and lane < 32, "unsupported write lane operands: " + line)
        return [r, x, lane]
    if m := re.fullmatch("S_CMP_EQ_U32 " + INLINE + ", " + INLINE + r", implicit-def \$scc", line):
        args = list(map(int, m.groups()))
        require(max(args) <= 64, "unsupported compare operands: " + line)
        return args
    raise ValueError("unregistered opcode, operands or implicit effects: " + line)


def decode(lines, selected):
    """Check one block in order. No discarded instructions, flags, aliases or undefined reads."""
    from region_core.canon import require
    require(len(lines) >= 5 and re.fullmatch(r"bb\.\d+(?: \(%ir-block\.[\w.]+\))?:", lines[0]),
            "expected one entry block")
    require(lines[1].startswith("liveins: "), "missing physical liveins")
    live = [physical(x) for x in lines[1].removeprefix("liveins: ").split(", ")]
    require(len(set(live)) == len(live), "duplicate physical livein")
    require(re.fullmatch(r"SI_RETURN implicit \$vgpr\d+(?:, implicit \$vgpr\d+)*", lines[-1]),
            "unsupported terminator or implicit effects: " + lines[-1])
    returns = [physical(x) for x in lines[-1].removeprefix("SI_RETURN implicit ").split(", implicit ")]
    ty = r":vgpr_32" if selected else r":(?:_|vgpr)\([is]32\)"
    annotation = "" if selected else r"\([is]32\)"
    inputs, outputs, result, tail = {}, {}, None, []
    for line in lines[2:-1]:
        require(not tail, "additional instruction after scalar effect: " + line)
        if result is None:
            if m := re.fullmatch(SSA + ty + r" = COPY (\$\w+)", line):
                reg = physical(m[2])
                require(reg in live and m[1] not in inputs, "invalid entry COPY mapping: " + line)
                inputs[m[1]] = reg
                continue
            m = re.fullmatch(SSA + ty + r" = ((?:(?:nsw|nuw) )*)(\w+) (.+)", line)
            require(m and m[3] in ADD and (m[3] != "G_ADD") == selected,
                    "unregistered opcode or operands for stage: " + line)
            flags = m[2].split()
            require(len(flags) == len(set(flags)), "duplicate overflow flag")
            args = re.fullmatch(ADD[m[3]], m[4])
            require(args, "unsupported operands or implicit effects: " + line)
            result, lhs, rhs = m[1], *args.groups()
            require(result not in inputs and lhs in inputs and rhs in inputs, "missing SSA mapping: " + line)
        elif m := re.fullmatch(VGPR + " = COPY " + SSA + annotation, line):
            reg, value = int(m[1]), m[2]
            require(reg in returns and reg not in outputs and (value == result or inputs.get(value) == reg),
                    "unsupported output COPY mapping: " + line)
            outputs[reg] = value
        else:
            require(selected and set(outputs) == set(returns), "unsupported instruction: " + line)
            tail = suffix(line, outputs)
    destinations = [r for r, v in outputs.items() if v == result]
    require(len(destinations) == 1 and len(outputs) == len(returns), "missing or ambiguous result mapping")
    return dict(result=int(result[1:]), copy=int(outputs[destinations[0]][1:]), flags=flags,
                code=[destinations[0], inputs[lhs], inputs[rhs], *tail], inputs=inputs,
                outputs={f"$vgpr{r}": v for r, v in outputs.items()}, returns=returns,
                instrs=[dict(text=line) for line in lines])


def project(text, name, side, compiler):
    from region_core import schema
    from region_core.canon import require, digest, sha256
    from region_graph import build_profile, flags_of, read_functions, verification_flags
    from target import byte_order

    function = read_functions(text).get(name)
    require(function and isinstance(function.get("properties"), dict), "expected LLVM YAML function " + name)
    flags = flags_of(function)
    selected = flags["selected"] is True
    profile = build_profile(function, text, name, compiler, selected=selected)
    require(profile["targetId"] == "amdgcn-amd-amdhsa/gfx1250" and byte_order(profile["provenance"]["layout"]),
            "unsupported target or layout: " + profile["targetId"])
    require(profile["features"] in ([], ["+wavefrontsize32"]), "unsupported wave or target features: " +
            ",".join(profile["features"]))
    require(set(profile["gaps"]) <= {"wavefrontsize not set", "target-features not set"},
            "unsupported target: " + ", ".join(profile["gaps"]))
    # gfx1250 defaults to Wave32. Do not infer a CPU from opcodes or from the other side.
    profile.update(waveSize=32, gaps=[], isaRevision="gfx1250", model="selected-arithmetic-v1",
                   decoder=BLOCK, abi="whole-vgpr-copy-v1", entry="shared-defined-physical-v1",
                   capabilities=["parse", "execute", "prove-function"], effects="register-frame",
                   observationRule=dict(version=1, inputs="physical frame with arbitrary EXEC",
                                        outputs="SI_RETURN, all registers, memory and logical continuation",
                                        terminators=["SI_RETURN"]))
    profile["semantics"]["profile"] = "physical-copy-boundary-v1"
    profile["provenance"]["assumptions"] = ASSUMPTIONS
    docs = [d for d in re.split(r"^--- *\n", text, flags=re.M)[1:]
            if re.search(rf"^name: +{re.escape(name)} *$", d, re.M)]
    require(len(docs) == 1, "ambiguous snapshot function")
    head, sep, body = docs[0].partition("\nbody:")
    require(sep and re.fullmatch(r" *\|\n(?: +[^\n]*\n|\n)+\.\.\.\s*", body), "unsupported MIR body")
    for key, v in flags.items():
        require(re.findall(rf"^{key}: +(.+?) *$", head, re.M) == [str(v).lower()], "ambiguous stage " + key)
    require(not any(verification_flags(function)) and
            not re.search(r"^  (?:isWholeWaveFunction|hasInitWholeWave): +true", head, re.M),
            "unsupported stage or whole-wave mode")
    lines = [s.strip() for s in body.splitlines()[1:] if s.strip() and s.strip() != "..."]
    decoded = decode(lines, selected)
    if re.search(r"^registers:", head, re.M):
        classes = re.findall(r"^  - \{ id: (\d+), class: (\w+),", head, re.M)
        for line in lines:
            if m := re.match(SSA + r":(\w+)", line):
                require([c for i, c in classes if i == m[1][1:]] == [m[2]],
                        "missing or conflicting register class: " + line)
    block = schema.stamp(BLOCK, side=side, rawDigest=sha256(text.encode()), profileRef=digest(profile),
                         **decoded)
    return profile, schema.check(block, BLOCK)


def prepare(texts, name, capture, requested, comparison):
    """Rebuild both sides from scratch, including the common input and observation domain."""
    from families import available_extensions
    from region_capture import valid_pair_status
    from region_core import contract, profiles, schema
    from region_core.canon import require, digest
    from worker import HEADER

    compiler = capture["captureCompiler"]
    require(capture["modelPin"] == HEADER["llvm"] and (compiler or {}).get("commit") in (None, HEADER["llvm"]),
            "unsupported compiler revision")
    gaps = contract.capture_gaps(capture)
    require(not gaps, "unsupported capture: " + ", ".join(gaps))
    require(valid_pair_status(capture, comparison), "unverified snapshot pair")
    files, machines, graphs = {}, {}, {}
    for side, text in zip(("old", "new"), texts, strict=True):
        try:
            profile, block = project(text, name, side, compiler)
        except ValueError as exc:
            raise ValueError(f"{side}: {exc}") from exc
        files[f"profile.{side}.json"] = machines[side] = profile
        files[f"graph.{side}.json"] = graphs[side] = block
    resolved = profiles.resolve([p["representation"] for p in machines.values()], False, requested,
                                available=available_extensions())
    require(resolved["target"]["representation"]["kind"] == "selected-mir", "expected selected MIR target")
    compat = contract.target(list(machines.values()), resolved)
    require(compat["status"] == "same", "target mismatch: " + ", ".join(compat["differs"] + compat["gaps"]))
    old, new = graphs.values()
    if new["flags"] or old["flags"] and resolved["source"]["representation"]["kind"] == "selected-mir":
        require(resolved["source"]["representation"]["kind"] == "gmir" and
                set(old["flags"]) == set(new["flags"]) and old["code"] == new["code"],
                "selected overflow flags require the same GMIR flags and operand mapping")
    require(old["returns"] == new["returns"], "incompatible SI_RETURN locations")
    # The complete physical frame includes incoming inactive output cells.
    regs = sorted(set(old["returns"]) | set(old["inputs"].values()) | set(new["inputs"].values()))
    reads = set(old["inputs"].values()) | set(new["inputs"].values())
    inputs = [dict(slot=i, type="i32", origin="physicalLiveIn" if r in reads else "incomingFrame", location=f"$vgpr{r}",
                   **{s: f"entry/$vgpr{r}" for s in graphs}) for i, r in enumerate(regs)]
    observations = [dict(exit=0, slot=i, type="i32", **{s: dict(type="i32", loc=f"$vgpr{r}") for s in graphs})
                    for i, r in enumerate(old["returns"])]
    request = schema.stamp("ComparisonContract/v3", **resolved, direction=contract.DIRECTION, conclusion=contract.REFINES,
                           fragment=dict(kind="expression", memory=False), targetCompatibility=compat,
                           machines={s: {k: p[k] for k in ("targetId", "waveSize", "abi", "modelPin", "observationRule")}
                                     for s, p in machines.items()},
                           entry=dict(inputs=inputs), admissible={"and": [dict(defined=x["slot"]) for x in inputs]},
                           observations=observations, events=[], profiles={s: digest(p) for s, p in machines.items()},
                           graphs={s: digest(g) for s, g in graphs.items()})
    files["contract.json"] = schema.check(request, "ComparisonContract/v3")
    return files


@dataclass
class Program:
    code: list
    result: int
    copy: int

    def echo(self):
        return [self.result, self.copy, *self.code]

    def lean(self):
        dst, lhs, rhs, *tail = self.code
        effect = {0: ".done", 2: ".compare", 3: ".writeLane"}[len(tail)]
        return f"⟨⟨{dst}, {lhs}, {rhs}⟩, {effect}" + "".join(f" {x}" for x in tail) + f", {self.result}, {self.copy}⟩"


def registers(request):
    return [physical(x["location"]) for x in request["entry"]["inputs"]]


def witness(request, inputs):
    """Only checked integers enter the generated Lean term, including on replay."""
    from region_core.canon import require
    regs = registers(request)
    limits = {"$exec": 32, "$scc": 1, "lane": 5, "register": 8, **{f"$vgpr{r}": 32 for r in regs}}
    require(inputs.keys() == limits.keys() and all(type(inputs[k]) is int and 0 <= inputs[k] < 1 << n
                                                  for k, n in limits.items()), "machine witness inputs")
    require(inputs["register"] in regs, "machine witness observation")
    cells = ", ".join(f"({r}, {inputs[f'$vgpr{r}']})" for r in regs)
    scc = "true" if inputs["$scc"] else "false"
    return f"⟨{inputs['$exec']}, {scc}, [{cells}], {inputs['register']}, {inputs['lane']}⟩"


def check(files, inputs=None):
    """One exact proposition and one kernel audit for discovery and strict replay."""
    import region_program as rp
    from region_core import schema
    from region_core.canon import digest
    request = files["contract.json"]
    cross = request["source"]["representation"]["kind"] == "gmir"
    graphs = {s: files[f"graph.{s}.json"] for s in ("old", "new")}
    sides = {s: Program(g["code"], g["result"], g["copy"]) for s, g in graphs.items()}
    flags = graphs["old"]["flags"]
    if flags and inputs is not None:
        raise rp.Rejected("flagged source requires a flag-aware refutation")
    prop = "Lowering Composition.old.op Composition.new" if cross else "Preserved Composition.old Composition.new"
    flag = "both" if len(flags) == 2 else flags[0] if flags else ""
    retained = graphs["new"]["flags"]
    if retained:
        target = "both" if len(retained) == 2 else retained[0]
        prop = f"RetainedFlaggedLowering .{flag} .{target} Composition.old.op Composition.new"
    elif flags:
        prop = f"FlaggedLowering .{flag} Composition.old.op Composition.new"
    claim = "GMIR.Machine.Selected." + prop
    if inputs is None:
        swap = sides["old"].code != sides["new"].code
        if retained:
            proof = f"retainFlags .{flag} old.op new.result"
        elif cross:
            lemma = ("lowerFlags" if flags else "lower") + ("Swap" if swap else "")
            proof = lemma + (f" .{flag}" if flags else "") + " old.op new.result"
        else:
            lemma = "renameSwap" if swap else "renameResult"
            proof = lemma + " old.op old.suffix old.result new.result"
    else:
        prop, claim = "¬ " + prop, "¬ " + claim
        lemma = "wrongLowering old.op" if cross else "wrong old"
        proof = f"{lemma} new {witness(request, inputs)} (by decide +kernel)"
    source = "\n".join([
        "import GMIR.Machine.Selected", "import Lean.Util.CollectAxioms", "import Lean.Elab.Command",
        "open GMIR.Machine.Selected", "namespace Composition",
        *(f"def {s} : Code := {p.lean()}" for s, p in sides.items()),
        f"theorem top : {prop} := {proof}", "end Composition",
        rp.TRAILER.replace("_root_.GMIR.Program.Refines Composition.old Composition.new", claim)])
    checked = rp.audited(source, sides, None, claim, "Lean rejected selected block: ")
    del checked["leanMs"]
    fields = dict(checked, contractHash=digest(request), graphs=request["graphs"], conclusion=request["conclusion"])
    if inputs is None:
        return schema.stamp("FunctionProof/v1", **fields, composition=digest(request["graphs"]))
    return schema.stamp("FunctionRefutation/v1", **fields, inputs=inputs,
                        ends={s: dict(kind="returns") for s in sides})


def decide(files, budget):
    import proof
    import region_program
    import symbolic_selected
    from symbolic_bits import Limit
    codes = [files[f"graph.{s}.json"]["code"] for s in ("old", "new")]
    proof.check_library("")
    dst, lhs, rhs, *tail = codes[0]
    if codes[1] in (codes[0], [dst, rhs, lhs, *tail]):
        return check(files)
    if files["graph.old.json"]["flags"]:
        raise region_program.Rejected("no applicable theorem for this flagged source")
    try:
        inputs = symbolic_selected.query(codes, registers(files["contract.json"]), budget)
    except Limit as exc:
        raise region_program.Rejected(str(exc)) from exc
    if inputs is None:
        raise region_program.Rejected("no separating model or applicable selected block theorem")
    return check(files, inputs)


def result(record):
    from region_core.canon import digest
    refuted = "inputs" in record
    return dict(status="REFUTED" if refuted else "PROVED", scope="Function", assumptions=ASSUMPTIONS,
                conclusion=record["conclusion"], theorem=record["theorem"], axioms=record["axioms"],
                certificateHash=digest(record), **(dict(inputs=record["inputs"], ends={s: e["kind"]
                  for s, e in record["ends"].items()}) if refuted else {}))


def prepare_evidence(path, adapter):
    """Rebuild from capture bytes before consulting a proof or its witness. No solver here."""
    import region_program
    from region_core import evidence, profiles, schema
    from region_core.binding import demand, BindingError
    from region_core.canon import canonical, digest

    manifest = evidence.read(path, "manifest.json", "EvidenceManifest/v1")
    recorded = evidence.read(path, "contract.json", "ComparisonContract/v3")
    capture = evidence.read(path, "capture.json", "Capture/v1")
    ident = manifest["identity"]
    adapter.check_capture(path, capture, ident)
    texts = [adapter.text(path, capture, ident, s) for s in ("old", "new")]
    files = {"capture.json": capture, **prepare(texts, ident["function"], capture, "auto", ident["comparison"])}
    for name, doc in files.items():
        saved = recorded if name == "contract.json" else evidence.read(path, name, doc["schema"])
        demand(canonical(saved) == canonical(doc), name, "differs from snapshot")
    request = files["contract.json"]
    refuted = manifest["refutationHash"] is not None
    name, protocol = ("refutation.json", "FunctionRefutation/v1") if refuted else ("function.json", "FunctionProof/v1")
    record = files[name] = evidence.read(path, name, protocol)
    demand(not (path / ("function.json" if refuted else "refutation.json")).exists(), "ambiguous selected evidence")
    expected = evidence.manifest(files, [], [], search_deps=manifest["searchDeps"], checker_deps=adapter.checker_digest(),
                                 used_budget=schema.check(manifest["budget"], "Budget/v2"), identity=ident,
                                 trust=dict(binding="lean-checked", transport="kernel-chunks", capture=capture["trust"]["capture"]))
    demand(canonical(manifest) == canonical(expected), "selected manifest")
    demand(record["contractHash"] == digest(request), "selected contractHash")

    def finish(_):
        adapter.audit()
        try:
            checked = check(files, record.get("inputs"))
        except region_program.Rejected as exc:
            raise BindingError(str(exc)) from exc
        demand(canonical(checked) == canonical(record), name, "different selected certificate")
        return dict(**profiles.summary(request), status="ACCEPTED", function=result(record), gaps=[],
                    regions=0, bindingChecks=0, uniqueCertificates=0, proved=0, refuted=0, skipped=[],
                    searchDepsChanged=manifest["searchDeps"] != adapter.search_digest(),
                    rechecked=["snapshots", "profiles", "graphs", "contract", "library", name],
                    trusted=["MIR text parser", "selected COPY binding", "Lean renderer", "kernel and audited axioms"])
    return [], finish
