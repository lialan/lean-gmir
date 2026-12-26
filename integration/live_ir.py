"""Extract IR test obligations using isolated builds of the two LLVM trees."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import islice
import re
import subprocess

import compilers
import gisel
from ir import header, source_tokens
from live_slices import interleave, lane_arguments, riscv_select
from slices import OUTPUT, fresh_prefix
from target import CLOSE, OPEN, name_of
from worker import require


def named_types(words):
    """Fingerprint top-level type declarations without comments or source positions."""
    types = {}
    for i, name in enumerate(words):
        if not name.startswith("%") or words[i+1:i+3] != ["=", "type"]:
            continue
        key = name_of(name)
        require(key not in types, "duplicate IR type " + name)
        # A struct may contain packed structs, arrays, vectors and function
        # types. Keep suffixes such as addrspace(N) and parameter lists too.
        start = end = i + 3
        stack = []
        while end < len(words):
            word = words[end]
            if not stack and end > start and word not in ("addrspace", "(", "*"):
                break
            if word in OPEN:
                stack.append(CLOSE[OPEN.index(word)])
            elif word in CLOSE:
                require(stack and stack.pop() == word, "unbalanced IR type")
            end += 1
        require(not stack and end > start, "incomplete IR type")
        types[key] = tuple(words[start:end])
    return types


def declarations(words, groups):
    """Compare declaration tokens including attributes defined later in the module."""
    result = {}
    for i, word in enumerate(words):
        if word != "declare":
            continue
        name, signature = None, []
        for j in range(i + 1, len(words)):
            token = words[j]
            if token in ("define", "declare", "attributes", "module", "uselistorder", "uselistorder_bb"):
                break
            # Global, named type, comdat or metadata definition.
            if token.startswith(("@", "%", "!", "$")) and words[j+1:j+2] == ["="]:
                break
            if name is None and token.startswith("@"):
                name = name_of(token)
            if token.startswith("#"):
                require(token in groups, "undefined IR attribute group " + token)
                token = groups[token]
            signature.append(token)
        require(name and name not in result and "(" in signature and ")" in signature,
                "invalid or duplicate IR declaration")
        result[name] = tuple(signature)
    return result


def metadata_nodes(words):
    """Index top-level metadata tuples and specialized nodes, including cycles."""
    nodes = {}
    for i, key in enumerate(words):
        if not key.startswith("!") or words[i+1:i+2] != ["="]:
            continue
        require(key not in nodes, "duplicate IR metadata node")
        start = j = i + 2
        if words[j:j+1] == ["distinct"]:
            j += 1
        require(j < len(words) and words[j].startswith("!"), "invalid IR metadata node")
        j += 1
        stack = []
        while j < len(words):
            token = words[j]
            if token in OPEN:
                stack.append(CLOSE[OPEN.index(token)])
            elif token in CLOSE:
                require(stack and stack.pop() == token, "unbalanced IR metadata node")
            j += 1
            if not stack:
                break
        require(not stack and words[j-1] in CLOSE, "incomplete IR metadata node")
        nodes[key] = tuple(words[start:j])
    return nodes


def global_nodes(words, groups):
    """Keep global dependencies in the same graph as metadata, across line breaks."""
    nodes, shared = {}, []
    for i, key in enumerate(words):
        if key == "module" and words[i+1:i+2] == ["asm"]:
            shared.append(tuple(words[i:i+3]))
        if not key.startswith(("@", "$")) or words[i+1:i+2] != ["="]:
            continue
        name = key[0] + name_of(key)
        require(name not in nodes, "duplicate IR global " + key)
        body = []
        for j in range(i + 2, len(words)):
            token = words[j]
            if token in ("declare", "define", "attributes", "module", "uselistorder", "uselistorder_bb"):
                break
            if token.startswith(("@", "%", "!", "$")) and words[j+1:j+2] == ["="]:
                break
            if token.startswith("#"):
                require(token in groups, "undefined IR attribute group " + token)
                token = groups[token]
            body.append(token)
        require(body, "incomplete IR global " + key)
        nodes[name] = tuple(body)
    return nodes, tuple(shared)


def changed_nodes(left, right):
    changed = {key for key in left.keys() | right.keys() if left.get(key) != right.get(key)}
    if not changed:
        return changed
    # Propagate through both versions once per edge, including deleted nodes.
    users = defaultdict(set)
    for nodes in (left, right):
        for name, body in nodes.items():
            for token in body:
                if isinstance(token, str) and token.startswith("@"):
                    token = "@" + name_of(token)
                if token in left or token in right:
                    users[token].add(name)
    todo = list(changed)
    while todo:
        for user in users[todo.pop()] - changed:
            changed.add(user)
            todo.append(user)
    return changed


@dataclass
class ModuleIndex:
    definitions: dict
    resolved: dict
    module: tuple
    interfaces: dict
    uses: dict
    shared: set
    nodes: dict
    attachments: dict
    shared_metadata: set

    def affected_users(self, old):
        changed = {name for name in self.interfaces.keys() | old.interfaces.keys()
                   if self.interfaces.get(name) != old.interfaces.get(name)}
        affected = changed_nodes(self.nodes, old.nodes)
        # Named metadata, comdats and LLVM's special globals can affect
        # functions that never mention the corresponding symbol directly.
        shared_input = any(key.startswith(("$", "@llvm.")) or
                           (key.startswith("!") and not key[1:].isdecimal()) for key in affected)
        if (self.module != old.module or not changed.isdisjoint(self.shared | old.shared)
                or shared_input or not affected.isdisjoint(self.shared_metadata | old.shared_metadata)):
            # Layouts and call attributes can propagate through aliases and globals.
            return self.definitions.keys()
        changed.update(key[1:] for key in affected if key.startswith("@"))
        return (name for name, refs in self.uses.items()
                if not changed.isdisjoint(refs) or not changed.isdisjoint(old.uses.get(name, ()))
                or not affected.isdisjoint(self.attachments[name])
                or not affected.isdisjoint(old.attachments.get(name, ())))


def module_index(text):
    """Index definitions, resolved attributes, shared inputs and function dependencies."""
    text = gisel.yaml_breaks(text)
    lines = text.split("\n")
    tokens = source_tokens(text)
    result, groups, references = {}, {}, {}
    signatures, uses, attachments = {}, {}, {}
    top_level = []
    end = 0
    for word, start, pos in tokens:
        top_level.append(word)
        if word == "attributes":
            key, equal, brace = (next(tokens, ("",))[0] for _ in range(3))
            require(key.startswith("#") and equal == "=" and brace == "{", "invalid IR attribute group")
            require(key not in groups, "duplicate IR attribute group " + key)
            values = []
            for token, _, _ in tokens:
                if token == "}":
                    break
                require(token not in ("{", "define", "attributes"), "invalid IR attribute group")
                values.append(token)
            else:
                raise ValueError("incomplete IR attribute group")
            groups[key] = tuple(values)
        elif word == "define":
            require(start > end, "overlapping IR definitions")
            name, refs, signature = header(tokens, pos)
            require(name not in result, "duplicate IR function")
            signatures[name] = signature
            uses[name] = {name_of(t) for t in signature if t.startswith("@")} - {name}
            attachments[name] = {t for t in signature if t.startswith("!")}
            depth = 1
            for token, end, offset in tokens:
                require(token != "define", "incomplete IR function")
                if token.startswith("#"):
                    refs.append((offset, token))
                elif token.startswith("!"):
                    attachments[name].add(token)
                elif token.startswith("@"):
                    uses[name].add(name_of(token))
                depth += (token == "{") - (token == "}")
                if depth == 0:
                    break
            else:
                raise ValueError("incomplete IR function")
            result[name] = (range(start, end + 1), "\n".join(lines[start-1:end]))
            if refs:
                references[name] = (text.rfind("\n", 0, pos) + 1, refs)

    resolved = {}
    for name, (pos, refs) in references.items():
        body = result[name][1]
        parts, last = [], 0
        for offset, key in refs:
            require(key in groups, "undefined IR attribute group " + key)
            at = offset - pos
            parts.extend((body[last:at], groups[key]))
            last = at + len(key)
        resolved[name] = (*parts, body[last:])
    interfaces = {name: tuple(groups.get(token, token) for token in signature)
                  for name, signature in signatures.items()}
    # A function referenced by an alias or a global can have indirect users.
    shared = {name_of(word) for word in top_level if word.startswith("@")}
    nodes, assembly = global_nodes(top_level, groups)
    nodes.update(metadata_nodes(top_level))
    decls = declarations(top_level, groups)
    shared_metadata = {t for body in decls.values() for t in body if isinstance(t, str) and t.startswith("!")}
    module = named_types(top_level), decls, assembly
    return ModuleIndex(result, resolved, module, interfaces, uses, shared, nodes, attachments, shared_metadata)


def definitions(text):
    return module_index(text).definitions


def selected(index, changed):
    return {name: body for name, (span, body) in index.items()
            if changed is None or not changed.isdisjoint(span)}


def functions(text, changed):
    names = selected(definitions(text), changed)
    require(names, "no changed IR functions")
    return names


def builds(report, target, directory):
    cache = report.setdefault("compilers", {})
    if target not in cache:
        cache[target] = {}
        try:
            for side in ("main", "patchedTree"):
                revision = report[side]
                binary = compilers.compiler(revision, target, directory)
                cache[target][side] = dict(revision=revision, path=str(binary), sha256=gisel.sha(binary))
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            cache[target]["error"] = str(exc)
    if "error" in cache[target]:
        raise ValueError(cache[target]["error"])
    return cache[target]


def compare_function(definition, old, new, directory, target):
    # For a plain AAPCS64 narrow integer result the upper bits of W0
    # are unspecified. Keep the full register for extended return types.
    prefix = [word for word, _, _ in islice(source_tokens(definition), 4)]
    narrow = (len(prefix) == 4 and prefix[0] == "define" and prefix[1] in ("i8", "i16")
              and prefix[2].startswith("@") and prefix[3] == "(")
    triple = target["triple"]
    scope = None
    defined = set()
    if (old and new and old != new
            and gisel.is_amdgpu(triple.partition("-")[0])
            and any("@llvm.amdgcn.readfirstlane" in line for line in old + new)):
        try:
            require(old[-1] == new[-1], "different readfirstlane returns")
            old, left = lane_arguments(old)
            new, right = lane_arguments(new)
        except ValueError as exc:
            return dict(status="UNSUPPORTED", reason=str(exc))
        defined = left | right
        scope = "per-lane i32 arguments to terminal llvm.amdgcn.readfirstlane calls"
    if (narrow and re.fullmatch(r"aarch64-unknown-(?:unknown|none|linux)(?:-\w+)?", triple)
            and old and new and old != new):
        def truncate(lines):
            out = OUTPUT.fullmatch(lines[-2]) if len(lines) >= 2 else None
            if (not out or out[1] != "$w0" or out[3] != "i32"
                    or lines[-1] != "RET_ReallyLR implicit $w0"):
                return None
            reg = fresh_prefix(lines, "%result")
            return [*lines[:-2], f"{reg}:_({prefix[1]}) = G_TRUNC {out[2]}(i32)",
                    f"$w0 = COPY {reg}({prefix[1]})", lines[-1]]

        left, right = truncate(old), truncate(new)
        if left and right:
            old, new = left, right
            scope = f"plain AAPCS64 {prefix[1]} return, low bits of $w0"
    row = gisel.compare(old, new, directory, None, False, target["layout"],
                        triple=triple, forward=True)
    if defined and row["status"] == "NO_GMIR_CHANGE":
        return dict(status="UNSUPPORTED", reason="freeze needs a guarded slice")
    if scope and "boundary" in row:
        if defined:
            inputs = row["boundary"]["inputs"]
            if not defined.issubset(inputs):
                return dict(status="UNSUPPORTED", reason="missing freeze input")
            decl, body = row["obligation"].split("\n", 1)
            guards = [f"pre %in{i} defined" for i, name in enumerate(inputs) if name in defined]
            row["obligation"] = "\n".join([decl, *guards, body])
            scope += " with defined " + ", ".join(sorted(defined))
        row["boundary"]["scope"] = scope
        if row["status"] == "PENDING":
            row["status"] = "SLICE_PENDING"
    return row


def has_vector_select(definition):
    words = [word for word, _, _ in source_tokens(definition)]
    return any(words[i:i+4] == ["=", "select", "<", "vscale"] for i, word in enumerate(words) if word == "=")


def compare(run, path, flags, cut, names, binaries, report):
    sides = {}
    def compile_dump(side, stage, label):
        dest = path.with_name(f'{report["pr"]}-{len(report["runs"])}-{label}.mir')
        # Keep the requested cut on both primary invocations. A reference
        # needs its own cut, with all other compiler options unchanged.
        args = flags if label == side else [f for f in flags if not f.startswith("-stop-")]
        try:
            run[label], sides[label] = gisel.compile_side(
                binaries[side]["path"], args, path, stage, dest, isolated=True)
        except (ValueError, subprocess.SubprocessError) as exc:
            status = "UNSUPPORTED" if isinstance(exc, ValueError) else "TOOL_ERROR"
            run[label] = dict(error=str(exc), status=status)
            sides[label] = {}

    def auxiliary(side, stage, label, name, source, check):
        # Cache failed dumps too. A missing reference affects its consumers,
        # never the primary comparisons of subsequent functions.
        if label not in sides:
            compile_dump(side, stage, label)
        info = run[label]
        if "error" in info:
            return dict(status=info.get("status", "TOOL_ERROR"), reason=info["error"],
                        source=source, stage=label, pr=report["pr"], file=run.get("file", str(path)),
                        function=name)
        try:
            require(info.get("triple") == b["triple"] and info.get("layout") == b["layout"],
                    "inconsistent auxiliary compiler target")
            before = sides[label].get(name)
            require(before, "missing auxiliary MachineFunction " + name)
            return dict(check(before), source=source)
        except ValueError as exc:
            return dict(status="UNSUPPORTED", reason=str(exc), source=source, stage=label)

    for side in binaries:
        compile_dump(side, cut, side)
    a, b = run["main"], run["patchedTree"]
    failures = {key: info for key, info in (("main", a), ("patchedTree", b))
                if "error" in info and (key == "patchedTree" or info.get("status") or info["error"] == "timeout")}
    if failures:
        tool_error = any(info.get("status") == "TOOL_ERROR" or info["error"] == "timeout"
                         for info in failures.values())
        run.update(status="TOOL_ERROR" if tool_error else "UNSUPPORTED", stage=cut,
                   reason="; ".join(f"{key}: {info['error']}" for key, info in failures.items()))
        if "error" in b:
            return
    require(b["triple"] and b["layout"], "missing patched llc output or target")
    if "error" not in a:
        require(a["triple"] == b["triple"] and a["layout"] == b["layout"],
                "inconsistent compiler targets")
    run["functions"] = {}
    for name, definition in names.items():
        # The MIR reader keeps YAML name scalars verbatim. A literal leading
        # quote in an IR name could otherwise match a different, quoted scalar.
        if name.startswith(("'", '"')):
            run["functions"][name] = dict(status="UNSUPPORTED", reason="ambiguous MIR name binding")
            continue
        old, new = (sides[k].get(name) for k in ("main", "patchedTree"))
        row = compare_function(definition, old, new, path.parent, b)
        run["functions"][name] = row
        if not new:
            if name not in sides["patchedTree"]:
                row["reason"] = "no matching MachineFunction in patched llc output"
            continue
        # A new legalization can leave main without a post-pass dump.
        # Compare the patched compiler with its own input independently.
        if cut == "after-legalizer" and not old:
            row["reference"] = auxiliary(
                "patchedTree", "legalizer", "preLegalizer", name, "patched llc before vs after legalizer",
                lambda before: compare_function(definition, before, new, path.parent, b))
        if (run["target"] == "RISCV" and cut in ("ir-translator", "legalizer")
                and has_vector_select(definition)):
            try:
                rewrite, boundary = riscv_select(definition, new)
                row.update(reference=dict(status="SLICE_PENDING", obligation=rewrite,
                                          source="IR vs patched llc", boundary=boundary))
            except ValueError as exc:
                row.update(reference=dict(status="UNSUPPORTED", reason=str(exc), source="IR vs patched llc"))
        if (run["target"] == "AArch64" and cut == "legalizer" and b["layout"].startswith("e")
                and any("@llvm.aarch64.neon.st" in line for line in (old or []) + new)):
            def store(before, body):
                rewrite, boundary = interleave(before, body)
                return dict(status="SLICE_PENDING", obligation=rewrite, boundary=boundary)

            for side, body in (("main", old), ("patchedTree", new)):
                source = f"{side} IRTranslator vs pre-legalizer"
                if not body:
                    row[side + "Store"] = dict(status="NO_COMPARABLE_GMIR", source=source,
                                              reason="missing pre-legalizer endpoint")
                    continue
                row[side + "Store"] = auxiliary(
                    side, "ir-translator", side + "Translator", name, source,
                    lambda before: store(before, body))


def analyze(report, file, path, text, changed, *, fresh=()):
    commands = list(gisel.runs(text))
    require(commands, "no explicit GlobalISel RUN")
    index = definitions(text)
    edited = selected(index, changed)
    whole = selected(index, None) if fresh else {}
    require(edited or whole, "no changed IR functions")
    for command in commands:
        names = whole if command in fresh else edited
        if not names:
            continue
        run = dict(file=file, input=path.name, command=command, source="main vs patched llc")
        try:
            # An expected diagnostic has no successful output to compare.
            # Never strip the wrapper and run the failing command as a proof.
            if gisel.expected_failure(command):
                report["runs"].append(dict(run, status="SKIPPED", source="negative LLVM test",
                                           reason="expected llc failure, diagnostic not checked"))
                continue
            flags = gisel.options(command)
            triple = gisel.ir_triple(flags, text)
            arch = triple.split("-")[0]
            target = {"aarch64": "AArch64", "arm64": "AArch64", "arm64ec": "AArch64",
                      "arm64e": "AArch64", "arm64_32": "AArch64",
                      "riscv32": "RISCV",
                      "riscv64": "RISCV", "x86_64": "X86", "arm": "ARM",
                      "mips": "Mips", "mipsel": "Mips", "mips64": "Mips", "mips64el": "Mips"}.get(arch)
            if re.fullmatch(r"i[3-6]86", arch):
                target = "X86"
            elif re.fullmatch(r"(?:arm|thumb)(?:eb)?(?:v[4-9][a-z0-9.]*)?", arch):
                target = "ARM"
            elif gisel.is_amdgpu(arch):
                target = "AMDGPU"
            require(target, "unsupported compiler target " + triple)
            try:
                binaries = builds(report, target, path.parent)
            except (ValueError, OSError, subprocess.SubprocessError) as exc:
                report["runs"].append(dict(run, target=target, stage="build",
                                           status="TOOL_ERROR", reason=str(exc)))
                continue
            for cut in gisel.cuts(flags, text, report["passHints"]):
                row = dict(run, cut=cut, target=target)
                try:
                    compare(row, path, flags, cut, names, binaries, report)
                except ValueError as exc:
                    row.update(status="UNSUPPORTED", reason=str(exc))
                report["runs"].append(row)
        except ValueError as exc:
            report["runs"].append(dict(run, status="UNSUPPORTED", reason=str(exc)))
