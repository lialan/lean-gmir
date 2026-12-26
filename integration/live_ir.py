"""Extract IR test obligations using isolated builds of the two LLVM trees."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import islice
import os
import re
import subprocess

import compilers
import gisel
import target_slices
from ir import source_tokens
from live_slices import bf16_fma_signs, call_argument, contraction_signs, interleave, lane_arguments, riscv_select, riscv_splat
from slices import OUTPUT, fresh_prefix
from target import CLOSE, OPEN, name_of as decode_name
from worker import require


def name_of(token):
    """Match escaped LLVM bytes with the UTF-8 name from the MIR reader."""
    raw = decode_name(token.encode("utf-8").decode("latin1"))
    require("\0" not in raw, "NUL in IR identifier")
    return raw.encode("latin1").decode("utf-8")


def index_tokens(text):
    """Normalize numeric references without losing original source offsets."""
    pending = None
    for word, line, offset in source_tokens(text):
        if pending:
            if word.startswith('"') and offset == pending[2] + 1:
                word, offset = "$" + word, offset - 1
            else:
                yield pending
            pending = None
        if word == "$":
            pending = word, line, offset
            continue
        if re.fullmatch(r"[!#]0[0-9]+", word):
            word = word[0] + (word[1:].lstrip("0") or "0")
        yield word, line, offset
    if pending:
        yield pending


def definition_header(tokens, start):
    """Find the body for live selection, including prefix data and inline metadata."""
    stack, refs, signature = [], [], []
    name = None
    arguments = False
    operands = 0
    for word, _, pos in tokens:
        require(pos - start < 1 << 16 and word not in ("define", "declare", "attributes"),
                "unsupported IR function header")
        signature.append(word)
        if not stack:
            if name is None and word.startswith("@"):
                name = name_of(word)
                require(name, "empty IR function name")
                continue
            if name is not None and not arguments:
                require(word == "(", "invalid IR function header")
                arguments = True
            elif arguments:
                if operands:
                    operands -= 1
                elif word == "{":
                    return name, refs, signature
                elif word in ("prefix", "prologue"):
                    operands = 2  # type and constant, each possibly an aggregate
                elif word == "!":
                    operands = 1  # inline metadata tuple
                elif word.startswith("#"):
                    refs.append((pos, word))
        if word in OPEN:
            stack.append(CLOSE[OPEN.index(word)])
        elif word in CLOSE:
            require(stack and stack.pop() == word, "unbalanced IR function header")
    raise ValueError("incomplete IR function header")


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
        require(j + 1 < len(words) and (
            words[j:j+2] == ["!", "{"] or
            re.fullmatch(r"![A-Za-z_][\w.]*", words[j]) and words[j+1] == "("),
            "invalid IR metadata node")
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
        if key == "source_filename" and words[i+1:i+2] == ["="]:
            require(i + 2 < len(words) and words[i+2].startswith('"'), "invalid source filename")
            shared.append((key, name_of("@" + words[i+2])))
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

    def changes(self, old):
        changed = {name for name in self.interfaces.keys() | old.interfaces.keys()
                   if self.interfaces.get(name) != old.interfaces.get(name)}
        affected = changed_nodes(self.nodes, old.nodes)
        # Named metadata, comdats and LLVM's special globals can affect
        # functions that never mention the corresponding symbol directly.
        shared_input = any(key.startswith(("$", "@llvm.")) or
                           (key.startswith("!") and not key[1:].isdecimal()) for key in affected)
        shared = (self.module != old.module or not changed.isdisjoint(self.shared | old.shared)
                  or shared_input or not affected.isdisjoint(self.shared_metadata | old.shared_metadata))
        changed.update(key[1:] for key in affected if key.startswith("@"))
        return shared, changed, affected

    def affected_users(self, old, *, changes=None):
        shared, changed, affected = changes or self.changes(old)
        if shared:
            # Layouts and call attributes can propagate through aliases and globals.
            return self.definitions.keys()
        return (name for name, refs in self.uses.items()
                if not changed.isdisjoint(refs) or not changed.isdisjoint(old.uses.get(name, ()))
                or not affected.isdisjoint(self.attachments[name])
                or not affected.isdisjoint(old.attachments.get(name, ())))


def module_index(text, *, unresolved=(), bodies=None):
    """Index definitions, resolved attributes, shared inputs and function dependencies."""
    text = gisel.yaml_breaks(text)
    tokens = index_tokens(text)
    result, groups, references = {}, {}, {}
    signatures, uses, attachments = {}, {}, {}
    top_level = []
    end = 0
    last_name = None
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
            begin = text.rfind("\n", 0, pos) + 1
            if start == end:
                # A changed line selects both functions. Keep each body
                # and its attribute offsets separate.
                span, _ = result[last_name]
                result[last_name] = span, text[last_begin:last_close]
                begin = pos
            name, refs, signature = definition_header(tokens, pos)
            require(name not in result, "duplicate IR function")
            signatures[name] = signature
            uses[name] = {name_of(t) for t in signature if t.startswith("@")} - {name}
            attachments[name] = {t for t in signature if t.startswith("!")}
            if bodies is not None:
                bodies[name] = signature.copy()
            depth = 1
            for token, end, offset in tokens:
                if bodies is not None:
                    bodies[name].append(token)
                require(token != "define", "incomplete IR function")
                # Debug records are instructions, not numeric attribute
                # references. Keep scanning their operands for metadata.
                if token == "#" and re.match(r"#dbg_(?:value|declare|assign|label)\s*\(", text[offset:offset+80]):
                    continue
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
            finish = text.find("\n", offset)
            result[name] = (range(start, end + 1), text[begin:finish if finish != -1 else None])
            last_name, last_begin, last_close = name, begin, offset + 1
            if refs:
                references[name] = (begin, refs)

    # Retain opaque, *unchanged* unresolved IDs only for live test
    # selection. They never imply attributes, FP modes or preconditions.
    for key in unresolved:
        groups.setdefault(key, ("unresolved", key))
    resolved = {}
    for name, (pos, refs) in references.items():
        body = result[name][1]
        parts, last = [], 0
        for offset, key in refs:
            require(key in groups, "undefined IR attribute group " + key)
            at = offset - pos
            parts.extend((body[last:at], groups[key]))
            last = re.compile(r"#[0-9]+").match(body, at).end()
        resolved[name] = (*parts, body[last:])
    if bodies is not None:
        for name, words in bodies.items():
            bodies[name] = tuple(groups.get(token, token) for token in words)
    interfaces = {name: tuple(groups.get(token, token) for token in signature)
                  for name, signature in signatures.items()}
    # A function referenced by an alias or a global can have indirect users.
    shared = {name_of(word) for word in top_level if word.startswith("@")}
    nodes, assembly = global_nodes(top_level, groups)
    nodes.update(metadata_nodes(top_level))
    decls = declarations(top_level, groups)
    require(result.keys().isdisjoint(decls), "duplicate IR declaration and definition")
    require(all("@" + name not in nodes for name in result.keys() | decls.keys()),
            "duplicate global and function name")
    shared_metadata = {t for body in decls.values() for t in body if isinstance(t, str) and t.startswith("!")}
    module = named_types(top_level), decls, assembly
    return ModuleIndex(result, resolved, module, interfaces, uses, shared, nodes, attachments, shared_metadata)


def unresolved_ids(text):
    words = [t for t, _, _ in index_tokens(text)]
    refs = {t for t in words if re.fullmatch(r"#[0-9]+", t)}
    return refs - {t for prev, t in zip(words, words[1:]) if prev == "attributes"}


def definitions(text):
    return module_index(text).definitions


def selected(index, changed):
    return {name: body for name, (span, body) in index.items()
            if changed is None or not changed.isdisjoint(span)}


def functions(text, changed):
    names = selected(definitions(text), changed)
    require(names, "no changed IR functions")
    return names


def trusted_tool(report, revision, target):
    from pathlib import Path
    tools = report["_tools"]
    targets = tools.get(revision) if isinstance(tools, dict) else None
    entry = targets.get(target) if isinstance(targets, dict) else None
    require(isinstance(entry, dict), f"no trusted {target} for {revision}")
    require(isinstance(entry.get("path"), str) and Path(entry["path"]).is_absolute()
            and isinstance(entry.get("rules", {}), dict), "invalid trusted tool entry")
    binary = Path(entry["path"]).resolve(strict=True)
    require(binary.is_file(), "expected a regular file for " + target)
    require(binary.stat().st_size, "empty trusted tool " + target)
    actual = gisel.sha(binary)
    require(entry.get("sha256") == actual, "trusted tool hash mismatch")
    require(os.access(binary, os.X_OK), "trusted tool is not executable: " + target)
    info = dict(revision=revision, path=str(binary), sha256=actual, trustedLocal=True,
                rules=entry.get("rules", {}))
    if target != "GlobalISelTests":
        info["version"] = compilers.version(binary, actual, revision)
    return info


def builds(report, target, directory, *, assertions=False):
    cache = report.setdefault("assertCompilers" if assertions else "compilers", {})
    trusted = "_tools" in report
    key = target + ("-assert" if assertions else "")
    require(report.get("main") and report.get("patchedTree"), "missing compiler revision")
    revisions = {side: report[side] for side in ("main", "patchedTree")}
    pair = cache.get(target, {})
    if "error" in pair:
        if pair.get("revisions") == revisions and pair.get("trustedLocal") == trusted:
            raise ValueError(pair["error"])
    elif all(pair.get(side, {}).get("revision") == revision and
             bool(pair[side].get("trustedLocal")) == trusted for side, revision in revisions.items()):
        return pair
    pair = cache[target] = {}
    try:
        for side, revision in revisions.items():
            if side == "patchedTree" and revision == revisions["main"]:
                pair[side] = dict(pair["main"])
            elif trusted:
                pair[side] = trusted_tool(report, revision, key)
            else:
                binary = compilers.compiler(revision, target, directory, assertions=assertions)
                pair[side] = dict(revision=revision, path=str(binary), sha256=gisel.sha(binary))
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        message = f"{side} {key} {revision}: {exc}"
        pair.update(error=message, revisions=revisions, trustedLocal=trusted)
        raise ValueError(message) from exc
    return pair


def compare_function(definition, old, new, directory, target):
    # For a plain AAPCS64 narrow integer result the upper bits of W0
    # are unspecified. Keep the full register for extended return types.
    prefix = [word for word, _, _ in islice(source_tokens(definition), 4)]
    narrow = (len(prefix) == 4 and prefix[0] == "define" and prefix[1] in ("i8", "i16")
              and prefix[2].startswith("@") and prefix[3] == "(")
    triple = target["triple"]
    arch = triple.partition("-")[0]
    if (old and new and old != new and arch in ("i386", "i486", "i586", "i686")
            and target["layout"].startswith("e") and any("G_FRAME_INDEX" in line for line in old)):
        try:
            return target_slices.comparison("stackpair LE", old, new,
                "split stack transfers, same PHI edges and consumers",
                "same private frame objects, aligned valid 8-byte slots, no intervening observer")
        except ValueError:
            pass
    if (old and new and old != new and gisel.is_amdgpu(arch)
            and any(" G_FMUL " in line for line in old)
            and any("G_FMA " in line or "G_FMAD " in line for line in new)):
        try:
            text, boundary = contraction_signs(old, new)
            return dict(status="SLICE_PENDING", obligation=text, boundary=boundary)
        except ValueError:
            pass  # Keep general comparison available for other forms.
    if old and new and old != new and arch in ("riscv32", "riscv64"):
        try:
            if any(" = G_SPLAT_VECTOR " in s for s in old) and any(
                    " = G_VMV_S_X_VL " in s or " = G_INSERT_VECTOR_ELT " in s for s in old):
                text, boundary = riscv_splat(old, new, arch)
                return dict(status="SLICE_PENDING", obligation=text, boundary=boundary)
            if arch == "riscv64" and any(" = G_PTRTOINT " in s for s in old):
                text, boundary = call_argument(old, new, target["layout"])
                return dict(status="SLICE_PENDING", obligation=text, boundary=boundary)
        except ValueError:
            pass  # Fall back to the general comparison.
    scope = None
    if old and new and old != new and arch in ("aarch64", "arm64"):
        if suffix := target_slices.after_loads(old, new):
            old, new = suffix
            scope = "pointer comparisons on shared outputs of identical LD3 loads"
    defined = set()
    if (old and new and old != new
            and gisel.is_amdgpu(triple.partition("-")[0])
            and not any(":sgpr(" in line for line in old + new)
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


def isolated_freeze(definition, name, path, flags, binaries, run_id):
    """Recover a separate comparison for a self-contained numeric freeze.

    Only retry leaf inputs that match the scalarization model. In particular,
    do not retry a pointer-vector legalization loop. No edited whole-module
    endpoint is replaced by the result of this smaller compilation.
    """
    if not any(flag.startswith("-mtriple=") for flag in flags):
        return
    body = "\n".join(line for line in definition.splitlines() if not line.lstrip().startswith(";"))
    reg = r"%[A-Za-z_0-9.]+"
    ptr = r"ptr addrspace\(1\) "
    if not re.fullmatch(
            rf"define void @{re.escape(name)}\({ptr}({reg}), {ptr}({reg})\) \{{\s+"
            rf"({reg}) = load (<7 x (?:i64|double)>), {ptr}\1\s+"
            rf"({reg}) = freeze \4 \3\s+store \4 \5, {ptr}\2\s+ret void\s+\}}\s*", body):
        return
    import hashlib
    data = (body + "\n").encode()
    tag = hashlib.sha256(data).hexdigest()
    case = path.with_name(f"{run_id}-{tag}.ll")
    row = dict(source="isolated numeric freeze, main vs patched after legalizer", input=case.name, sha256=tag)
    sides = {}
    try:
        case.write_bytes(data)
        for side, tool in binaries.items():
            dest = case.with_suffix("." + side + ".mir")
            info, functions = gisel.compile_side(tool["path"], flags, case, "after-legalizer", dest,
                                                isolated=not tool.get("trustedLocal"))
            row[side] = info
            if "error" in info:
                return dict(row, status=info.get("status", "COMPILATION_FAILURE"), reason=info["error"])
            require(set(functions) == {name} and functions[name], "missing isolated function")
            sides[side] = functions[name]
        a, b = row["main"], row["patchedTree"]
        require(a["triple"] == b["triple"] and a["layout"] == b["layout"], "different isolated targets")
        row.update(compare_function(body, sides["main"], sides["patchedTree"], path.parent, b))
    except ValueError as exc:
        row.update(status="UNSUPPORTED", reason=str(exc))
    except (OSError, subprocess.SubprocessError) as exc:
        row.update(status="TOOL_ERROR", reason=str(exc))
    return row


def compare(run, path, flags, cut, names, binaries, report):
    sides = {}
    def compile_dump(side, stage, label):
        dest = path.with_name(f'{report["pr"]}-{len(report["runs"])}-{label}.mir')
        # Keep the requested cut on both primary invocations. A reference
        # needs its own cut, with all other compiler options unchanged.
        args = flags if label == side else [f for f in flags if not f.startswith("-stop-")]
        try:
            run[label], sides[label] = gisel.compile_side(
                binaries[side]["path"], args, path, stage, dest,
                isolated=not binaries[side].get("trustedLocal"))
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
        if tool_error:
            run["failureKind"] = next((v["failureKind"] for v in failures.values() if "failureKind" in v),
                                      "LLC_ERROR")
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
        if (cut == "amdgpu-reg-bank-select" and old and new and row["status"] == "UNSUPPORTED"
                and any("_(bf16) = G_FABS " in line for line in new)
                and any("contract G_FMA " in line for line in new)):
            # A legalized BF16 product may already be a rounding DAG. Expose
            # an alternate boundary and keep the same-cut failure visible.
            def signs(before):
                text, boundary = bf16_fma_signs(before, new)
                return dict(status="SLICE_PENDING", obligation=text, boundary=boundary)

            alternate = auxiliary("main", "legalizer", "mainPreLegalizer", name,
                                  "main before legalizer vs patched before register bank selection", signs)
            if alternate["status"] == "SLICE_PENDING":
                row = dict(alternate, sameCut=row)
            else:
                row["reference"] = alternate
        run["functions"][name] = row
        if not new:
            if name not in sides["patchedTree"]:
                row["reason"] = "no matching MachineFunction in patched llc output"
            continue
        if cut == "instruction-select" and run["target"] == "Mips":
            order = "LE" if gisel.byte_order(b["layout"]) else "BE"
            row["reference"] = auxiliary(
                "patchedTree", "after-instruction-select", "selected", name,
                "patched llc before vs after instruction selection",
                lambda selected: target_slices.comparison("mips msa " + order, new, selected,
                    "MSA load/store addresses, data and immediate range",
                    "valid 32-bit pointers, object encoding excluded"))
        # A new legalization can leave main without a post-pass dump.
        # Compare the patched compiler with its own input independently.
        if cut == "after-" + gisel.BANK_LEGALIZE:
            # A missing main endpoint is not a proof. Keep that row and
            # record a separate comparison at the actual pass boundary,
            # including when both compilers succeed or main times out.
            if not old and a.get("exit") and "error" in a:
                run["compilerTransition"] = "main failed, patched compiler emitted banked MIR"
            row["reference"] = auxiliary(
                "patchedTree", gisel.BANK_LEGALIZE, "bankSelected", name,
                "patched llc before vs after AMDGPU RegBankLegalize",
                lambda before: compare_function(definition, before, new, path.parent, b))
        if cut == "after-legalizer" and not old:
            row["reference"] = auxiliary(
                "patchedTree", "legalizer", "preLegalizer", name, "patched llc before vs after legalizer",
                lambda before: compare_function(definition, before, new, path.parent, b))
            if run["target"] == "RISCV" and any("<vscale x " in line for line in new):
                header = "rvvcast " + b["triple"].partition("-")[0].removeprefix("riscv")
                if any(" = G_VMSET_VL " in line for line in new):
                    row["reference"] = auxiliary(
                        "patchedTree", "legalizer", "preLegalizer", name,
                        "patched llc before vs after legalizer",
                        lambda before: target_slices.comparison(header, before, new,
                            "VLMAX mask and BF16 conversion through f32",
                            "finite significands on nested grids, RNE, no exceptional values or FP flags"))
                elif any(" = G_FPTOSI " in line or " = G_FPTOUI " in line for line in new):
                    row["selection"] = auxiliary(
                        "patchedTree", "after-instruction-select", "selected", name,
                        "patched llc after legalizer vs after instruction selection",
                        lambda selected: target_slices.comparison(header, new, selected,
                            "all active lanes, signed or unsigned RTZ on defined inputs",
                            "RVV VLMAX, no floating-point exception flags"))
            if (a.get("error") == "timeout" and run["target"] == "AMDGPU" and len(names) <= 8
                    and "after-" + gisel.BANK_LEGALIZE in report.get("passHints", ())):
                isolated = isolated_freeze(definition, name, path, flags, binaries,
                                           f'{report["pr"]}-{len(report["runs"])}')
                if isolated:
                    row["isolatedLegalizer"] = isolated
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


def analyze(report, file, path, text, changed, *, fresh=(), per_run=None):
    commands = list(gisel.runs(text))
    require(commands, "no explicit GlobalISel RUN")
    unresolved = unresolved_ids(text)
    index = module_index(text, unresolved=unresolved).definitions
    if unresolved:
        report.setdefault("unresolvedAttributes", {})[file] = sorted(unresolved)
    edited = selected(index, changed)
    whole = selected(index, None) if fresh else {}
    require(edited or whole, "no changed IR functions")
    for command in commands:
        names = whole if command in fresh else edited
        if not names:
            continue
        run = dict(file=file, input=path.name, command=command, source="main vs patched llc")
        if command not in fresh and per_run is not None and command in per_run:
            names = {name: body for name, body in names.items() if name in per_run[command]}
            if not names:
                report["runs"].append(dict(run, unaffected="only other FileCheck prefixes changed"))
                continue
        try:
            # An expected diagnostic has no successful output to compare.
            # Never strip the wrapper and run the failing command as a proof.
            if gisel.expected_failure(command):
                from live_checks import negative_test
                negative_test(report, run, path)
                report["runs"].append(run)
                continue
            flags = gisel.options(command)
            # A patched-only manifest can check the original target output.
            # Comparing an earlier generic cut requires two revisions.
            if not report.get("main") and (gisel.LATE_STOPS.intersection(flags) or "_tools" in report):
                raise ValueError("diagnostic without a base compiler")
            triple = gisel.ir_triple(flags, text)
            arch = triple.split("-")[0]
            target = gisel.ir_backend(arch)
            require(target, "unsupported compiler target " + triple)
            stages = gisel.cuts(flags, text, report["passHints"])
            if (arch in ("mips", "mipsel") and "-filetype=obj" in flags
                    and "-mcpu=mips32r5" in flags and not any(f.startswith("-stop-") for f in flags)
                    and any("+msa" in f[7:].split(",") for f in flags if f.startswith("-mattr="))):
                stages = ["instruction-select"]
            try:
                binaries = builds(report, target, path.parent)
            except (ValueError, OSError, subprocess.SubprocessError) as exc:
                failure = dict(run, target=target, stage="build", status="TOOL_ERROR", reason=str(exc),
                               failureKind="TOOLCHAIN")
                from live_checks import snapshot_test
                snapshot_test(report, failure, path)
                report["runs"].append(failure)
                continue
            for cut in stages:
                row = dict(run, cut=cut, target=target)
                try:
                    compare(row, path, flags, cut, names, binaries, report)
                except ValueError as exc:
                    row.update(status="UNSUPPORTED", reason=str(exc))
                report["runs"].append(row)
        except ValueError as exc:
            from live_checks import snapshot_test
            run.update(status="UNSUPPORTED", reason=str(exc))
            snapshot_test(report, run, path)
            report["runs"].append(run)
