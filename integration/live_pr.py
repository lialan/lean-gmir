"""Extract local obligations from changed LLVM CodeGen tests on patched main."""
from collections import Counter
from contextlib import contextmanager
import fcntl
import hashlib
import json
import re
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

from compilers import REPO, git

import gisel
import float_env
import live_ir
import live_checks
import live_slices
import target_slices
import reduction_slice
from live_slices import aarch64_gpr, amdgpu_sext_inreg, riscv_insert, vscale_bound, vscale_values
from mir import REGISTER, TYPE, bindings, shape
from slices import fresh_prefix
from target import modules
from worker import digest, require


def file_changes(item, text):
    """Validate both hunk ranges and recover the old lines with surviving head coordinates."""
    require(item.get("patch"), "missing file diff")
    # Count hunk records as Git does. Only convert the resulting coordinates
    # to LLVM's logical lines after validating both sides of the patch.
    lines = [line.removesuffix("\r") for line in text.split("\n")]
    if not lines[-1]:
        lines.pop()
    added, old = set(), []
    pos = 1
    old_left = new_left = 0
    hunk = changed = record = False
    old_eof = new_eof = False
    # Git uses LF as its record separator. Form feeds, NEL and other Unicode
    # line separators are ordinary bytes in comments and quoted strings.
    for line in item["patch"].removesuffix("\n").split("\n"):
        line = line.removesuffix("\r")
        if m := re.match(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@(?: |$)", line):
            require(not old_eof and not new_eof, "diff hunk after end of file")
            require(old_left == new_left == 0, "incomplete file diff")
            require(not hunk or changed, "unchanged diff hunk")
            hunk, changed, record = True, False, False
            old_left, new_left = int(m[2] or 1), int(m[4] or 1)
            require(old_left or new_left, "empty diff hunk")
            start = int(m[3]) + (new_left == 0)
            require(pos <= start <= len(lines)+1, "invalid diff range")
            old.extend((i, lines[i-1]) for i in range(pos, start))
            require(len(old)+1 == int(m[1]) + (old_left == 0), "inconsistent diff ranges")
            pos = start
        elif line == r"\ No newline at end of file":
            require(record, "misplaced newline marker")
            if record != "+":
                old_eof = True
                require(not old_left, "records after old end of file")
            if record != "-":
                new_eof = True
                require(not new_left and not text.endswith("\n"), "invalid new end of file")
            record = False
            continue
        else:
            require(hunk and line.startswith((" ", "+", "-")), "invalid diff line")
            record = line[0]
            changed |= line[0] != " "
            if line[0] != "+":
                old.append((pos if line[0] == " " else None, line[1:]))
                old_left -= 1
            if line[0] != "-":
                require(pos <= len(lines) and lines[pos-1] == line[1:], "diff disagrees with head")
                if line[0] == "+":
                    added.add(pos)
                pos += 1
                new_left -= 1
            require(min(old_left, new_left) >= 0, "incomplete file diff")
    require(not (old_eof or new_eof) or pos == len(lines)+1, "unchanged lines after end of file")
    old.extend((i, lines[i-1]) for i in range(pos, len(lines)+1))
    deleted = sum(i is None for i, _ in old)
    require(old_left == new_left == 0 and len(added) == item["additions"]
            and deleted == item.get("deletions", deleted), "incomplete file diff")
    require(hunk and changed, "missing diff change")
    if "\r" not in text and "\r" not in item["patch"]:
        return added, lines, old
    expanded, starts, edits = [], {}, set()
    for i, line in enumerate(lines, 1):
        starts[i] = len(expanded) + 1
        expanded.extend(line.split("\r"))
        if i in added:
            edits.update(range(starts[i], len(expanded) + 1))
    previous = [(None if i is None else starts[i] + offset, part)
                for i, line in old for offset, part in enumerate(line.split("\r"))]
    return edits, expanded, previous


def new_commands(text, previous, *, mir):
    """Select whole-file RUNs by command and effective target, independent of order."""
    current = set(gisel.runs(text, mir=mir, filecheck=mir))
    old = set(gisel.runs(previous, mir=mir, filecheck=mir))
    fresh = current - old
    fields = gisel.target_fields(text, indicators=mir)
    try:
        prior = gisel.target_fields(previous, indicators=mir)
    except ValueError:
        # A repaired module can make any old pipeline newly usable.
        return current
    if fields != prior:
        for command in current & old:
            try:
                if mir:
                    # This also checks conflicts and inferred vs explicit layouts.
                    changed = pipeline(command, text) != pipeline(command, previous)
                else:
                    flags = gisel.options(command)
                    changed = (fields["layout"] != prior["layout"] or
                               gisel.ir_triple(flags, text) != gisel.ir_triple(flags, previous))
            except ValueError:
                # A newly valid target needs full coverage. Invalid head RUNs
                # are diagnosed by their own analysis, never by a sibling.
                changed = True
            if changed:
                fresh.add(command)
    return fresh


FALLBACK = re.compile(r"warning: Instruction selection used fallback path for ([-\w.$]+)")


def check_owner(value, definitions):
    """Resolve literal labels. FileCheck's two line anchors carry no symbol bytes."""
    label = value.strip().removeprefix("{{^}}").removesuffix("{{$}}").strip()
    if "{{" in label or "[[" in label:
        return None
    if warning := FALLBACK.fullmatch(label):
        return warning[1]
    if definition := re.fullmatch(r'define[ \t]+[^@"()]+(@(?:[-\w.$]+|"(?:[^"\\]|\\.)*"))\(', label):
        label = definition[1]
    if annotated := re.fullmatch(r"([-\w.$]+):[ \t]+(?://|#)[ \t]*@([-\w.$]+)", label):
        symbol, comment = annotated.groups()
        if symbol not in (comment, "_" + comment):
            return None
        return comment
    try:
        if re.match(r"name:[ \t]+", label):
            return gisel.yaml_scalar(label[5:].strip())
        if label.startswith("@"):
            symbol = label.removesuffix("(")
            if re.fullmatch(r'@(?:[-\w.$]+|"(?:[^"\\]|\\.)*")', symbol):
                return live_ir.name_of(symbol)
            return None
        label = label.removesuffix(":")
        if label.startswith('"'):
            label = gisel.yaml_scalar(label)
        if label not in definitions and label.startswith("_"):
            return label[1:]
        return label
    except ValueError:
        return None


def leading_checks(text, index, changed, *, groups=None):
    """Follow labels within each RUN's active prefixes, including trailing blocks."""
    if not changed or not index.definitions:
        return
    if groups is None:
        groups = set(ir_prefixes(gisel.runs(text)).values())
    lines = gisel.yaml_breaks(text).split("\n")
    starts = {}
    for name, (span, _) in index.definitions.items():
        starts.setdefault(span.start, set()).add(name)
    last = max(span.stop for span, _ in index.definitions.values())
    owners = set()
    for group in groups or {"CHECK"}:
        find = check_directive(group.split(","))
        # A leading block belongs only to the immediately following definition.
        # A trailing block needs its own explicit owner.
        pending = set()
        owner = None
        for number, raw in enumerate(lines, 1):
            line = raw.lstrip()
            if line and not line.startswith(";"):
                if number in starts:
                    owners.update(starts[number] & pending)
                pending.clear()
                owner = None
                continue
            match = find(line)
            if not match:
                continue
            kind = match["kind"]
            value = (match["value"] or "").strip()
            if kind == "-LABEL":
                owner = check_owner(value, index.definitions)
            if number not in changed:
                continue
            if owner in index.definitions:
                if number >= last:
                    owners.add(owner)
                else:
                    pending.add(owner)
            if kind in (None, "-NEXT", "-DAG") or re.fullmatch(r"-COUNT-0*1", kind):
                warning = FALLBACK.fullmatch(value)
                if warning and warning[1] in index.definitions:
                    owners.add(warning[1])
    yield from sorted(owners)


def ir_prefixes(commands):
    groups = {}
    for run in commands:
        try:
            groups[run] = filecheck_prefixes(run, discover=True)
        except ValueError:
            continue
    return groups


def ir_run_owners(commands, sides, shared):
    """Project check edits onto each valid RUN, retaining ordinary IR edits."""
    owners = {group: set(shared) for group in set(commands.values())}
    for text, index, changed in sides:
        if not changed:
            continue
        # Non-GlobalISel llc siblings also own checks. Discover their
        # prefixes without ever selecting their commands for compilation.
        siblings = ir_prefixes(line for line in gisel.run_lines(text) if line.startswith("llc "))
        groups = set(siblings.values()) | owners.keys()
        lines = gisel.yaml_breaks(text).split("\n")
        comments = {i: lines[i-1] for i in changed if lines[i-1].lstrip().startswith(";")}
        active = {}
        for group in groups:
            find = check_directive(group.split(","))
            active[group] = {i for i, line in comments.items() if find(line)}
        ordinary = changed.difference(*active.values())
        for group, names in owners.items():
            edits = ordinary | active[group]
            names.update(live_ir.selected(index.definitions, edits))
            names.update(leading_checks(text, index, edits, groups={group}))
    return {command: owners[group] for command, group in commands.items()}


def ir_selection(item, text, *, removed=None, per_run=None):
    """Return changed IR lines for existing RUNs and the RUNs covering all definitions."""
    if item["status"] == "added":
        return None, set()
    added, _, old = file_changes(item, text)
    before = "\n".join(line for _, line in old)
    deleted = {i for i, (pos, _) in enumerate(old, 1) if pos is None}
    common = live_ir.unresolved_ids(text) & live_ir.unresolved_ids(before)
    commands = ir_prefixes(gisel.runs(text)) if per_run is not None else {}
    now, then = ({}, {}) if commands else (None, None)
    current = live_ir.module_index(text, unresolved=common, bodies=now)
    previous = live_ir.module_index(before, unresolved=common, bodies=then)
    affected = set(current.affected_users(previous))
    if commands:
        # Compare tokenized bodies after resolving attributes. An edit to
        # a multiline string or an attribute group must reach every RUN,
        # even when a changed line by itself looks like a pure directive.
        shared = affected | {name for name in now if now[name] != then.get(name)}
        sides = ((text, current, added), (before, previous, deleted))
        per_run.update(ir_run_owners(commands, sides, shared))
    owners = set(leading_checks(text, current, added))
    owners.update(leading_checks(before, previous, deleted))
    endpoints = Counter(i for span, _ in current.definitions.values() for i in {span.start, span.stop - 1})
    for name, (span, body) in previous.definitions.items():
        if name not in current.definitions:
            if removed is not None and not deleted.isdisjoint(span):
                removed.add(name)
            continue
        new_span, new_body = current.definitions[name]
        prior, resolved = previous.resolved.get(name), current.resolved.get(name)
        if prior is not None and prior == resolved and body != new_body:
            # Only the group numbers changed. Keep any edits outside this definition.
            added.difference_update(i for i in new_span if endpoints[i] <= 1)
        elif not deleted.isdisjoint(span) or prior != resolved:
            added.add(new_span.start)
    added.update(current.definitions[name][0].start for name in owners if name in current.definitions)
    added.update(current.definitions[name][0].start for name in affected)
    return added, new_commands(text, before, mir=False)


def changed_lines(item, text, *, removed=None):
    """Union of selected lines across RUNs. None selects the entire head."""
    lines, fresh = ir_selection(item, text, removed=removed)
    return None if fresh else lines


def changed_documents(docs, changed, directive):
    """Track document starts in head coordinates, including across a name change."""
    for doc in docs:
        for pos, line in doc.rows:
            content = line.strip()
            if pos in changed and content and (
                    not content.startswith(("#", ";")) or directive(content)):
                yield doc.start, doc.name
                break


def filecheck_prefixes(run, text=None, *, definitions=None, discover=False):
    tail = shlex.split(run.partition("|")[2])
    require(tail and tail[0] == "FileCheck" and tail.count("%s") == 1, "expected FileCheck")
    flags = iter(tail[1:])
    prefixes, switches, presets = [], {}, {}
    for flag in flags:
        if flag == "%s":
            continue
        key, sep, value = flag.partition("=")
        if preset := re.fullmatch(r"-D(\$?[A-Za-z_][A-Za-z_0-9]*)=([A-Za-z_][A-Za-z_0-9]*)", flag):
            require((text or discover) and preset[1] not in presets, "invalid or duplicate FileCheck definition")
            presets[preset[1]] = preset[2]
            continue
        option = key.removeprefix("-").removeprefix("-")
        if key.startswith("-") and option in (
                "dump-input", "dump-input-filter", "dump-input-context", "enable-var-scope",
                "allow-unused-prefixes", "allow-empty", "v", "vv", "color", "allow-deprecated-dag-overlap",
                "ignore-case", "match-full-lines", "strict-whitespace"):
            require(option not in switches, "duplicate " + option)
            if option.startswith("dump-input") and not sep:
                value = next(flags, "")
            if option == "dump-input":
                valid = value in ("always", "fail", "never")
            elif option == "dump-input-filter":
                valid = value in ("all", "annotation-full", "annotation", "error")
            elif option == "dump-input-context":
                valid = gisel.decimal_value(value, 32)
            elif option in ("ignore-case", "match-full-lines", "strict-whitespace"):
                valid = value == "false"
            else:
                valid = not sep or value in ("true", "false")
            require(valid, "invalid " + option)
            switches[option] = value != "false"
            continue
        require(re.fullmatch(r"--?check-prefix(es)?", key), "invalid check prefixes")
        if not sep:
            value = next(flags, "")
            require(not value.startswith("-"), "invalid check prefixes")
        require(re.fullmatch(r"[\w-]+(?:,[\w-]+)*", value, re.ASCII),
                "invalid check prefixes")
        prefixes.extend(value.split(","))
    require(len(set(prefixes)) == len(prefixes), "duplicate check prefix")
    require(not {"COM", "RUN"}.intersection(prefixes), "reserved FileCheck comment prefix")
    # A chain can be complete under only one of several prefixes. FileCheck
    # still requires every requested prefix somewhere in the entire file.
    if text is not None and len(prefixes) > 1 and not switches.get("allow-unused-prefixes"):
        find = check_directive(prefixes)
        used = {m["prefix"] for line in gisel.yaml_breaks(text).split("\n") if (m := find(line))}
        missing = [name for name in prefixes if name not in used]
        require(not missing, "unused FileCheck prefixes: " + ", ".join(missing))
    if presets and not discover:
        find = check_directive(prefixes or ["CHECK"])
        values = [m["value"] or "" for line in gisel.yaml_breaks(text).split("\n") if (m := find(line))]
        for name in presets:
            require(any("[[" + name + "]]" in v for v in values), "unused FileCheck definition")
        if switches.get("enable-var-scope"):
            presets = {key: v for key, v in presets.items() if key.startswith("$")}
        if definitions is not None:
            definitions.update(presets)
    return ",".join(prefixes) or "CHECK"


def check_directive(prefixes):
    """Find the first active directive. FileCheck scans the whole input line."""
    names = "|".join(map(re.escape, sorted(prefixes, key=len, reverse=True)))
    # FileCheck commits to the longest matching prefix before parsing
    # the suffix. Error directives must participate in edit selection too.
    pattern = re.compile(
        r"(?<![A-Za-z0-9_-])(?:(?:COM|RUN):|(?P<prefix>(?>" + names + r"))"
        r"(?:(?P<kind>-(?:LABEL|NEXT|SAME|NOT|DAG|EMPTY|COUNT-[0-9]+))?"
        r"(?P<modifier>\{[^:]*\})?:\s*(?P<value>.*)|"
        r"(?P<invalid>[-_]COUNT-|_(?:LABEL|NEXT|SAME|NOT|DAG|EMPTY)(?=[:{])|"
        r"-(?:NOT-(?:DAG|NEXT|SAME|EMPTY)|(?:DAG|NEXT|SAME|EMPTY)-NOT):)))")

    def find(line):
        # COM and RUN consume the line, as does a pattern containing another prefix.
        match = pattern.search(line)
        return match if match and match["prefix"] is not None else None

    return find


def check_prefixes(text, *, mir=True):
    prefixes = {"CHECK"}
    for run in gisel.runs(text, mir=mir, filecheck=mir):
        try:
            prefixes.update(filecheck_prefixes(run, discover=True).split(","))
        except ValueError:
            # pipeline reports invalid RUNs separately. Keep valid RUNs usable.
            continue
    return prefixes


def embedded_changes(embedded, earlier, docs, prior):
    """Select changed IR owners and MIR users without inferring proof assumptions."""
    names = {doc.name for doc in docs}
    if len(embedded) > 1 or len(earlier) > 1:
        return names
    text, before = (a[0] if a else "" for a in (embedded, earlier))
    current, old = {}, {}
    try:
        common = live_ir.unresolved_ids(text) & live_ir.unresolved_ids(before)
        head = live_ir.module_index(text, unresolved=common, bodies=current)
        base = live_ir.module_index(before, unresolved=common, bodies=old)
        changes = head.changes(base)
        shared, symbols, nodes = changes
        if shared:
            return names
        affected = set(head.affected_users(base, changes=changes))
        for name in names:
            now, then = current.get(name), old.get(name)
            # A file without an IR module supplies implicit void owners.
            # Don't make a plain stub a change to every sibling when an
            # entire module is added or removed for one function's attributes.
            if (not embedded or not earlier) and (now or then) == (
                    "void", "@" + name, "(", ")", "{", "ret", "void", "}"):
                continue
            if now != then:
                affected.add(name)
        # Machine instructions and YAML properties may be the only users
        # of a symbol or metadata node. Include references in deleted lines.
        if symbols or nodes:
            refs = re.compile(r'@"(?:[^"\\]|\\.)*"|@[-\w.$]+|![0-9]+')
            for doc in (*docs, *prior):
                for _, line in doc.rows:
                    if line.lstrip().startswith(("#", ";")):
                        continue
                    for word in refs.findall(line):
                        if (word.startswith("@") and live_ir.name_of(word) in symbols or
                                word.startswith("!") and "!" + (word[1:].lstrip("0") or "0") in nodes):
                            affected.add(doc.name)
        return names & affected
    except ValueError:
        # A partially indexed module cannot justify dropping a sibling.
        return names


def changed_functions(item, text, *, banked=False, removed=None, prefix=None, command=None, docs=None):
    if docs is None:
        docs = list(gisel.mir_documents(enumerate(gisel.yaml_breaks(text).split("\n"), 1)))
    functions = gisel.machine_functions(docs, "dump", banked=banked)
    if item["status"] == "added":
        return functions
    added, _, old = file_changes(item, text)
    prior = list(gisel.mir_documents(old))
    prefixes = prefix.split(",") if prefix else check_prefixes(text)
    directive = check_directive(prefixes)
    # All deleted lines have pos=None. Count them before matching by owner
    # so an unowned deleted directive cannot hide behind a sibling change.
    deleted = sum(1 for pos, line in old if pos is None and directive(line))
    if deleted:
        owned = sum(1 for doc in prior for pos, line in doc.rows if pos is None and directive(line))
        require(owned == deleted, "deleted FileCheck directive outside a MachineFunction")
    current = dict(changed_documents(docs, added, directive))
    selected = set(current.values())
    before = "\n".join(line for _, line in old)
    previous = gisel.machine_functions(prior, "dump", banked=banked)
    for start, name in changed_documents(prior, {None}, directive):
        # A deleted line belongs to its original document, never to the next line.
        if name in functions:
            selected.add(name)
            continue
        # A shared delimiter alone can align a deleted document with a
        # different function. Require either a matching body or surviving
        # instruction lines in the same document at the same patch positions.
        new = current.get(start)
        if new and new not in previous and previous.get(name):
            renamed = [line.replace("name: " + name, "name: " + new) for line in previous[name]]
            old_doc = next(d for d in prior if d.name == name)
            new_doc = next(d for d in docs if d.name == new)
            anchors = {(pos, line) for pos, line in old_doc.rows if pos is not None
                       and re.match(r"\s*%[\w.-]+:.* = (?:COPY |G_)", line)}
            shared = anchors.intersection(new_doc.rows)
            if renamed == functions[new] or (start is not None and functions[new] and len(shared) >= 2
                                             and any(" = G_" in line for _, line in shared)):
                continue
        require(removed is not None, "deleted MachineFunction " + name)
        removed.add(name)
    # Check deletions even for a new RUN. They have no head body to verify.
    fresh = new_commands(text, before, mir=True)
    if fresh and (command is None or command in fresh):
        return functions
    embedded = modules(text, indicators=True)
    earlier = modules(before, indicators=True)
    if embedded != earlier:
        selected.update(embedded_changes(embedded, earlier, docs, prior))
        for name, lines in functions.items():
            if any("G_VSCALE" in line for line in lines or ()):
                try:
                    if vscale_bound(embedded, name) != vscale_bound(earlier, name):
                        selected.add(name)
                except ValueError:
                    # Extraction diagnoses ambiguous or missing owners per function.
                    selected.add(name)
    if fresh and not selected and not removed:
        # An unchanged sibling of a RUN-only edit has no work.
        return None
    return {name: body for name, body in functions.items() if name in selected}


# Only exact nonempty decimal virtual register patterns are interchangeable.
DECIMAL = ("[0-9]", "[[:digit:]]", "[0123456789]")
DIGITS = [atom + suffix for atom in DECIMAL for suffix in ("+", "{1,}")]
DIGITS += [a + b + suffix for a in DECIMAL for b in DECIMAL for suffix in ("*", "{0,}")]
CAPTURE = re.compile(r"\[\[(\$?[a-zA-Z_][a-zA-Z_0-9]*)(:%(?:" +
                     "|".join(map(re.escape, DIGITS)) + r"))?\]\]")


def horizontal_space(line):
    # Leave quoted syntax and memory annotations byte-for-byte intact.
    code, sep, metadata = line.partition(" :: ")
    if '"' in code or "'" in code:
        return line
    return re.sub(r"[ \t]+", " ", code) + sep + metadata


def mir_instruction(line):
    """Canonicalize only MIR input. Literal FileCheck punctuation stays exact."""
    instruction = line.partition(";")[0].rstrip()
    if '"' in instruction or "'" in instruction:
        return line
    code, sep, metadata = horizontal_space(instruction).partition(" :: ")
    if code.startswith("bb.") and code.endswith(":"):
        require(re.match(r"bb\.[0-9]+(?=[. (:])", code), "invalid MIR block number")
        for value in re.findall(r"\balign ([0-9]+)\b", code):
            n = int(value)
            require(n and not n & (n-1), "invalid MIR block alignment")
    code = re.sub(r" *= *", " = ", code, count=1)
    code = re.sub(r" *, *", ", ", code)
    code = re.sub(r"^liveins +:", "liveins:", code)
    reg = r"%(?:[A-Za-z_][\w$-]*|[0-9]+)"
    code = re.sub(rf"({reg}) *: *(_|gpr|sgpr|vgpr|fpr)\b", r"\1:\2", code)
    code = re.sub(rf"({reg}(?::(?:_|gpr|sgpr|vgpr|fpr))?) *\( *{TYPE} *\)", r"\1(\2)", code)
    return code + sep + metadata


def expected(lines, prefix, name, *, definitions=None):
    """Accept concrete CHECK/NEXT chains with only SSA-number captures."""
    from cfg import LABEL

    regs = dict(definitions or {})
    def capture(m):
        require(not re.match(r"[\w$-]", m.string[m.end():m.end()+1]), "ambiguous capture suffix")
        key = m[1]
        if m[2]:
            require(key not in regs, "redefined capture")
            value = "%check" + key.replace("$", "Global_")
            require(value not in regs.values(), "ambiguous capture name")
            regs[key] = value
        require(key in regs, "unknown capture")
        return regs[key]

    pattern = check_directive(prefix.split(","))
    checks = []
    for line in lines:
        if m := pattern(line):
            require(line[:m.start()].strip() in (";", "#"), "unsupported FileCheck directive position")
            require(not m["invalid"], "invalid FileCheck directive")
            kind, modifier, value = m["kind"], m["modifier"], m["value"]
            if kind and re.fullmatch(r"-COUNT-0*1", kind):
                kind = None
            if modifier:
                raise ValueError("unsupported FileCheck modifier " + modifier)
            checks.append((kind, value))
    require(len(checks) >= 2 and checks[0][0] == "-LABEL", "missing MIR CHECK label")
    label = re.fullmatch(r"name:[ \t]+(.+)", checks[0][1])
    require(label and "{{" not in label[1] and "[[" not in label[1], "invalid MIR CHECK label")
    literal = label[1]
    if literal.startswith(("'", '"')):
        quoted = r"'(?:[^']|'')*'" if literal[0] == "'" else r'"(?:[^"\\]|\\.)*"'
        require(re.fullmatch(quoted, literal), "invalid quoted MIR label")
        literal = gisel.yaml_scalar(literal)
    require(literal == name, "missing MIR CHECK label")
    result = []
    blank = False
    for i, (kind, value) in enumerate(checks[1:]):
        require(kind == ("-NEXT" if i else None), "non-contiguous FileCheck pattern")
        if value == "{{  $}}":
            # A generated spacer follows the block header or separates blocks.
            following = checks[i+2][1] if i+2 < len(checks) else ""
            require(not blank and result and following and
                    (result[-1].startswith(("liveins:", "successors:")) or LABEL.fullmatch(following)),
                    "unexpected blank-line check")
            blank = True
            continue
        blank = False
        require("%check" not in value, "ambiguous capture")
        value = CAPTURE.sub(capture, value)
        require("[[" not in value and "{{" not in value, "unsupported FileCheck pattern")
        result.append(horizontal_space(value))
    # Single-block checks often start at liveins. Multi-block checks
    # can already name the entry, including an entry other than bb.0.
    if not result or not LABEL.fullmatch(result[0]):
        result.insert(0, "bb.0:")
    return result


# Match whole virtual operands only. In particular, %ir.foo in memory
# metadata and %bb.1 in branches are not virtual register uses.
# On a use, the generic bank marker :_ and the type are independently optional.
# Definitions still go through bindings() and require a type.
OPERAND = re.compile(rf"(?<![^\s,])({REGISTER})(?![\w.])(?::_)?(?:\({TYPE}\))?")


def normalize(lines, *, global_payload=False, wide_sum=False):
    types = {}
    for line in lines:
        code = re.split(r"::|;|#", line, maxsplit=1)[0]
        lhs, sep, rhs = code.partition(" = ")
        defs = bindings(lhs) if sep and "%" in lhs else []
        operands = rhs if sep else code
        annotate = (bool(sep and lhs.startswith("$") and rhs.startswith("COPY "))
                    or operands.startswith("G_STORE ")
                    or bool(re.match(r"G_(?:[ZS]EXT)?LOAD ", operands)))

        def typed(m):
            reg, explicit = m.groups()
            require(m.end() == len(operands) or operands[m.end()] in ", \t",
                    "malformed virtual operand " + reg)
            ty = types.get(reg)
            # LLVM can print an integer definition as iN and its COPY use
            # as sN (or vice versa). Keep the definition's spelling. A
            # width comparison alone would also accept pointers and floats.
            if explicit and ty and re.fullmatch(r"[is][1-9][0-9]{0,2}", ty):
                require(explicit in ("i" + ty[1:], "s" + ty[1:]), "mistyped integer operand " + reg)
            else:
                require(ty and explicit in (None, ty), "unknown or mistyped operand " + reg)
            return f"{reg}({ty})" if annotate or explicit else reg

        # Resolve uses against earlier instructions, never a partial LHS.
        if defs or annotate or operands.startswith("G_"):
            operands = OPERAND.sub(typed, operands)
        for reg, ty in defs:
            require(reg not in types, "duplicate definition " + reg)
            if ty.startswith("<") and not (wide_sum and re.fullmatch(r"<[1-9]\d{1,2} x i(?:8|16|32)>", ty)):
                shape(ty.replace(' x p1>', ' x i64>').replace(' x p3>', ' x i32>') if global_payload else ty)
            types[reg] = ty
        yield (lhs + sep if sep else "") + operands + line[len(code):]


def canonical_registers(lines):
    """Rebind LLVM virtual identifiers outside the rewrite grammar to fresh names."""
    mapping = {}
    prefix = fresh_prefix(lines, "%mir")

    def replace(match):
        name = match[1]
        if name.isdecimal():
            return "%" + (name.lstrip("0") or "0")
        if "-" in name or "$" in name:
            return mapping.setdefault(name, prefix + str(len(mapping)))
        return match[0]

    result = []
    for line in lines:
        code, sep, metadata = line.partition(" :: ")
        if '"' not in code and "'" not in code:
            code = re.sub(r"(?<![\w.])%([a-zA-Z_][\w$-]*|[0-9]+)(?![\w.$-])", replace, code)
        result.append(code + sep + metadata)
    return result


def generic_defs(lines, bank, types):
    """Keep the original types and instructions. Only remove a definition constraint."""
    pattern = re.compile(rf"({REGISTER}):{bank}\(({types})\)")
    for line in lines:
        lhs, sep, rhs = line.partition(" = ")
        yield pattern.sub(r"\1:_(\2)", lhs) + sep + rhs if sep else line


def amd_bank(before, after):
    pair = before + after
    banks = set(re.findall(r":(sgpr|vgpr)\(", "\n".join(pair)))
    if not banks:
        return None
    require(len(banks) == 1, "cross-bank computation")
    bank, = banks
    # Restrict value projection to a single register file. Reject cross-lane
    # operations, memory, control flow and special physical registers.
    for body in (before, after):
        require(not any(s.startswith("bb.") for s in body[1:]), "expected one block")
        for line in body:
            require(not re.search(r"::|G_(?:INTRINSIC|AMDGPU|LOAD|STORE|BR)|\bp\d+\b", line),
                    "unsupported banked operation")
            for reg in re.findall(r"\$[\w.]+", line):
                require(re.fullmatch(rf"[$]{bank}\d+(?:_{bank}\d+)*", reg),
                        "inconsistent physical bank")
    return bank


def extract(name, lines, prefix, *, arch="", scope=None, definitions=None):
    require(lines, "missing SSA body")
    before = canonical_registers([mir_instruction(s) for s in lines if not s.startswith((";", "#"))])
    require(before and before[0].startswith("bb."), "missing input block")
    after = canonical_registers(expected(lines, prefix, name, definitions=definitions))
    if gisel.is_amdgpu(arch) and any(re.search(r"\$exec(?:_lo|_hi)?\b", line)
                                    for line in before + after):
        raise ValueError("explicit AMDGPU EXEC dependencies require wave control-flow semantics")
    if arch in ("aarch64", "arm64", "aarch64_be", "arm64eb"):
        before, after = (generic_defs(body, "gpr", "[is](?:1|8|16|32|64)") for body in (before, after))
    elif gisel.is_amdgpu(arch) and scope is not None and (bank := amd_bank(before, after)):
        scope.update(registerBank=bank, scope="typed SSA values within one register bank")
        ty = r"(?:f16|[is](?:1|8|16|32|64)|<[1-9][0-9]* x [is](?:8|16|32|64)>)"
        before, after = (generic_defs(body, bank, ty) for body in (before, after))
    before, after = list(before), list(after)
    if gisel.is_amdgpu(arch) and scope and scope.get("registerBank") and after and any(
            s.startswith("S_ENDPGM 0, implicit ") for s in (before[-1], after[-1])):
        before, after = (live_slices.endpgm_value(body) for body in (before, after))
        scope["scope"] = "single implicit S_ENDPGM value within one register bank"
    if gisel.is_amdgpu(arch) and scope is not None and before and before[-1].startswith("S_NOP 0, implicit "):
        before, after = (live_slices.virtual_observations(body, "S_NOP 0, ") for body in (before, after))
        scope["scope"] = "ordered S_NOP virtual operands"
    if (arch in ("aarch64", "arm64") and scope is not None and before and
            before[-1].startswith("RET_ReallyLR implicit %")):
        before, after = (live_slices.virtual_observations(body, "RET_ReallyLR ") for body in (before, after))
        scope["scope"] = "ordered virtual return operands"
    payload = gisel.is_amdgpu(arch) and any(" x p1>" in s or " x p3>" in s for s in before)
    wide = arch in ("aarch64", "arm64") and reduction_slice.wide_load(before)
    a, b = (list(normalize(lines, global_payload=payload, wide_sum=wide)) for lines in (before, after))
    if (arch in ("aarch64", "arm64") and scope is not None and
            sum(s.startswith("$w0 = COPY ") for s in a) == 2 and
            any(re.search(r" = G_[SU]MULO ", s) for s in a)):
        a, b = live_slices.overflow_return(a, b)
        scope["scope"] = "last w0 write, defined overflow bit only"
    return a, b


def msa_enabled(args):
    features = [x for opt in args if opt.startswith("-mattr=") for x in opt[7:].split(",")]
    return ([x for x in args if x.startswith("-mcpu=")] == ["-mcpu=mips32r5"] and
            {x.removeprefix("+") for x in features} == {"msa", "fp64", "nan2008"})


def pipeline(run, text="", *, definitions=None):
    # We only read the expectation here. Do not translate pipelines for llc.
    fields = gisel.target_fields(text, indicators=True)
    embedded = fields["triple"].partition("-")[0]
    args = gisel.options(run, mir=True, expectation=True, embedded_arch=embedded)
    prefix = filecheck_prefixes(run, text or None, definitions=definitions)
    command = next((x.split("=")[1] for x in args if x.startswith("-mtriple=")), "")
    arch = command.partition("-")[0]
    little_arm = {"arm64", "aarch64"}
    big_arm = {"arm64eb", "aarch64_be"}
    machine = arch or embedded
    if embedded and arch:
        require(embedded == arch or {arch, embedded} in (little_arm, big_arm) or
                (not fields["layout"] and embedded in little_arm and arch in big_arm),
                "conflicting target architectures")
        for index, (left, right) in enumerate(zip(command.split("-"), fields["triple"].split("-"))):
            if index == 0 or left in ("", "unknown") or right in ("", "unknown") or left == right:
                continue
            apple = index == 2 and all(re.fullmatch(r"(?:darwin|macosx)[0-9.]*", t) for t in (left, right))
            require(apple and (left.isalpha() or right.isalpha()), "conflicting target triples")
    abis = [arg.partition("=")[2].lower() for arg in args if arg.startswith("-target-abi=")]
    require(len(abis) <= 1, "multiple target ABIs")
    abi = abis[0] if abis else ""
    if machine in little_arm | big_arm:
        require(not any("ilp32" in t.lower() for t in (command, fields["triple"], abi)),
                "unsupported AArch64 ABI")
    if machine in ("riscv32", "riscv64") and abi:
        require(abi.startswith("ilp32" if machine == "riscv32" else "lp64"), "conflicting RISC-V ABI")
    if machine in ("mips", "mipsel"):
        require(abi in ("", "o32"), "unsupported MIPS ABI")
    layout = {"arm64eb": "E", "aarch64_be": "E", "aarch64": "e", "arm64": "e",
              "riscv64": "e", "riscv32": "e-p:32:32"}.get(machine, "")
    if fields["layout"]:
        # An endianness check alone never supplies an absent pointer layout.
        layout = fields["layout"]
        order = gisel.byte_order(layout)
        backend = gisel.check_backend(machine)
        if machine in little_arm | big_arm or machine == "riscv64":
            gisel.check_p0_layout(layout)
        if machine == "x86_64" and any("gnux32" in t for t in (command, fields["triple"])):
            specs = [s for s in layout.split("-") if re.match(r"p[euzo]*0*[:(]", s)]
            require(specs and re.fullmatch(r"p0*:32:[0-9]+(?::[0-9]+(?::32)?)?", specs[-1]),
                    "expected x32 pointer layout")
        if backend in ("x86", "amd", "arm", "arm32") or machine in big_arm or machine in (
                "riscv32", "riscv64", "mips", "mips64", "mipsel", "mips64el"):
            big = machine in big_arm or machine in ("mips", "mips64") or machine.startswith(("armeb", "thumbeb"))
            require(order == (not big), "conflicting target byte order")
    stages = next(a.partition("=")[2].split(",") for a in args if a.startswith(("-run-pass=", "-passes=")))
    banked = "instruction-select" in stages
    # A leading RegBankSelect is admissible only on the banked path.
    # machine_functions still requires legalized, regBankSelected SSA.
    require(not banked or stages in (["instruction-select"], ["instruction-select", "machineverifier"],
                                     ["reg-bank-select", "instruction-select"], ["regbankselect", "instruction-select"]),
            "unsupported instruction selection sequence")
    if banked:
        require(command, "expected one target triple")
        if arch in ("mips", "mipsel"):
            cpu = [x for x in args if x.startswith(("-mcpu=", "-mattr="))]
            require(cpu in (["-mcpu=mips32r2"], ["-mattr=+mips32r2"]) or msa_enabled(args),
                    "expected MIPS32r2 or MIPS32r5 with MSA")
        elif not gisel.is_amdgpu(arch):
            require(arch in ("aarch64", "arm64"), "unsupported instruction selection target")
            require(not any("-neon" in x[7:].split(",") for x in args if x.startswith("-mattr=")), "NEON disabled")
    return prefix, command or fields["triple"], layout, banked


def fpr_slice(name, lines, prefix, *, definitions=None):
    """Stop before the lane consumers, including any FP operations."""
    from models import neon_operands
    from selection import definitions as output_registers, fpr_unmerge

    require(lines, "expected legalized, banked SSA input")
    before = [s for s in lines if not s.startswith((";", "#"))]
    require(before and re.fullmatch(r"bb\.\d+:", before[0]) and
            not any(s.startswith("bb.") for s in before[1:]), "expected one basic block")
    src = neon_operands(before[1:])
    dst = expected(lines, prefix, name, definitions=definitions)[1:]
    require(len(src) >= 3 and " = G_UNMERGE_VALUES " in src[2], "expected FPR unmerge")
    names = [r.partition(":")[0] for r in src[2].partition(" = ")[0].split(", ")]
    first = next((i for i, s in enumerate(dst) if re.search(r":fpr(?:8|16) = COPY ", s)), None)
    require(first is not None, "missing low lane copy")
    end = first + len(names)
    require(fpr_unmerge(src[:3], dst[:end]), "unmatched FPR lane extraction")
    outputs = output_registers(dst[:end])[-len(names):]

    # Bind output order to uses even when FileCheck renames every virtual register.
    def uses(tail, regs):
        return [r for line in tail for r in re.findall(REGISTER, line) if r in regs]

    require(uses(src[3:], names) == names and uses(dst[end:], outputs) == outputs,
            "ambiguous or reordered lane uses")
    if src[3].startswith("$"):
        # The return may name a wider register, so stop at the scalar copies.
        low = "b" if ":fpr8 " in dst[first] else "h"
        for tail, regs in ((src[3:], names), (dst[end:], outputs)):
            copies = [f"${low}{i} = COPY {r}" for i, r in enumerate(regs)]
            require(tail[:-1] == copies and tail[-1] == src[-1] and
                    tail[-1].startswith("RET_ReallyLR "), "mismatched lane copies")
    rewrite = "\n".join(["banks aarch64", "bb.0:", *src[:3], "=>", "bb.0:", *dst[:end], ""])
    return rewrite, dict(scope="FPR lane extraction only", source=names, target=outputs)


def only_check_edits(item, text, commands):
    """Every changed line must belong to an active prefix inside a named MIR body."""
    if item["status"] == "added":
        return False
    prefixes = set()
    for command in commands:
        try:
            prefixes.update(pipeline(command, text)[0].split(","))
        except ValueError:
            continue  # This RUN keeps its own diagnostic.
    if not prefixes:
        return False
    directive = check_directive(prefixes)
    added, lines, old = file_changes(item, text)
    total = len(added) + sum(pos is None for pos, _ in old)
    matched = 0
    for source, changed in ((enumerate(lines, 1), added), (old, {None})):
        for doc in gisel.mir_documents(source):
            matched += sum(1 for pos, line in doc.body or [] if pos in changed and directive(line))
    return total > 0 and matched == total


def unsupported_checks(source, docs, prefix):
    """Never compare a shortened pattern when an active directive lies outside a body."""
    find = check_directive(prefix.split(","))
    checks = {i: m for i, line in enumerate(source, 1) if (m := find(line))}
    unsupported = {}
    for doc in docs:
        body = {pos for pos, _ in doc.body or []}
        for pos, line in doc.rows:
            match = checks.pop(pos, None)
            if not match:
                continue
            if match["invalid"]:
                unsupported[doc.name] = "invalid FileCheck directive " + match["invalid"]
            elif match["modifier"]:
                unsupported[doc.name] = "unsupported FileCheck modifier " + match["modifier"]
            elif pos not in body or line[:match.start()].strip() not in (";", "#"):
                unsupported[doc.name] = f"unsupported FileCheck directive position at line {pos}"
    if checks:
        raise ValueError(f"FileCheck directive outside a MachineFunction at line {min(checks)}")
    return unsupported


def load_spelling(body):
    """Ignore virtual names, redundant operand types and default load alignment."""
    names, types = {}, {}

    def rename(match):
        return "%" + str(names.setdefault(match[0], len(names)))

    def line_key(line):
        code, sep, memory = line.partition(" :: ")
        if m := re.fullmatch(rf"({REGISTER}):_\(([si]\d+)\) = .+", code):
            types[m[1]] = m[2]
        if m := re.fullmatch(rf"(.+ = G_ANYEXT )({REGISTER})\(([si]\d+)\)", code):
            if types.get(m[2]) == m[3]:
                code = m[1] + m[2]
        if m := re.fullmatch(r"\(load \(([si])(\d{1,2})\), align (\d+)\)", memory):
            size = (int(m[2]) + 7) // 8
            if size and int(m[3]) == 1 << (size - 1).bit_length():
                memory = f"(load ({m[1]}{m[2]}))"
        return re.sub(rf"{REGISTER}(?![\w.])", rename, code) + sep + memory

    return [line_key(s) for s in body]


def local_comparison(left, right, directory, cache, layout, triple, *, expectation=False):
    if layout and left != right:
        order = gisel.byte_order(layout)
        arch = triple.partition("-")[0]
        if order is None:
            return dict(status="UNSUPPORTED", reason="ambiguous or missing byte order")
        if arch in ("aarch64", "arm64", "aarch64_be", "arm64eb") and order != (arch in ("aarch64", "arm64")):
            return dict(status="UNSUPPORTED", reason="conflicting AArch64 byte order")
    if left and right and triple.partition("-")[0] in ("aarch64", "arm64") and reduction_slice.wide_load(left):
        try:
            return reduction_slice.compare(left, right)
        except ValueError as exc:
            return dict(status="UNSUPPORTED", reason=str(exc))
    if left and left == right:
        return dict(status="NO_GMIR_CHANGE")
    if left and right and gisel.is_amdgpu(triple.partition("-")[0]):
        if branch := target_slices.inverted_branch(left, right):
            return branch
    if (left and right and triple.partition("-")[0] in ("arm64", "aarch64")
            and any(" = G_UNMERGE_VALUES " in s for s in left + right)
            and all(any(" = G_FADD " in s for s in body) for body in (left, right))):
        try:
            rewrite, boundary = live_slices.add_lanes(left, right)
            return dict(status="SLICE_PENDING", obligation=rewrite, boundary=boundary)
        except ValueError as exc:
            return dict(status="UNSUPPORTED", reason=str(exc))

    if (left and right and triple.partition("-")[0] in ("aarch64", "arm64")
            and any(" x p0>" in line for line in left)):
        if view := target_slices.pointer_projection(left, right):
            a, b, scope = view
            row = gisel.compare(a, b, directory, cache, False, layout,
                                fixture=True, triple=triple, forward=True)
            if row["status"] == "PENDING":
                row["status"] = "SLICE_PENDING"
                row["boundary"]["scope"] = scope
                return row

    if (left and right and triple.partition("-")[0] in ("aarch64", "arm64", "aarch64_be", "arm64eb")
            and any("LOAD " in line for line in left) and layout[:1] in ("e", "E")):
        if load_spelling(left) == load_spelling(right):
            return dict(status="NO_GMIR_CHANGE")
        try:
            gisel.check_p0_layout(layout)
            return target_slices.comparison("narrow " + ("LE" if layout[0] == "e" else "BE"), left, right,
                "loaded low bits, byte interval and optional truncating store",
                "defined source access, same memory, integral pointers, unspecified extension bits excluded")
        except ValueError:
            pass

    def compare():
        return gisel.compare(left, right, directory, cache, False, layout,
                             fixture=True, triple=triple, forward=True)

    if (triple.partition("-")[0] in ("arm64", "aarch64") and
            any(" = G_FMAXIMUM " in s or " = G_FMINIMUM " in s for s in left + right)):
        # Prefer all binary32 inputs when the expectation has a complete FP model.
        if expectation and any(" = G_FMAXIMUM " in s for s in left + right):
            import float_select
            row = compare()
            if "obligation" in row:
                try:
                    float_select.decode(row["obligation"])
                except ValueError:
                    pass
                else:
                    return row
        try:
            rewrite, boundary = live_slices.signed_zero(left, right)
            return dict(status="SLICE_PENDING", obligation=rewrite, boundary=boundary)
        except ValueError as exc:
            return dict(status="UNSUPPORTED", reason=str(exc))
    result = compare()
    if (result["status"] == "UNSUPPORTED" and left and right and
            triple.partition("-")[0] in ("arm64", "aarch64") and
            left == [re.sub(rf"^({REGISTER}):gpr(?=\(i(?:1|32)\) = (?:COPY|G_TRUNC) )", r"\1:_", s)
                     for s in right]):
        return dict(status="NO_GMIR_CHANGE", reason="only GPR annotations changed")
    if result["status"] == "PENDING" and gisel.is_amdgpu(triple.partition("-")[0]) and "G_INTTOPTR" in result["obligation"]:
        live_slices.integral_round_trip(result, layout)
    if result["status"] == "PENDING" and triple.partition("-")[0] in ("aarch64", "arm64"):
        live_slices.select_masks(result)
    if result["status"] == "PENDING" and "nofpexcept G_IS_FPCLASS" in result["obligation"]:
        live_slices.class_predicate(result)
    if result["status"] == "PENDING" and "G_IMPLICIT_DEF" in result["obligation"]:
        live_slices.widened_extract(result)
        if result["status"] == "PENDING":
            live_slices.defined_shuffle_lanes(result)
        if result["status"] == "PENDING" and "G_ANYEXT" in result["obligation"]:
            live_slices.packed_extension(result)
    return result


def check_fixture_environment(text, name, arch, lines):
    """Do not issue a default-mode value claim for an explicit FP environment."""
    if not lines or not re.search(r"denormal[_-]|strictfp|fp(?:32|64-fp16)-(?:input|output)-denormals", text):
        return
    if not any(re.search(r"\bG_(?:F[A-Z0-9_]+|[SU]ITOFP)\b", s) for s in lines):
        return
    try:
        modes = float_env.read(text, name, check_machine=gisel.is_amdgpu(arch))
    except (float_env.Gap, KeyError) as exc:
        raise ValueError(f"unsupported FP environment for {name}: {exc}") from exc
    if gap := float_env.other_mode(modes):
        raise ValueError(f"{gap} ({name}, {modes})")


def selection_reason(arch, lines, reason):
    """Identify the actual input to a failed target-specific matcher."""
    ops = dict.fromkeys(op for line in lines or [] if not line.startswith((";", "#"))
                        for op in re.findall(r"\bG_[A-Z0-9_]+\b", re.split(r"[;#]", line)[0]))
    if not ops:
        return reason
    return f"{arch} instruction selection ({', '.join(list(ops)[:6])}): {reason}"


def scalar_input(lines):
    """Recover a complete single-block integer input without parsing expectations."""
    if not lines:
        return None
    try:
        before = canonical_registers([mir_instruction(s) for s in lines if not s.startswith((";", "#"))])
        body = list(normalize(before))
        if not body or not body[-1].startswith("RET_ReallyLR "):
            return None
        for line in body:
            if " = " in line:
                lhs, rhs = line.split(" = ", 1)
                if not lhs.startswith("$") and not re.fullmatch(rf"{REGISTER}:_\([is](?:1|8|16|32|64)\)", lhs):
                    return None
                if not re.match(r"(?:COPY|G_(?:ADD|SUB|MUL|AND|OR|XOR|CONSTANT|SHL|LSHR|ASHR|TRUNC|ZEXT|SEXT)) ", rhs):
                    return None
        gisel.computation(body)
        return body
    except ValueError:
        return None


def analyze(item, text, directory, cache, *, report=None, path=None):
    commands = list(gisel.runs(text, mir=True, filecheck=True))
    require(commands, "no MIR pass RUN")
    checks_only = docs = None
    diagnostic = live_checks.non_value(item, text)
    source = gisel.yaml_breaks(text).split("\n")
    for command in commands:
        result = dict(file=item["filename"], command=command, functions={})
        bodies = {}
        try:
            if gisel.expected_failure(command):
                live_checks.negative_test(report, result, path)
                yield result
                continue
            reason = diagnostic
            if "-passes=print<gisel-value-tracking>" in gisel.llc_tokens(command):
                live_checks.snapshot_flags(gisel.llc_tokens(command), mir=True)
                filecheck_prefixes(command)
                result.update(status="SKIPPED", reason="GlobalISel value tracking diagnostics")
                live_checks.snapshot_test(report, result, path)
                yield result
                continue
            if reason:
                result.update(status="SKIPPED", reason=reason)
                if report is not None and path is not None:
                    live_checks.diagnostic_test(report, result, path)
                yield result
                continue
            definitions = {}
            prefix, triple, layout, banked = pipeline(command, text, definitions=definitions)
            if docs is None:
                docs = list(gisel.mir_documents(enumerate(source, 1)))
            unsupported = unsupported_checks(source, docs, prefix)
            removed = set()
            functions = changed_functions(item, text, banked=banked, removed=removed,
                                          prefix=prefix, command=command, docs=docs)
            if functions is None:
                continue
            if not functions and not removed:
                if checks_only is None:
                    checks_only = only_check_edits(item, text, commands)
                require(checks_only, "no changed MIR functions")
                # Keep the RUN for audit without adding a verdict unit in collect.
                yield dict(result, unaffected="only other FileCheck prefixes changed")
                continue
            for name in sorted(removed):
                result["functions"][name] = dict(status="UNSUPPORTED",
                                                 reason="deleted MachineFunction " + name)
        except ValueError as e:
            result.update(status="UNSUPPORTED", reason=str(e))
            live_checks.snapshot_test(report, result, path)
            yield result
            continue
        for name, lines in functions.items():
            try:
                if name in unsupported:
                    raise ValueError(unsupported[name])
                arch = triple.partition("-")[0]
                check_fixture_environment(text, name, arch, lines)
                sliced = banked
                scope = {}
                if banked and arch in ("aarch64", "arm64") and any(":fpr(" in s for s in lines or []):
                    rewrite, boundary = fpr_slice(name, lines, prefix, definitions=definitions)
                else:
                    if banked:
                        require(lines, "expected banked SSA input")
                        left = [s for s in lines if not s.startswith((";", "#"))]
                        right = expected(lines, prefix, name, definitions=definitions)
                    else:
                        left, right = extract(name, lines, prefix, arch=arch, scope=scope, definitions=definitions)
                    if not banked:
                        bodies[name] = left
                    if not banked and gisel.is_amdgpu(arch) and any(" x p1>" in s for s in left):
                        rewrite, boundary = live_slices.pointer_payload(left, right, layout)
                        sliced = True
                    elif banked and arch in ("mips", "mipsel"):
                        order = "LE" if arch == "mipsel" else "BE"
                        msa = msa_enabled(gisel.llc_tokens(command))
                        header = "mips msa " if msa else "mips "
                        rewrite = "\n".join([header + order, *left, "=>", *right, ""])
                        if msa:
                            boundary = dict(scope="MSA volatile load/store addresses and scaled encoding", endian=order)
                        else:
                            boundary = dict(scope="MIPS32r2 word byte merge and immediate encoding",
                                            endian=order, assumptions="ordinary non-wrapping memory")
                    elif banked and gisel.is_amdgpu(arch):
                        rewrite, boundary = amdgpu_sext_inreg(left, right)
                    elif banked:
                        rewrite, boundary = aarch64_gpr(left, right)
                    elif arch in ("aarch64", "arm64") and any("G_VSCALE" in s for s in left + right):
                        rewrite, boundary = vscale_values(left, right, name, text)
                        sliced = True
                    elif arch in ("riscv32", "riscv64") and any(
                            " = G_INSERT_VECTOR_ELT " in s and "vscale" in s for s in left):
                        rewrite, boundary = riscv_insert(left, right, arch)
                        sliced = True
            except ValueError as e:
                reason = str(e)
                if banked:
                    reason = selection_reason(triple.partition("-")[0], lines, reason)
                row = dict(status="UNSUPPORTED", reason=reason)
            else:
                if sliced:
                    row = gisel.refinement(directory, cache, rewrite)
                    row.update(status="SLICE_" + row["status"], boundary=boundary)
                else:
                    row = local_comparison(left, right, directory, cache, layout, triple, expectation=True)
                    if scope and row["status"] in ("PENDING", "NO_GMIR_CHANGE"):
                        row.setdefault("boundary", {}).update(scope)
                        if row["status"] == "PENDING":
                            row["status"] = "SLICE_PENDING"
                    if "G_FMAXIMUM" in row.get("obligation", ""):
                        reason = float_env.expectation_gap(text, name, arch)
                        if reason:
                            row = dict(status="UNSUPPORTED", reason=reason)
                        else:
                            row["boundary"]["fp"] = "binary32 IEEE, independent lanes"
                            row["obligation"] = "fp32 ieee\n" + row["obligation"]
            result["functions"][name] = row
        library = report is not None and any(
            p.startswith(("llvm/lib/", "llvm/include/llvm/")) for p in report.get("files", ()))
        unchanged = any(row["status"] == "NO_GMIR_CHANGE" for row in result["functions"].values())
        # An incomplete expectation alone must not initiate any build.
        # With both trusted compilers, reuse compare_outputs' pass and
        # target checks on a complete, independently extracted input.
        if not unchanged:
            bodies = {}
        if library and not banked and triple.partition("-")[0] in ("aarch64", "arm64"):
            tools = report.get("_tools")
            key = "AArch64-assert" if live_checks.requires_assertions(text) else "AArch64"
            if isinstance(tools, dict) and all(side in report and isinstance(tools.get(report[side]), dict)
                                               and key in tools[report[side]] for side in ("main", "patchedTree")):
                for name, lines in functions.items():
                    if name not in bodies and result["functions"][name]["status"] == "UNSUPPORTED":
                        if body := scalar_input(lines):
                            bodies[name] = body
        if library and bodies:
            result["triple"] = triple
            try:
                live_checks.compare_outputs(report, result, path, text, bodies,
                    lambda a, b: local_comparison(a, b, directory, cache, layout, triple))
            except (ValueError, OSError, subprocess.SubprocessError) as exc:
                result.update(status="TOOL_ERROR", stage="MIR comparison", reason=str(exc),
                              failureKind="TOOLCHAIN")
        # FileCheck can still check sparse patterns and target register
        # classes that cannot be turned into a complete SSA expectation.
        # Replay once for the file. Keep every function's original verdict.
        if "status" not in result and any(result["functions"][name]["status"] == "UNSUPPORTED"
                                          for name in functions):
            live_checks.snapshot_test(report, result, path)
        yield result


@contextmanager
def fetch_lock():
    # Shallow fetches share the shallow file, FETCH_HEAD and remote refs.
    REPO.parent.mkdir(parents=True, exist_ok=True)
    with (REPO.parent/"fetch.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def object_id(*command, **kwargs):
    value = git(*command, **kwargs).decode().strip()
    require(re.fullmatch("[a-f0-9]{40}", value), "invalid Git object ID from " + command[0])
    return value


def git_records(raw):
    require(not raw or raw.endswith(b"\0"), "unterminated Git record")
    return raw.split(b"\0")[:-1]


def diff_paths(diff, base, head, paths, error):
    names = git_records(git(*diff, "--name-only", "-z", base, head))
    actual = [name.decode() for name in names]
    require(len(actual) == len(paths) and set(actual) == paths, error)
    return actual


def current_main():
    if not REPO.exists() or not any(REPO.iterdir()):
        subprocess.run(["git", "init", "--quiet", "--bare", REPO], check=True)
    if b"origin" not in git("remote").splitlines():
        git("remote", "add", "origin", "https://github.com/llvm/llvm-project.git")
    git("fetch", "--quiet", "--no-tags", "--depth=1", "origin",
        "+refs/heads/main:refs/remotes/origin/main")
    return object_id("rev-parse", "refs/remotes/origin/main")


def apply_patch(report, files, directory):
    main, head = report["main"], report["head"]
    comparison = gisel.github(f'compare/{report["base"]}...{head}?per_page=1')
    ancestor = gisel.revision(comparison, "merge_base_commit")
    report["mergeBase"] = ancestor
    with fetch_lock():
        git("fetch", "--quiet", "--no-tags", "--depth=1", "origin", ancestor, head)
    diff = ["-c", "diff.suppressBlankEmpty=false", "diff", "--no-color", "-U3", "--no-ext-diff", "--no-textconv", "--no-renames", "--binary",
            "--src-prefix=a/", "--dst-prefix=b/"]
    paths = {item["filename"] for item in files}
    paths.update(item["previous_filename"] for item in files if item["status"] == "renamed")
    actual = diff_paths(diff, ancestor, head, paths, "incomplete PR diff or mismatched file list")
    patch = git(*diff, ancestor, head)
    require(bool(patch) == bool(actual), "empty PR patch or inconsistent changed paths")
    report["patch"] = f'{report["pr"]}.diff'
    (directory/report["patch"]).write_bytes(patch)
    if not actual:
        report.update(patchedTree=object_id("rev-parse", main + "^{tree}"), patchStatus="EMPTY_DIFF")
        return []
    # A test-only PR may already be on main. Require exact identity of every
    # changed entry (mode and blob), including files outside CodeGen. Recover
    # selection from the original diff, never from reverse-applying a patch.
    if not report.get("mergeCommit") and all(
            p.startswith("llvm/test/") and p.endswith((".ll", ".mir")) for p in actual):
        specs = [":(literal)" + p for p in actual]
        entries = git("ls-tree", "-z", head, "--", *specs)
        remaining = {item["filename"] for item in files if item["status"] != "removed"}
        present = set()
        for record in git_records(entries):
            mode, sep, name = record.partition(b"\t")
            require(sep and re.fullmatch(rb"[0-7]{6} blob [a-f0-9]{40}", mode), "invalid test tree entry")
            present.add(name.decode())
        if (present == remaining and
                entries == git("ls-tree", "-z", main, "--", *specs)):
            report.update(patchedTree=object_id("rev-parse", main + "^{tree}"),
                          patchStatus="TESTS_ALREADY_PRESENT")
            return patch_changes(diff, ancestor, head, actual)
    if merge := report.get("mergeCommit"):
        # Inspect the landed diff, including conflict resolutions. Reject a
        # rebase tip containing just the last commit or unrelated changes.
        with fetch_lock():
            git("fetch", "--quiet", "--no-tags", "--depth=2", "origin", merge)
        parent = object_id("rev-parse", merge + "^1")
        landed = diff_paths(diff, parent, merge, paths, "landed change set differs from PR")
        report.update(currentMain=main, main=parent, patchedTree=merge, patchStatus="MERGED_HISTORY",
                      landedPatch=f'{report["pr"]}.landed.diff')
        (directory/report["landedPatch"]).write_bytes(git(*diff, parent, merge))
        return patch_changes(diff, parent, merge, landed)
    if report.get("baseRef") not in (None, "main"):
        # The GitHub common ancestor already contains the prerequisite
        # changes. Never construct a stack from arbitrary PR body text.
        report.update(currentMain=main, main=ancestor, patchedTree=head, patchStatus="BRANCH_BASE")
        return patch_changes(diff, ancestor, head, actual)
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp)/"index"))
        git("read-tree", main, env=env)
        try:
            git("-c", "apply.ignoreWhitespace=no", "apply", "--cached", "--whitespace=nowarn", "--check", env=env, input=patch, stderr=subprocess.PIPE)
            git("-c", "apply.ignoreWhitespace=no", "apply", "--cached", "--whitespace=nowarn", env=env, input=patch, stderr=subprocess.PIPE)
        except subprocess.CalledProcessError as exc:
            if exc.returncode != 1:
                raise
            sources = ("llvm/lib/", "llvm/include/llvm/", "llvm/utils/TableGen/",
                       "llvm/cmake/", "llvm/unittests/CodeGen/GlobalISel/")
            if report.get("baseRef") == "main" and any(
                    p.startswith(sources) or p == "llvm/CMakeLists.txt" for p in paths):
                report.update(currentMain=main, main=ancestor, patchedTree=head, patchStatus="PR_SNAPSHOT",
                              mainConflict=exc.stderr.decode(errors="replace"))
                return patch_changes(diff, ancestor, head, actual)
            report.update(status="PATCH_CONFLICT", reason=exc.stderr.decode(errors="replace"))
            return []
        tree = object_id("write-tree", env=env)
    report["patchedTree"] = tree
    return patch_changes(diff, main, tree, actual)


def patch_changes(diff, main, tree, actual):
    changes = []
    for path in actual:
        data = git(*diff, main, tree, "--", ":(literal)" + path)
        source = path.startswith(("llvm/test/CodeGen/", "llvm/unittests/CodeGen/GlobalISel/"))
        raw = data.decode(errors="strict" if source and path.endswith((".ll", ".mir", ".cpp", ".cc", ".cxx", ".inc")) else "replace")
        require(raw, "missing change after application")
        # Git emits a deletion followed by an addition on a file type change.
        if "\ndiff --git " in raw:
            old, _, new = raw.partition("\ndiff --git ")
            require("\ndeleted file mode " in old and "\nnew file mode " in new
                    and "\ndiff --git " not in new, "unexpected multiple file patches")
            raw = "diff --git " + new
        lines = raw.split("\n", 2)
        require(len(lines) >= 2 and lines[0].startswith("diff --git ") and lines[1], "missing patch header")
        status = "added" if lines[1].startswith("new file mode") else (
            "removed" if lines[1].startswith("deleted file mode") else "modified")
        hunk = raw[raw.index("\n@@ ")+1:] if "\n@@ " in raw else ""
        changes.append(dict(filename=path, status=status, patch=hunk,
                            additions=sum(s.startswith("+") for s in hunk.split("\n")),
                            deletions=sum(s.startswith("-") for s in hunk.split("\n"))))
    return changes


def inspect(number, directory, batch, main, *, tools=None):
    report = dict(main=main, source="live LLVM PR", forwardOnly=False, runs=[])
    # Contain retrieval and snapshot errors before any obligations are queued.
    # Extraction, proof and replay failures must not be caught here.
    stage = "metadata"
    try:
        files = gisel.pr_files(number, report)
        paths = [item["filename"] for item in files]
        paths.extend(item["previous_filename"] for item in files if item["status"] == "renamed")
        report["files"] = list(dict.fromkeys(paths))
        stage = "patch"
        files = apply_patch(report, files, directory)
    except (OSError, subprocess.SubprocessError, ValueError) as exc:
        report.update(pr=int(number), status="TOOL_ERROR", stage=stage, reason=str(exc),
                      counts={"TOOL_ERROR": 1})
        return report
    if "patchedTree" not in report:
        report["counts"] = {"PATCH_CONFLICT": 1}
        return report
    if tools is not None:
        report["_tools"] = tools
    else:
        report["_sandboxChecks"] = True
    report["skipped"] = []
    for item in files:
        path = item["filename"]
        unit = (path.startswith("llvm/unittests/CodeGen/GlobalISel/") and path.endswith((".cpp", ".cc", ".cxx", ".inc"))
                and item["status"] != "removed" and item.get("patch"))
        if not unit and not (path.startswith("llvm/test/CodeGen/") and path.endswith((".mir", ".ll"))):
            report["skipped"].append(path)
            continue
        try:
            require(item["status"] != "removed", "file removed")
            try:
                raw = git("cat-file", "blob", report["patchedTree"] + ":" + path)
            except (OSError, subprocess.SubprocessError) as exc:
                report["runs"].append(dict(pr=int(number), file=path, status="TOOL_ERROR",
                                           stage="cat-file", reason=str(exc)))
                continue
            saved = hashlib.sha256(raw).hexdigest() + ".input." + path.rsplit(".", 1)[1]
            (directory/saved).write_bytes(raw)
            text = raw.decode()
            if unit:
                if not live_checks.unit_tests(item, report, directory, selection=file_changes(item, text)):
                    report["skipped"].append(path)
            elif path.endswith(".ll"):
                removed = set()
                per_run = {}
                changed, fresh = ir_selection(item, text, removed=removed, per_run=per_run)
                for name in sorted(removed):
                    report["runs"].append(dict(file=path, status="UNSUPPORTED",
                                               reason="deleted IR function " + name))
                if not removed or changed or fresh:
                    live_ir.analyze(report, path, directory/saved, text, changed, fresh=fresh, per_run=per_run)
            else:
                rows = analyze(item, text, directory, None, report=report, path=directory/saved)
                report["runs"].extend(dict(row, input=saved, source="MIR input vs patched FileCheck expectation")
                                      for row in rows)
        except ValueError as e:
            report["runs"].append(dict(file=path, status="UNSUPPORTED", reason=str(e)))
    report.pop("_tools", None)
    report.pop("_sandboxChecks", None)
    for run in report["runs"]:
        for name, fn in run.get("functions", {}).items():
            extra = fn.get("compilerComparison", {})
            for row in [fn, *(fn[k] for k in ("reference", "selection", "mainStore", "patchedTreeStore", "isolatedLegalizer") if k in fn),
                        *(extra[k] for k in ("inputToOld", "inputToNew", "oldToNew") if k in extra)]:
                if "obligation" not in row:
                    continue

                def put(answer, row=row):
                    forward = answer.get("forward", answer)
                    row.update(forward=forward, scope=answer["scope"], basis=answer["basis"],
                               conclusion=answer["conclusion"], semanticKey=answer.get("semanticKey"),
                               status=row["status"].removesuffix("PENDING") + forward["status"])
                    if "reverse" in answer:
                        row.update(reverse=answer["reverse"], equivalence=answer["status"])
                        for side in ("forward", "reverse"):
                            forward_result = row[side]
                            forward_result["rewrite"] = answer["rewrite"]
                            if "proof" in forward_result:
                                forward_result["certificate"] = answer["certificate"]
                        if forward["status"] == "PROVED":
                            row["classification"] = {
                                "PROVED": "EQUIVALENCE", "REFUTED": "FORWARD_REFINEMENT",
                                "UNKNOWN": "FORWARD_PROVED_REVERSE_UNKNOWN",
                                "UNSUPPORTED": "FORWARD_PROVED_REVERSE_UNSUPPORTED",
                            }[row["reverse"]["status"]]

                batch.local(row.pop("obligation"), name, run["file"], put)
    return report


def collect(report):
    if report.get("status") in ("PATCH_CONFLICT", "TOOL_ERROR"):
        return [report]
    cases = []
    for run in report["runs"]:
        source = run.get("source", "extraction")
        if "status" in run:
            cases.append((source, run))
        for fn in run.get("functions", {}).values():
            cases.append((fn.get("source", source), fn))
            if "inputToNew" in fn.get("compilerComparison", {}):
                cases.append(("MIR input vs patched llc", fn["compilerComparison"]["inputToNew"]))
            elif "status" in fn.get("compilerComparison", {}):
                cases.append(("MIR input vs patched llc", fn["compilerComparison"]))
            cases.extend((fn[key]["source"], fn[key])
                         for key in ("reference", "selection", "mainStore", "patchedTreeStore", "isolatedLegalizer") if key in fn)
    by_source = {}
    for source, row in cases:
        by_source.setdefault(source, Counter())[row["status"]] += 1
    if not cases:
        by_source["extraction"] = Counter(UNSUPPORTED=1)
        report["reason"] = "no changed .mir or .ll tests under llvm/test/CodeGen/"
    report["counts"] = sum(by_source.values(), Counter())
    report["countsBySource"] = by_source
    return [row for _, row in cases]


def run(args):
    directory = gisel.output_dir(args)
    from regions import Batch
    batch = Batch(directory, args.command, equiv=args.equiv, explain=args.explain,
                  reverse_diagnostics=not args.equiv)
    from dependencies import SEARCH, digests
    from proof import dependencies

    def sources():
        return digest(dict(checker=dependencies(), search=digests(SEARCH)))
    verifier = sources()
    with fetch_lock():
        main = current_main()
    tools = json.loads(args.pr_tools.read_text()) if getattr(args, "pr_tools", None) else None
    reports = [inspect(n, directory, batch, main, tools=tools) for n in dict.fromkeys(args.pr)]
    batch.finish()
    inventory = live_checks.link_reports(reports)
    rows = [row for r in reports for row in collect(r)]
    counts = sum((Counter(r["counts"]) for r in reports), Counter())
    report = reports[0] if len(reports) == 1 else dict(prs=reports, counts=counts)
    require(verifier == sources(), "verifier sources changed during verification")
    from verdict import summary
    rows.extend(dict(status="SKIPPED") for r in reports for _ in r.get("skipped", []))
    if args.equiv:
        rows = [dict(r, status=r["equivalence"], conclusion="equivalence") if "equivalence" in r else r
                for r in rows]
    goal = "equivalence" if args.equiv else "forward refinement"
    report["summary"] = summary(rows, f"changed test {goal} and skipped files, not PR correctness")
    report["inventory"] = inventory
    report["verifierSHA256"] = verifier
    (directory/"report.json").write_text(json.dumps(report, indent=2) + "\n")
    result = dict(output=str(directory), counts=counts, uniqueDirections=len(gisel.directions(batch)), main=main, summary=report["summary"])
    result["inventory"] = inventory
    result["checkedDirections"] = dict(Counter(
        answer[d]["status"] for group in batch.answers.values() for answer in group.values() for d in ("forward", "reverse")
        if answer.get(d, {}).get("replay") == "ACCEPTED"))
    if len(reports) == 1 and "countsBySource" in report:
        result["countsBySource"] = report["countsBySource"]
        if "reason" in report:
            result["reason"] = report["reason"]
    conflicts = [{k: r[k] for k in ("pr", "head", "reason")} for r in reports if r.get("status") == "PATCH_CONFLICT"]
    if conflicts:
        result.update(status="PATCH_CONFLICT", conflicts=conflicts)
    errors = [{k: r[k] for k in ("pr", "stage", "reason")} for r in reports if r.get("status") == "TOOL_ERROR"]
    errors.extend(dict(pr=r["pr"], file=run["file"], stage=run["stage"], reason=run["reason"],
                       **{k: run[k] for k in ("failureKind", "diagnosticFailureKind") if k in run})
                  for r in reports for run in r["runs"] if run.get("status") == "TOOL_ERROR")
    errors.extend({k: row[k] for k in ("pr", "file", "function", "stage", "reason")}
                  for row in rows if row.get("status") == "TOOL_ERROR" and "function" in row)
    if errors:
        result.update(status="TOOL_ERROR", errors=errors)
    return result
