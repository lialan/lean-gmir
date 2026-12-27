"""Index LLVM MIR and ValueTracking dumps. Only explicit imports affect a proof."""
import re
import subprocess
from pathlib import Path

from mir import (ASSERTIONS, REGISTER, TYPE, Invalid, Unsupported, assertion_size, literal,
                 compatible, element, expect, parse_text, printer_fields, printer_guards,
                 read_rewrite, shape)
from target import DOCUMENT, YAML_START, yaml_breaks


# The dump may describe types outside the standalone proof profile.
DUMP_TYPE = r"(bf16|ppcf128|p[0-9]+|[isf][1-9][0-9]*|<[^<>]+>)"
# Both printers include register classes/banks, but usually omit the LLT.
REPORT = re.compile(rf"(?:(?:internal|dead|undef|early-clobber|renamable) )*({REGISTER}):[\w.]+(?:\({DUMP_TYPE}\))?\s+(.+)")
GENERIC = set(Path(__file__).with_name("opcodes.txt").read_text().splitlines())
BLOCK_REF = r'(%bb\.\d+)(?:\.(?:[\w.$-]+|"(?:[^"\\]|\\.)*"))?'
INTEGER = {"KnownBits", "SignBits", "IsKnownNeverZero"}
FLOAT = {"FPClasses", "SignBitKnown"}
MI_FLAGS = set("""frame-setup frame-destroy nnan ninf nsz arcp contract afn reassoc
nuw nsw exact nofpexcept nomerge unpredictable noconvergent nneg disjoint nusw
samesign inbounds lr-split nonnull""".split())
REG = re.compile(rf"(?<![\w.$])(?!(?:%ir|%subreg|%bb|%const|%stack)\.)"
                 rf"({REGISTER}(?:\.[a-zA-Z_]\w*)?|\$[\w.]+)(?![\w.-])"
                 rf"(?:\s*:\s*([\w.]+))?(?:\(tied-def (\d+)\))?(?:\s*\(\s*{DUMP_TYPE}\s*\))?")
REG_MASK = re.compile(r"<regmask[^>]*>|\b(?:CustomRegMask|liveout)\([^)]*\)")
REGISTER_FLAGS = set("""implicit implicit-def dead killed undef renamable internal
early-clobber debug-use def""".split())
# MachineFunctionProperties::print emits these names separated by exactly ", ".
MACHINE_PROPERTIES = set("""FailedISel IsSSA Legalized NoPHIs NoVRegs RegBankSelected Selected
TracksLiveness TiedOpsRewritten FailsVerification FailedRegAlloc TracksDebugUserValues""".split())


def register(function, x, ty=None):
    entry = function["registers"].setdefault(x, {})
    if ty:
        expect(entry.setdefault("type", ty) == ty, f"inconsistent type for {x}")
    return entry


def tracking(function, line):
    match = REPORT.fullmatch(line)
    expect(match, "invalid ValueTracking line " + line)
    x, ty, text = match.groups()
    fields = printer_fields(text)
    expect(fields.keys() in (INTEGER, FLOAT), "incomplete ValueTracking line")
    list(printer_guards(x, text))
    if "KnownBits" in fields:
        expect(int(fields["SignBits"]) <= len(fields["KnownBits"]), "invalid sign bit count")
    entry = register(function, x, ty)
    expect(not entry.keys() & fields.keys(), "duplicate analysis of " + x)
    entry.update(fields)


def mask_strings(text):
    return re.sub(r'`[^`]*`|"(?:[^"\\]|\\.)*"', lambda m: " " * len(m[0]), text)


def access_size(result, layout):
    """Use the LLT minimum size and MIRParser's default base alignment."""
    ty = result.get("type", "")
    lanes = 1
    if vector := re.fullmatch(r"<(vscale\s+x\s+)?(\d+)\s+x\s+(\w+)>", ty):
        lanes, ty = int(vector[2]), vector[3]
    width = {"bf16": 16, "ppcf128": 128}.get(ty)
    if re.fullmatch(r"[isf]\d+", ty):
        width = int(ty[1:])
    elif re.fullmatch(r"p\d+", ty) and layout:
        pointers = {int(space or 0): int(bits) for space, bits in
                    re.findall(r"(?:^|-)p[euzo]*(\d*)(?:\([^)]*\))?:(\d+):", layout)}
        width = pointers.get(int(ty[1:]), pointers.get(0, 64))
    base = result.get("basealign", result.get("align"))
    if width:
        size = (lanes * width + 7) // 8
        result["minSizeBytes" if vector and vector[1] else "sizeBytes"] = size
        if base is None:
            base = 1 << (size - 1).bit_length()
    elif ty == "unknown-size" and base is None:
        base = 1
    if base:
        offset = result.get("offset", 0)
        result["effectiveAlign"] = min(base, offset & -offset) if offset else base


def access(text, layout):
    result = dict(text=text)
    unquoted = mask_strings(text)
    prefix = re.split(r"\b(?:from|into|on) |,", unquoted, 1)[0]
    kind = re.search(r"\b(load store|load|store)\b", prefix)
    if kind:
        result["kind"] = kind[1]
    if m := re.search(rf"\({DUMP_TYPE}\)", prefix):
        result["type"] = m[1]
    elif "unknown-size" in prefix:
        result["type"] = "unknown-size"
    elif size := re.search(r" (\d+)\)?$", prefix.strip()):
        result["type"] = f"s{8 * int(size[1])}"
    if m := re.search(r"\bsyncscope\(( +)\)", prefix):
        result["syncscope"] = text[m.start(1)+1:m.end(1)-1]
    if m := re.search(r"\b(?:from|into|on) (.+?)(?: ([+-]) (\d+))?(?=,|\)$)", unquoted):
        result["address"] = text[m.start(1):m.end(1)]
        result["offset"] = int(m[2] + m[3]) if m[2] else 0
    result["targetFlags"] = re.findall(r'"([^"]+)"', text[:kind.start()] if kind else "")
    for key, value in re.findall(r"\b(basealign|align|addrspace) (\d+)\b", unquoted):
        result[key] = int(value)
    result["flags"] = re.findall(
        r"\b(volatile|non-temporal|invariant|dereferenceable|unordered|monotonic|"
        r"acquire|release|acq_rel|seq_cst)\b", prefix)
    orders = re.findall(r"\b(unordered|monotonic|acquire|release|acq_rel|seq_cst)\b", prefix)
    if orders:
        result["ordering"] = orders[0]
        if len(orders) == 2:
            result["failureOrdering"] = orders[1]
    result["metadata"] = dict(re.findall(r"!(\w[\w.]*) (!\d+)\b", unquoted))
    access_size(result, layout)
    return result


def arguments(text):
    """Keep quoted asm, target flags and nested operands intact."""
    start = depth = 0
    for m in re.finditer(r"""`[^`]*`|'(?:[^']|'')*'|"(?:[^"\\]|\\.)*"|[(),{}\[\]]""", text):
        token = m[0]
        if token in "({[":
            depth += 1
        elif token in ")}]":
            depth -= 1
        elif token == "," and not depth:
            yield text[start:m.start()].strip()
            start = m.end()
    if text[start:].strip():
        yield text[start:].strip()


FRAME_OBJECT = re.compile(r"fi#(-?\d+): (?:id=(\d+) )?(dead|size=\d+|variable sized)"
                          r"(?:, align=(\d+))?(?:, fixed)?(?:, at location \[SP([+-]\d+)?\])?")
JUMP_TABLE = re.compile(r"(%jump-table\.\d+):((?: %bb\.\d+)*)")
POOL_ENTRY = re.compile(r"cp#(\d+): (.*), align=(\d+)")


def index_preamble(function):
    """Link the human-readable tables to the operand IDs printed by LLVM."""
    group = function.get("preamble", {})
    for point in ("save", "restore"):
        title = point + " points"
        if title in group:
            function[point + "Points"] = group[title]
    frames = {}
    for line in group.get("Frame Objects", []):
        m = FRAME_OBJECT.fullmatch(line)
        if not m:
            continue
        index = int(m[1])
        entry = frames[index] = dict(index=index)
        if m[2]:
            entry["stackId"] = int(m[2])
        if m[3] == "dead":
            entry["dead"] = True
            continue
        entry["size"] = int(m[3][5:]) if m[3].startswith("size=") else None
        if m[4]:
            entry["align"] = int(m[4])
        if "[SP" in line:
            entry["spOffset"] = int(m[5] or 0)
    if frames:
        # Fixed object operands are numbered relative to getObjectIndexBegin().
        first = min(frames)
        function["frameObjects"] = {
            (f"%fixed-stack.{i-first}" if i < 0 else f"%stack.{i}"): frame
            for i, frame in frames.items()}
    for line in group.get("Jump Tables", []):
        if m := JUMP_TABLE.fullmatch(line):
            function.setdefault("jumpTables", {})[m[1]] = m[2].split()
    for line in group.get("Constant Pool", []):
        if m := POOL_ENTRY.fullmatch(line):
            function.setdefault("constantPool", {})["%const." + m[1]] = dict(value=m[2], align=int(m[3]))
    for live in function.get("Function Live Ins", []):
        if " in " in live:
            reg, _, virtual = live.partition(" in ")
            function.setdefault("liveInCopies", {})[reg] = virtual


def source_locations(item):
    """Read DebugLoc::print output without relying on metadata slot numbers."""
    text = item["comment"]
    if item["opcode"].startswith("DBG_"):
        if m := re.search(r"(?:^| )line no:(\d+)( indirect)?$", text):
            item["debugVariable"] = dict(line=int(m[1]), indirect=bool(m[2]))
            text = text[:m.start()]
    if "debug-location" not in item:
        return
    locations = []
    for frame in text.split(" @[ "):
        m = re.fullmatch(r"(.*?):(\d+)(?::(\d+))?(?: \])*", frame)
        if not m:
            return
        loc = dict(file=m[1], line=int(m[2]))
        if m[3]:
            loc["column"] = int(m[3])
        locations.append(loc)
    item["sourceLocations"] = locations


def block_label(label, name, index):
    block = dict(name=name, label=label, start=index)
    attrs = re.search(r" \((.*)\)$", mask_strings(label))
    stem = label[:attrs.start()] if attrs else label
    if stem.startswith(name + "."):
        block["irBlock"] = "%ir-block." + stem[len(name)+1:]
    if not attrs:
        return block
    block["attributes"] = list(arguments(label[attrs.start(1):attrs.end(1)]))
    numbers = {"align": "alignment", "max-bytes-for-alignment": "maxBytesForAlignment",
               "call-frame-size": "callFrameSize"}
    for attr in block["attributes"]:
        key, _, value = attr.partition(" ")
        if attr.startswith("%ir-block."):
            block["irBlock"] = attr
        elif key == "ir-block-address-taken":
            block["addressTakenIRBlock"] = value
        elif key in numbers and value.isdecimal():
            block[numbers[key]] = int(value)
        elif key == "bbsections":
            block["section"] = value
        elif m := re.fullmatch(r"bb_id (\d+)(?: (\d+))?", attr):
            block["bbId"] = dict(baseId=int(m[1]), cloneId=int(m[2] or 0))
    return block


def instruction(function, line):
    index = len(function["body"])
    item = dict(text=line)
    function["body"].append(item)
    if slot := re.match(r"(\d+[Berd]|invalid)\t\s*", line):
        item["slotIndex"] = slot[1]
        line = line[slot.end():]
    blocks = function["blocks"]
    if m := re.match(r"(bb\.\d+)[^:]*:", mask_strings(line)):
        label = line[:m.end()-1]
        blocks.append(block_label(label, m[1], index))
        tail = line[m.end():].strip()
        if tail and not tail.startswith(";"):
            item["text"] = label + ":"
            instruction(function, tail)
        return
    if m := re.match(r"(liveins|successors|predecessors|Function Live Ins):\s*(.*)", line):
        owner = blocks[-1] if blocks else function
        end = len(mask_strings(m[2]).partition(";")[0])
        data, comment = m[2][:end], m[2][end+1:]
        owner.setdefault(m[1], []).extend(arguments(data))
        if comment:
            item["comment"] = comment.strip()
        if m[1] == "liveins":
            masks = re.findall(r"(\$\w+):(0x[0-9a-fA-F]+)", data)
            if masks:
                owner.setdefault("liveInMasks", {}).update((x, int(mask, 16)) for x, mask in masks)
        if m[1] == "successors":
            for edge in arguments(data):
                if m := re.fullmatch(BLOCK_REF + r"\((0x[0-9a-fA-F]+|[0-9]+)\)", edge):
                    owner.setdefault("weights", {})[m[1]] = int(m[2], 16 if m[2].startswith("0x") else 10)
        return
    if "/*" in line:
        for comment in reversed(list(re.finditer(r"/\*.*?\*/", mask_strings(line)))):
            line = line[:comment.start()] + " " + line[comment.end():]
        line = line.strip()
        if not line:
            return
    if blocks and ";" in line:
        end = mask_strings(line).find(";")
        if end >= 0:
            item["comment"] = line[end+1:].strip()
            line = line[:end].rstrip()
    if blocks and line == "}":
        bundles = blocks[-1].get("bundles")
        expect(bundles and "end" not in bundles[-1], "unexpected bundle end")
        bundles[-1]["end"] = index
        return
    if line.startswith(("#", ";")) or line == "{":
        return
    if not blocks:
        # Human dumps print frame objects, jump tables and constants before bb.0.
        group = function.setdefault("preamble", {})
        if line in ("save points are empty", "restore points are empty"):
            group[line.removesuffix(" are empty")] = []
        elif line.endswith(":") and not line.startswith("%jump-table."):
            group.setdefault(line[:-1], [])
        else:
            group.setdefault(next(reversed(group), "other"), []).append(line)
        return
    item["block"] = blocks[-1]["name"]
    if line.endswith(" {"):
        blocks[-1].setdefault("bundles", []).append(dict(start=index))
        line = line[:-2]
    # Only unquoted separators belong to the surrounding instruction.
    masked = mask_strings(line)
    boundary = len(masked.partition(" :: ")[0])
    code, mem = line[:boundary], line[boundary+4:]
    # LLVM tests also use "%0:_(i8)= COPY ...". Some operands contain
    # equals signs, so only split a definition before the opcode.
    lhs, rhs = "", code
    if (eq := masked.find("=", 0, boundary)) >= 0 and REG.search(masked, 0, eq):
        lhs, rhs = code[:eq].strip(), code[eq+1:].strip()
    parts = rhs.split(None, 1)
    flags = []
    while parts and parts[0] in MI_FLAGS:
        flags.append(parts[0])
        parts = parts[1].split(None, 1) if len(parts) > 1 else []
    if not parts:
        return
    op = parts[0]
    item.update(opcode=op, flags=flags, defs=[], uses=[], operands=[])
    item["arguments"] = list(arguments(parts[1])) if len(parts) > 1 else []
    if op == "CFI_INSTRUCTION" and item["arguments"]:
        # LLVM prints one CFI index as a directive with DWARF registers.
        # They are not MachineOperand register uses.
        cfi = re.split(r",\s*(?=[a-z]+-)", parts[1], 1)[0]
        directive, _, operands = cfi.partition(" ")
        item["cfi"] = dict(directive=directive, operands=list(arguments(operands)))
    for i, arg in enumerate(item["arguments"]):
        if m := re.search(r" ([+-]) (\d+)$", arg):
            item.setdefault("offsets", []).append(dict(argument=i, offset=int(m[1]+m[2])))
            arg = arg[:m.start()]
        arg = re.sub(r"^target-flags\([^()]*\)\s+", "", arg)
        if arg.startswith("!"):
            item.setdefault("metadataOperands", []).append(arg)
        elif re.fullmatch(r"csr_\w+", arg):
            item.setdefault("registerMasks", []).append(arg)
        elif re.fullmatch(r"(?:(?:i\d+|half|bfloat|float|double|fp128) )?"
                          r"(?:-?(?:0x\w+|\d+(?:\.\d+(?:[eE][+-]?\d+)?)?)|true|false)", arg):
            item.setdefault("immediates", []).append(arg)
        elif m := re.fullmatch(r"(intpred|floatpred|intrinsic|shufflemask|lanemask|"
                               r"dbg-instr-ref|liveout|blockaddress|target-index)\((.*)\)", arg):
            item[m[1]] = list(arguments(m[2]))
            if m[1] == "dbg-instr-ref":
                item.setdefault("debugReferences", []).append(dict(reference=item[m[1]]))
    if op in ("INLINEASM", "INLINEASM_BR") and item["arguments"]:
        # Human dumps describe operand groups as $0:[regdef:...]. Both the
        # group ID and any tiedto:$N inside the descriptor are operand numbers.
        item["asmFlags"] = re.findall(r"\[([a-z]+)\]", mask_strings(item["arguments"][0]))
        descriptor = re.compile(r"\$\d+:\[([^]]*)\]")
        item["asmOperands"] = descriptor.findall(mask_strings(rhs))
        if item["asmOperands"] or item["asmFlags"]:
            rhs = descriptor.sub("", mask_strings(rhs))
        elif len(item["arguments"]) > 1:
            # YAML spells the extra flags and operand groups without brackets.
            item["asmFlags"] = item["arguments"][1].split()
            item["asmOperands"] = [arg for arg in item["arguments"][2:]
                                   if re.match(r"(?:regdef(?:-ec)?|reguse|clobber|imm|mem|func)\b", arg)]
    for sym in re.finditer(r"<mcsymbol ([^>]+)>", masked[:boundary]):
        item.setdefault("mcSymbols", []).append(line[sym.start(1):sym.end(1)])
    for code, defining in ((lhs, True), (rhs, False)):
        if op == "CFI_INSTRUCTION":
            continue
        # Inline asm strings may contain $0 or %0 placeholders.
        code = re.sub(r"<mcsymbol [^>]+>", "", mask_strings(code))
        # A printed call mask can be abbreviated. Its registers are not uses.
        if masks := REG_MASK.findall(code):
            item.setdefault("registerMasks", []).extend(masks)
            code = REG_MASK.sub("", code)
        for match in REG.finditer(code):
            reg, bank, tie, ty = match.groups()
            if reg == "$noreg" or code[:match.start()].endswith("tiedto:"):
                continue
            x, _, sub = reg.partition(".")
            prefix = code[:match.start()].rsplit(",", 1)[-1].split()
            modifiers = [word for word in prefix if word in REGISTER_FLAGS]
            definition = defining or "implicit-def" in modifiers or "def" in modifiers
            item["defs" if definition else "uses"].append(x)
            operand = dict(register=x, definition=definition, flags=modifiers)
            if tie:
                operand["tiedDef"] = int(tie)
            if sub:
                operand["subregister"] = sub
            if bank:
                operand["classOrBank"] = bank
            if ty:
                operand["type"] = ty
                # MIR can supply the LLT on a use instead of the definition.
                if x.startswith("%"):
                    register(function, x, ty)
            item["operands"].append(operand)
    for key, pattern in (
        ("frameIndices", r"%(?:fixed-)?stack\.\d+"),
        ("constantPool", r"%const\.\d+"),
        ("jumpTables", r"%jump-table\.\d+"),
        ("subregisterIndices", r"%subreg\.\w+"),
        ("targetFlags", r"target-flags\(([^()]+)\)"),
    ):
        if refs := re.findall(pattern, masked[:boundary]):
            item[key] = refs
    # Consume quoted names in one piece, including punctuation in IR names.
    for ref in re.finditer(r'"(?:[^"\\]|\\.)*"|(?:%ir(?:-block)?\.|[@&])(?:[\w.$-]+|"(?:[^"\\]|\\.)*")',
                           line[:boundary]):
        if ref[0][0] == '"' or (op in ("INLINEASM", "INLINEASM_BR") and ref[0].startswith('&"')):
            continue
        item.setdefault("irValues" if ref[0].startswith("%") else "symbols", []).append(ref[0])
    if targets := re.findall(r"%bb\.\d+", masked[:boundary]):
        item["blockOperands"] = targets
    for arg in item["arguments"]:
        key, _, value = arg.partition(" ")
        if key in ("debug-location", "debug-instr-number", "heap-alloc-marker", "pcsections",
                   "mmra", "cfi-type", "pre-instr-symbol", "post-instr-symbol", "deactivation-symbol"):
            item[key] = value
    if "comment" in item and isinstance(function["properties"], list):
        source_locations(item)
    if "debug-instr-number" in item:
        function.setdefault("debugInstructions", {})[item["debug-instr-number"]] = index
    if mem:
        layout = function.get("target", {}).get("datalayout")
        item["memory"] = [access(m, layout) for m in arguments(mem)]
    if op in ("PHI", "G_PHI"):
        args = item["arguments"]
        item["incoming"] = [dict(value=v, block=m[1]) for v, b in zip(args[::2], args[1::2])
                            if (m := re.fullmatch(BLOCK_REF, b))]
    if op in ("G_BR", "G_BRCOND") and "blockOperands" in item:
        blocks[-1].setdefault("branchTargets", []).extend(item["blockOperands"])
    for x in item["uses"]:
        register(function, x).setdefault("uses", []).append(index)
    for x in item["defs"]:
        entry = register(function, x)
        ty = entry.get("type")
        entry.setdefault("definitions", []).append(index)
        if not ty:
            continue
        if op in ASSERTIONS and re.fullmatch(TYPE, ty):
            immediate = re.search(r",\s*(\d+)\s*(?:,|$)", rhs)
            expect(immediate, "invalid assertion")
            try:
                n, w = assertion_size(op, shape(ty), immediate[1])
            except Unsupported:
                # The target's pointer size may be outside the proof profile.
                continue
            if op == "G_ASSERT_ALIGN":
                entry["assertion"] = f"align({x}, {n})"
            elif op == "G_ASSERT_SEXT":
                entry["assertion"] = f"signbits({x}, {w+1-n})"
            else:
                entry["assertion"] = f"urange({x}, 0, {(1 << n)-1})"


def metadata_fields(value):
    if m := re.fullmatch(r"(?:distinct )?!\w+\((.*)\)", value):
        return {k: v.strip() for part in arguments(m[1])
                for k, sep, v in [part.partition(":")] if sep and k.isidentifier()}
    return {}


def metadata_refs(value):
    return re.findall(r"!\d+\b", mask_strings(value))


def range_node(value):
    if not (m := re.fullmatch(r"(?:distinct )?!\{([^{}]*)\}", value)):
        return None
    args = [re.fullmatch(r"i(\d+) (-?\d+|true|false)", a.strip()) for a in m[1].split(",")]
    if len(args) % 2 == 0 and all(args) and len({a[1] for a in args}) == 1:
        w = int(args[0][1])
        if 1 <= w <= 256 and (w == 1 or all(a[2] not in ("true", "false") for a in args)):
            values = [int(literal(f"i{w} {a[2]}")[2], 16) for a in args]
            return dict(width=w, halfOpen=list(zip(values[::2], values[1::2])))
    return None


def header_debug(row):
    return {key.removeprefix("debug-info-"): value.strip("'\"")
            for key, value in row.items() if key.startswith("debug-info-") and value not in ("''", '""')}


def index_metadata(function, module):
    # Resolve IDs before interpreting their contents. A machine-local node
    # must shadow a module node even when only the latter looks like a range.
    local = function["properties"].get("machineMetadataNodes", [])
    nodes = {}
    if isinstance(local, list):
        for row in local:
            row = row.removeprefix("- ")
            if row.startswith("'"):
                row = row[1:-1].replace("''", "'")
            if m := re.fullmatch(r"(!\d+) = (.*)", row):
                nodes[m[1]] = m[2]
    pending = list(nodes)
    for table in ("entry_values", "stack", "fixedStack"):
        for row in function["properties"].get(table, []):
            if isinstance(row, dict):
                for value in header_debug(row).values():
                    pending.extend(metadata_refs(value))
    for item in function["body"]:
        if "opcode" in item and "!" in item["text"]:
            pending.extend(metadata_refs(mask_strings(item["text"]).partition(";")[0]))
    # Keep just the reachable module nodes. Alias scopes and debug types
    # may reference themselves, so leave edges as IDs.
    reachable = {}
    while pending:
        key = pending.pop()
        if key in reachable:
            continue
        value = nodes.get(key, module.get(key))
        if value is None:
            continue
        refs = metadata_refs(value)
        reachable[key] = dict(text=value, references=refs)
        if fields := metadata_fields(value):
            reachable[key]["fields"] = fields
        pending.extend(refs)
    if reachable:
        function["metadataNodes"] = reachable
    for item in function["body"]:
        if loc := item.get("debug-location"):
            value = reachable.get(loc, {}).get("text", loc)
            if value.removeprefix("distinct ").startswith("!DILocation("):
                item["debugLocation"] = metadata_fields(value)
        memory = item.get("memory", [])
        for mmo in memory:
            key = mmo["metadata"].get("range")
            if key in reachable and (intervals := range_node(reachable[key]["text"])):
                mmo["intervals"] = intervals
        if item.get("opcode") == "G_LOAD" and len(memory) == 1 and len(item["defs"]) == 1:
            entry = function["registers"][item["defs"][0]]
            if "intervals" in memory[0] and "type" in entry and entry["type"] == memory[0].get("type"):
                entry["range"] = memory[0]["intervals"]


def function_name(name, mode):
    # The three LLVM printers use different escaping for the same symbol.
    if mode == "tracking":
        name = name[1:]
        if not name.startswith('"'):
            return name  # An unquoted numeric operand is a module slot.
        expect(len(name) >= 2 and name.endswith('"'), "unterminated LLVM name")
        name = re.sub(rb"\\(\\|[0-9a-fA-F]{2})",
                      lambda m: b"\\" if m[1] == b"\\" else bytes([int(m[1], 16)]),
                      name[1:-1].encode()).decode()
    elif mode == "header" and name.startswith(("'", '"')):
        expect(len(name) >= 2 and name[-1] == name[0], "unterminated YAML name")
        if name.startswith("'"):
            name = name[1:-1].replace("''", "'")
        else:
            escapes = {"0": "\0", "a": "\a", "b": "\b", "t": "\t", "n": "\n", "v": "\v",
                       "f": "\f", "r": "\r", "e": "\x1b", '"': '"', "\\": "\\", "/": "/", " ": " ",
                       "N": "\x85", "_": "\xa0", "L": "\u2028", "P": "\u2029"}

            def decode(m):
                token = m[1]
                if token in escapes:
                    return escapes[token]
                expect(len(token) > 1, "invalid YAML escape")
                value = int(token[1:], 16)
                expect(value <= 0x10ffff and not 0xd800 <= value <= 0xdfff, "invalid YAML character")
                return chr(value)

            name = re.sub(r"\\(x[\da-fA-F]{2}|u[\da-fA-F]{4}|U[\da-fA-F]{8}|.)", decode, name[1:-1])
    # Reserve plain numbers for slots. Keep the mapping injective even
    # when a function's literal name contains the surrounding quotes.
    if name.isdigit() or name.startswith('"'):
        return '"' + name.replace("\\", "\\\\").replace('"', '\\22') + '"'
    return name


MACHINE_HEADER = re.compile(r"# Machine code for function (.*):(?: (.*))?")
MACHINE_END = re.compile(r"# End machine code for function (.*)\.")
LIVE_IN = r"\$[\w.]+(?: in %\w+)?"
PREAMBLE = re.compile(r"Frame Objects:|save/restore points:|(?:save|restore) points(?::| are empty)"
                      r"|%bb\.\d+|Jump Tables:|Constant Pool:"
                      rf"|Function Live Ins: {LIVE_IN}(?:, {LIVE_IN})*")


def machine_lines(text):
    """Keep the IR for target and metadata lookup, but never parse its contents as machine code."""
    embedded = False
    for raw in text.removeprefix("\ufeff").split("\n"):
        if embedded and (not raw.strip() or raw.startswith(" ")):
            continue
        marker = DOCUMENT.fullmatch(raw) if raw.startswith(("---", "...")) else None
        embedded = bool(marker and marker[2])
        yield raw


def snapshot_frames(text):
    """A snapshot may have one IR module followed by complete, unique debug frames."""
    if "# Machine code for function " not in text and "# End machine code for function " not in text:
        return []
    text = yaml_breaks(text)
    if any(re.match(r" *(?:name|body)\s*:", raw) for raw in machine_lines(text)):
        # A YAML comment can look exactly like a frame delimiter, even
        # between documents. Require the whole stream to be MIR in this case.
        from gisel import mir_documents
        try:
            docs = list(mir_documents(enumerate(text.split("\n"), 1)))
        except ValueError as error:
            raise Invalid("ambiguous machine dump") from error
        expect(docs and not any(line.lstrip().startswith("#") for doc in docs for _, line in doc.body or ()),
               "ambiguous machine dump")
        return []
    names = []
    current = None
    outside = []
    for raw in machine_lines(text):
        line = raw.strip()
        if header := MACHINE_HEADER.fullmatch(line):
            expect(current is None and header[1], "ambiguous machine dump")
            current = header[1]
            names.append(current)
            preamble = True
        elif end := MACHINE_END.fullmatch(line):
            expect(current == end[1], "ambiguous machine dump")
            current = None
        elif current is None:
            if line and not line.startswith(("#", ";", "*** IR Dump ")):
                outside.append((len(names), raw))
        else:
            expect(not line.startswith("# End machine code for function "), "ambiguous machine dump")
            # A pass switch or YAML property can end the body early in read_dump.
            expect(not re.match(r"(?:[#;] )?\*\*\* IR Dump |(?:name|body)\s*:|---|\.\.\.", line),
                   "ambiguous machine dump")
            if preamble and line and not line.startswith(("#", ";")):
                preamble = not re.match(r"(?:(?:\d+[Berd]|invalid)\t\s*)?bb\.\d+[^:]*:", line)
                if preamble:
                    expect(any(p.fullmatch(line) for p in (PREAMBLE, FRAME_OBJECT, JUMP_TABLE, POOL_ENTRY)),
                           "ambiguous machine dump")
    expect(current is None and len(set(names)) == len(names), "ambiguous machine dump")
    if names and outside:
        # Never mix a machine mapping (including an implicit one) with debug frames.
        expect(len(outside) == 2 and all(not count for count, _ in outside), "ambiguous machine dump")
        start, end = (DOCUMENT.fullmatch(raw) for _, raw in outside)
        expect(start and start[1] == "---" and start[2] and end and end[1] == "..." and not end[2],
               "ambiguous machine dump")
    return names


# A new-PM printer's report is between its Before and After snapshots.
# Either snapshot can be suppressed. Never attach facts to a different pass.
PASS_DUMP = re.compile(r"^; \*\*\* IR Dump (Before|After) (\S+) on ([^\n]*) \*\*\*\n"
                       r"(^# Machine code for function .*?^# End machine code for function [^\n]*$)",
                       re.M | re.S)
PASS_FIELDS = {"GISelValueTrackingPrinterPass": INTEGER,
               "GISelValueTrackingFPClassPrinterPass": FLOAT}


def read_pass_dumps(text, functions, pass_name):
    dumps = list(PASS_DUMP.finditer(text))
    gaps = [text[start:end].strip() for start, end in zip(
        [0, *(m.end() for m in dumps)], [*(m.start() for m in dumps), len(text)])]
    matched = set()
    for i, m in enumerate(dumps):
        position, name, subject, body = m.groups()
        snapshot = {}
        read_dump(body, snapshot)
        (key, function), = snapshot.items()
        function["pass"] = dict(position=position, name=name, id=name)
        gap = i if position == "After" else i + 1
        if name in PASS_FIELDS and gaps[gap].startswith("name: @"):
            facts = {}
            read_dump(gaps[gap], facts)
            # Only the adjacent report prints an unnamed function's module slot.
            if not key and not subject and len(facts) == 1:
                slot = next(iter(facts))
                expect(slot.isascii() and slot.isdigit(), "expected an unnamed function slot")
                key = slot
            expect(list(facts) == [key], "ValueTracking function mismatch")
            for reg, info in facts[key]["registers"].items():
                expect(PASS_FIELDS[name] <= info.keys(), "ValueTracking pass mismatch")
                register(function, reg, info.get("type")).update(info)
            matched.add(gap)
        if pass_name and pass_name != name:
            continue
        first = functions.setdefault(key, function)
        if first is not function:
            first.setdefault("later", []).append(function)
    for i, gap in enumerate(gaps):
        expect(i in matched or not re.search(r"^(?:name: @|# Machine code for function )", gap, re.M),
               "unmatched machine dump or printer report")


def read_dump(text, functions, *, pass_name=None, snapshot=None):
    if "\r" in text:
        expect(YAML_START.match(text), "unexpected carriage return in machine dump")
        text = yaml_breaks(text)
    # A snapshot already has validated frame boundaries. Only analysis logs
    # need the separate pass splitter to attach adjacent printer reports.
    if snapshot is None and PASS_DUMP.search(text):
        return read_pass_dumps(text, functions, pass_name)
    # -print-after-all interleaves IR and MachineFunction dumps. A metadata
    # number in an earlier IR snapshot cannot identify a later MIR range.
    current_pass = None
    target = dict(re.findall(r'^\s*target (triple|datalayout) = "([^"]+)"', text, re.M))
    metadata = dict(re.findall(r"^[ \t]*(!\d+) = (.+)$", text, re.M))
    yaml_functions = []
    # The YAML printer leaves unnamed functions blank. ValueTracking uses
    # their module slot numbers, which also count unnamed global variables.
    unnamed = iter(re.findall(r"^\s*define\b[^\n]*?@(\d+)\(", text, re.M))
    embedded = bool(re.search(r"^---\s*\|", text, re.M))
    anonymous = 0
    mode = function = key = None
    pending = {}
    indent = 0
    # Use the same line boundary as region_capture.frames. Check the full
    # header before stripping whitespace can hide a control character.
    for raw in machine_lines(text):
        # An empty frame list identifies YAML. Only debug dumps and
        # analysis logs use hash comments as pass or function delimiters.
        if snapshot == [] and raw.lstrip().startswith("#"):
            continue
        if raw.lstrip().startswith("# Machine code for function "):
            expect(raw.isprintable(), "invalid machine function header")
        raw = raw.rstrip()
        line = raw.lstrip()
        if m := re.match(r"# \*\*\* IR Dump (Before|After) (.+) \(([^()]+)\) \*\*\*", line):
            current_pass = dict(position=m[1], name=m[2], id=m[3])
            mode = None
            continue
        if line.startswith("*** IR Dump "):
            mode = "ir"
            continue
        if mode == "ir" and not line.startswith("# Machine code for function "):
            continue
        if mode == "body" and line.startswith("; Irreducible loop header weight:"):
            if function["blocks"]:
                function["blocks"][-1]["loopHeaderWeight"] = int(line.split()[-1])
            continue
        if mode == "body" and line.startswith("; predecessors:"):
            line = line[2:]
        if not line or line.startswith(";") or (mode in ("header", "pending") and line.startswith("#")):
            continue
        if mode == "pending" and not pending:
            indent = len(raw) - len(line)
        if indent and raw.startswith(" " * indent):
            raw = raw[indent:]
        # A YAML block scalar ends at the next property at the same indentation.
        if mode == "body" and isinstance(function["properties"], dict) and re.match(
                r"[\w-]+\s*:", raw):
            mode = "header"
        human = MACHINE_HEADER.fullmatch(line)
        yaml = re.fullmatch(r"name\s*:\s+(.+)", raw) if mode != "ir" else None
        if human or yaml:
            name = (human or yaml)[1]
            key = None
            mode = "body" if human else "tracking" if name.startswith("@") else "header"
            name = function_name(name, mode)
            if mode == "header" and not name:
                name = next(unnamed, None) if embedded else str(anonymous)
                expect(name is not None, "unmatched unnamed machine function")
                anonymous += 1
            if human and pass_name and (not current_pass or current_pass["id"] != pass_name):
                mode = "skip"
                continue
            entry = dict(registers={}, body=[], blocks=[])
            function = functions.setdefault(name, entry)
            if human and "properties" in function:
                function.setdefault("later", []).append(entry)
                function = entry
            if human and current_pass:
                function["pass"] = current_pass
            if target:
                function["target"] = target
            if mode != "tracking":
                expect("properties" not in function, "multiple MIR snapshots for " + name)
                if human:
                    props = human[2].split(", ") if human[2] else []
                    expect(set(props) <= MACHINE_PROPERTIES and len(set(props)) == len(props),
                           "invalid machine function properties")
                    function["properties"] = props
                else:
                    yaml_functions.append(function)
                    function["properties"] = pending
                    pending = {}
        elif raw in ("...", "---") or MACHINE_END.fullmatch(line):
            expect(not pending, "missing machine function name")
            mode = "pending" if raw == "---" else None
            indent = 0
            key = None
        elif mode in ("skip", "ir"):
            continue
        elif mode == "tracking":
            tracking(function, line)
        elif mode in ("pending", "header"):
            props = pending if mode == "pending" else function["properties"]
            if re.fullmatch(r"body\s*:\s*\|[-+]?", raw):
                expect(mode == "header", "missing machine function name")
                mode = "body"
            elif m := re.fullmatch(r"([\w-]+)\s*:\s*(.*)", raw):
                key, value = m.groups()
                expect(key not in props, "duplicate MIR property " + key)
                props[key] = value or []
            elif raw[0].isspace() or raw.startswith("-"):
                expect(key is not None, "missing MIR property")
                if isinstance(props[key], str):
                    props[key] = [props[key]]
                if key in ("frameInfo", "machineFunctionInfo"):
                    props[key].append(raw)
                else:
                    props[key].append(re.sub(r"^-\s+", "- ", line))
            else:
                raise Invalid("invalid MIR property " + line)
        elif mode == "body":
            instruction(function, line)
        elif not line.startswith(("#", "---")) and not raw.startswith(" "):
            raise Invalid("unexpected dump line " + line)
    expect(not pending, "missing machine function name")
    for f in yaml_functions:
        properties = f["properties"]
        for key, value in properties.items():
            if key in ("frameInfo", "machineFunctionInfo") and isinstance(value, list) and value:
                properties[key] = nested_property(value)
            else:
                properties[key] = property_value(value)
        index_metadata(f, metadata)


def annotate(function, text):
    """Import by exact live-in name only. Reparse the result before export."""
    declarations = {}
    parse_text(text, input_types=declarations)
    terms = []
    for x, spelling in declarations.items():
        ty = shape(spelling)
        entry = function["registers"].get(x)
        expect(entry, "missing analysis for " + x)
        if "properties" in function:
            expect(len(entry.get("definitions", [])) == 1, "missing or ambiguous definition of " + x)
        if "type" in entry:
            actual = entry["type"]
            if not re.fullmatch(TYPE, actual):
                raise Unsupported("unsupported analysis type " + actual)
            expect(shape(actual) == ty and compatible(element(actual), element(spelling))
                   and element(actual).startswith("p") == element(spelling).startswith("p"),
                   "analysis type mismatch for " + x)
        w = ty[1] if isinstance(ty, tuple) else ty
        fields = []
        for key in ("KnownBits", "SignBits", "IsKnownNeverZero", "FPClasses", "SignBitKnown"):
            if key not in entry:
                continue
            fields.append(f"{key}:{entry[key]}")
        if fields:
            terms.append(f"{x} " + " ".join(fields))
        if "assertion" in entry:
            terms.append(entry["assertion"])
        if "range" in entry:
            ranges = entry["range"]
            expect(ranges["width"] == w, "range width mismatch")
            bounds = ", ".join(str(v) for pair in ranges["halfOpen"] for v in pair)
            terms.append(f"ranges({x}, {bounds})")
    expect(terms, "no matching analysis facts")
    lines = text.splitlines(keepends=True)
    i = next(i for i, line in enumerate(lines) if line.partition(";")[0].strip()
             and not line.strip().startswith(("inputs ", "target ")))
    lines.insert(i, "".join(f"pre {term}\n" for term in terms))
    result = "".join(lines)
    read_rewrite(result)
    return result.rstrip("\n")


def nested_property(lines):
    """Decode the indented maps and sequences in LLVM's frame and target info."""
    indent = len(lines[0]) - len(lines[0].lstrip())
    rows = []
    for line in lines:
        if not line.startswith(" " * indent):
            return lines
        text = line[indent:]
        if not text.startswith(" "):
            rows.append([])
        rows[-1].append(text)
    if rows[0][0].startswith("- "):
        values = []
        for head, *tail in rows:
            if not head.startswith("- "):
                return lines
            item = head[2:].lstrip()
            if re.match(r"[\w-]+:", item):
                values.append(nested_property(["  " + item, *tail]))
            elif tail:
                return lines
            else:
                values.append(item)
        return values
    fields = {}
    for head, *tail in rows:
        key, sep, value = head.partition(":")
        if not sep or key in fields or not re.fullmatch(r"[\w-]+", key):
            return lines
        value = value.strip()
        if tail and not value:
            fields[key] = nested_property(tail)
        else:
            fields[key] = property_value(" ".join([value, *(line.strip() for line in tail)]))
    return fields


def property_value(value):
    """Index the flat maps and lists emitted by MIRPrinter, preserving other YAML."""
    if value == "{}":
        return {}
    if value == "[]":
        return []
    if not isinstance(value, list) or not value:
        return value
    if all(re.fullmatch(r"[\w-]+:.*", line) for line in value):
        return {k: v.strip() for k, _, v in (line.partition(":") for line in value)}
    if re.match(r"- \{\s*bb:", value[0]) and any("fwdArgRegs:" in line for line in value):
        rows = []
        for row in re.split(r"\n- (?=\{\s*bb:)", "\n".join(value)[2:]):
            head, sep, args = row[:-1].partition("fwdArgRegs:")
            ids = re.search(r",\s*calleeTypeIds:\s*\[([\d,\s]*)\]\s*$", args)
            if ids:
                args = args[:ids.start()]
            if not row.endswith("}"):
                return value
            fields = property_value(["- " + head.rstrip(", ") + " }"])
            if not isinstance(fields[0], dict):
                return value
            if sep:
                fields[0]["fwdArgRegs"] = property_value(
                    "[]" if args.strip() == "[]" else args.strip().splitlines())
            if ids:
                fields[0]["calleeTypeIds"] = [int(v) for v in arguments(ids[1])]
            rows.append(fields[0])
        return rows
    if value[0].startswith("- bb:"):
        rows = re.split(r"\n- (?=bb:)", "\n".join(value)[2:])
        return [property_value(row.splitlines()) for row in rows]
    if not value[0].startswith("- {"):
        return value
    rows = []
    for row in re.split(r"\n- (?=\{)", "\n".join(value)[2:]):
        if not row.endswith("}"):
            return value
        fields = {}
        for field in arguments(row[1:-1].replace("\n", " ")):
            key, sep, body = field.partition(":")
            if not sep or not re.fullmatch(r"[\w-]+", key) or key in fields:
                return value
            fields[key] = body.strip()
        rows.append(fields)
    return rows


def index_yaml(function, properties):
    """Index the block-style tables emitted by MIRPrinter by operand ID."""
    # Declaration rows and debug records do not define or read a register.
    for i, row in enumerate(properties.get("registers", [])):
        if isinstance(row, dict) and "id" in row:
            register(function, "%" + row["id"])["declaration"] = i
    for row in properties.get("liveins", []):
        if isinstance(row, dict) and "reg" in row:
            virtual = row.get("virtual-reg", "").strip("'\"")
            if virtual:
                function.setdefault("liveInCopies", {})[row["reg"].strip("'\"")] = virtual
    for i, row in enumerate(properties.get("entry_values", [])):
        if isinstance(row, dict) and "entry-value-register" in row:
            reg = row["entry-value-register"].strip("'\"")
            register(function, reg).setdefault("entryValues", []).append(i)

    targets = properties.get("prefetch-targets")
    if targets:
        text = targets if isinstance(targets, str) else " ".join(targets)
        for base, clone, index in re.findall(r"bb_id (\d+),\s*(\d+),\s*(\d+)", text):
            function.setdefault("prefetchTargets", []).append(
                dict(baseId=int(base), cloneId=int(clone), callsiteIndex=int(index)))
    if properties.get("callSites") or properties.get("calledGlobals"):
        # LLVM offsets count machine instructions, including those in bundles.
        blocks = {}
        for item in function["body"]:
            if "opcode" in item:
                blocks.setdefault("%" + item["block"], []).append(item)
        for table, name in (("callSites", "callSite"), ("calledGlobals", "calledGlobal")):
            for row in properties.get(table, []):
                if isinstance(row, dict) and "bb" in row and "offset" in row:
                    items = blocks.get(row["bb"].strip("'\""), [])
                    offset = int(row["offset"])
                    if 0 <= offset < len(items):
                        items[offset][name] = row

    for key, prefix in (("fixedStack", "%fixed-stack."), ("stack", "%stack.")):
        for row in properties.get(key, []):
            if isinstance(row, dict) and "id" in row:
                frame = dict(id=int(row["id"]))
                for field, attr in (("alignment", "align"), ("size", "size"), ("offset", "offset")):
                    if field in row:
                        frame[attr] = int(row[field])
                if debug := header_debug(row):
                    frame["debug"] = debug
                if row.get("type") == "variable-sized":
                    frame["size"] = None
                function.setdefault("frameObjects", {})[prefix + row["id"]] = frame

    for key in ("jumpTable", "constants"):
        lines = properties.get(key)
        if not isinstance(lines, list):
            continue
        # A block list can wrap at arbitrary points in a jump table.
        table = "\n".join(line for line in lines if isinstance(line, str))
        table = table.replace("-\nid:", "- id:")
        for match in re.finditer(r"(?ms)^- id:\s*(\d+)\n(.*?)(?=^- id:|\Z)", table):
            i, row = match.groups()
            if key == "jumpTable":
                if blocks := re.search(r"blocks:\s*\[([^]]*)\]", row):
                    function.setdefault("jumpTables", {})["%jump-table." + i] = re.findall(
                        r"%bb\.\d+", blocks[1])
            elif constant := re.search(r"^value:\s*(.+)", row, re.M):
                entry = dict(value=constant[1].strip("'"))
                if alignment := re.search(r"^alignment:\s*(\d+)", row, re.M):
                    entry["align"] = int(alignment[1])
                function.setdefault("constantPool", {})["%const." + i] = entry


def index_debug(function, substitutions):
    # A single DBG_INSTR_REF may refer to several operand pairs. Follow the
    # substitutions in order and retain their subregister indices for inspection.
    table = {(row["srcinst"], row["srcop"]): row for row in substitutions
             if isinstance(row, dict) and row.keys() >= {"srcinst", "srcop", "dstinst", "dstop"}}
    definitions = function.get("debugInstructions", {})
    for item in function["body"]:
        for ref in item.get("debugReferences", []):
            pair = tuple(ref["reference"])
            seen = set()
            while pair in table and pair not in seen:
                seen.add(pair)
                row = table[pair]
                ref.setdefault("substitutions", []).append(row)
                pair = row["dstinst"], row["dstop"]
            if len(pair) == 2 and pair not in seen and pair[0] in definitions:
                ref["definition"] = definitions[pair[0]]


def typed_defs(function):
    for item in function["body"]:
        # GISelValueTracking iterates MI.defs(), excluding implicit defs
        # and inline assembly outputs among the variadic operands.
        for operand in item.get("operands", []):
            if not operand["definition"] or {"implicit-def", "def"}.intersection(operand["flags"]):
                continue
            x = operand["register"]
            entry = function["registers"][x]
            if "type" in entry:
                yield x, item["opcode"], entry["type"]


def index_cfg(function, canonical=None):
    blocks = function["blocks"]
    by_name = {"%" + block["name"]: block for block in blocks}
    if canonical is not None:
        # The printer passes preserve block order. MIRParser may renumber blocks.
        printed = canonical["blocks"]
        expect(len(printed) == len(blocks), "llc block count mismatch")
        ids = {"%" + new["name"]: "%" + old["name"] for old, new in zip(blocks, printed)}
    for i, block in enumerate(blocks):
        if "successors" in block or isinstance(function["properties"], list):
            block["successorSource"] = "printed"
        elif canonical is not None:
            block["successorSource"] = "llc"
            block["successors"] = [ids[edge.partition("(")[0]] for edge in printed[i].get("successors", [])]
        else:
            # LLVM guessSuccessors skips PHIs and adds the next block unless
            # the last non-debug instruction is a barrier. Target opcodes
            # require TargetInstrInfo to decide whether they fall through.
            end = blocks[i+1]["start"] if i+1 < len(blocks) else len(function["body"])
            targets = {}
            last = None
            for item in function["body"][block["start"]:end]:
                op = item.get("opcode")
                if not op or op.startswith("DBG_"):
                    continue
                last = op
                if op not in ("PHI", "G_PHI"):
                    for dest in item.get("blockOperands", []):
                        targets[dest] = None
            block["successorSource"] = "inferred"
            if i+1 < len(blocks) and last not in ("G_BR", "G_BRINDIRECT", "G_BRJT"):
                if not block.get("bundles") and (last in GENERIC or last in (None, "PHI", "COPY")):
                    targets["%" + blocks[i+1]["name"]] = None
                else:
                    block["successorSource"] = "partial"
            block["successors"] = list(targets)
        for edge in block.get("successors", []):
            target = re.match(r"%bb\.\d+", edge)
            if target and target[0] in by_name:
                predecessors = by_name[target[0]].setdefault("predecessors", [])
                if "%" + block["name"] not in predecessors:
                    predecessors.append("%" + block["name"])


def run_printers(args, functions):
    expect(len(args.dumps) == 1, "--llc requires one YAML MIR file")
    passes = ["print<gisel-value-tracking>"]
    required = INTEGER
    if not args.integer_only:
        passes.append("print<gisel-value-tracking-fpclass>")
        required = INTEGER | FLOAT
    cmd = [str(args.llc), "-passes=" + ",".join(passes)]
    if args.mtriple:
        cmd.append("-mtriple=" + args.mtriple)
    run = subprocess.run([*cmd, "-x", "mir", str(args.dumps[0]), "-o", "-"],
                         capture_output=True, text=True, timeout=120)
    if run.returncode:
        error = next((line for line in run.stderr.splitlines() if "ERROR:" in line or "Assertion " in line), None)
        raise Invalid(error or run.stderr[:1200])
    printers, canonical = {}, {}
    read_dump(run.stderr, printers)
    read_dump(run.stdout, canonical)
    expect(printers.keys() == functions.keys() == canonical.keys(), "llc function names differ from the dump")
    for name, function in functions.items():
        # MIRParser can renumber even a dense set of registers. The print
        # passes preserve instruction and def order. Check against the MIR
        # emitted in this invocation before using any printed register ID.
        before = list(typed_defs(function))
        after = list(typed_defs(canonical[name]))
        facts = printers[name]["registers"]
        expect([x for x, _, _ in after] == list(facts) and len(before) == len(after),
               "llc definition list mismatch in " + name)
        for (x, op, ty), (y, actual, result) in zip(before, after, strict=True):
            expect(op == actual and ty.split() == result.split(), "llc definition mismatch for " + x)
            expect(required <= facts[y].keys(), "incomplete llc analysis of " + y)
            entry = register(function, x, facts[y].get("type"))
            entry.update(facts[y])
            if x != y:
                entry["printedRegister"] = y
        # Simplified MIR may omit the data layout needed to size pointer accesses.
        layout = canonical[name].get("target", {}).get("datalayout")
        if layout and not function.get("target", {}).get("datalayout"):
            function["target"] = dict(function.get("target", {}), datalayout=layout)
            for item in function["body"]:
                for memory in item.get("memory", []):
                    access_size(memory, layout)
    return canonical


def analyze(args):
    functions = {}
    for path in args.dumps:
        read_dump(path.read_text(), functions, pass_name=args.pass_name)
    expect(functions, "no machine functions")
    canonical = {}
    if args.llc:
        canonical = run_printers(args, functions)
    else:
        expect(not args.mtriple and not args.integer_only, "--mtriple and --integer-only require --llc")
    if args.function:
        name = function_name(args.function, "tracking") if args.function.startswith("@") else args.function
        expect(name in functions, "unknown function " + name)
        functions = {name: functions[name]}
    if args.pass_name:
        expect(all("pass" in f for f in functions.values()), "expected a named machine pass")
    snapshots = {name: [f, *f.pop("later", [])] for name, f in functions.items()}
    repeated = any(len(group) > 1 for group in snapshots.values())
    if repeated:
        expect(len(args.dumps) == 1 and not args.rewrite and
               not any(INTEGER.intersection(reg) or FLOAT.intersection(reg)
                       for f in functions.values() if f.get("pass", {}).get("id") not in PASS_FIELDS
                       for reg in f["registers"].values()),
               "ambiguous snapshots, select a single machine dump with --pass")
    for name, group in snapshots.items():
        for f in group:
            index_cfg(f, canonical.get(name))
    for function in (f for group in snapshots.values() for f in group):
        if "properties" in function:
            for x, entry in function["registers"].items():
                if INTEGER.intersection(entry) or FLOAT.intersection(entry):
                    expect(len(entry.get("definitions", [])) == 1, "unmatched printer register " + x)
        properties = function.get("properties", {})
        if isinstance(properties, dict):
            index_yaml(function, properties)
        else:
            index_preamble(function)
        index_debug(function, properties.get("debugValueSubstitutions", []) if isinstance(properties, dict) else [])
        for x, entry in function["registers"].items():
            if "KnownBits" in entry and "type" in entry:
                t = element(entry["type"])
                if re.fullmatch("[isf][0-9]+", t):
                    expect(len(entry["KnownBits"]) == int(t[1:]), "analysis width mismatch for " + x)
    if repeated:
        return dict(status="ANALYZED", snapshots=snapshots)
    if args.rewrite:
        expect(len(functions) == 1, "select one function with --function")
        return annotate(next(iter(functions.values())), args.rewrite.read_text())
    return dict(status="ANALYZED", functions=functions,
                assumptions="Imported value facts are conditional on the supplied LLVM analysis.")
