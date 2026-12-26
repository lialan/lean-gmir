"""Read the machine of a function from the LLVM IR that a YAML MIR file embeds.

Two functions are comparable only on one machine, so a wrong answer here is
unsound. This reader does not parse LLVM IR itself. The pinned `llvm-as` reads
the embedded module and the pinned `llvm-dis` prints it again. The printed text
has one form for each module: names and strings have decoded escapes, each
function attribute is in an attribute group, and each group lists its
attributes in one order. The description is read from that text only.

A module that the tools do not accept, a second different module, or a part
that the printed text does not show in its known form raises `Unknown`. The
caller then makes no function claim (`target-unknown`).
"""
from functools import lru_cache
import os
from pathlib import Path
import re
import subprocess
import tempfile

from worker import HEADER

PIN = HEADER["llvm"]
TOOLS = ("llvm-as", "llvm-dis")
# One token of a printed function header or attribute group. A printed string has no quote inside.
TOKEN = re.compile(r'\s+|[@%!]?"[^"]*"|[@%]?[-\w$.]+|#\d+|![-\w$.\\]+|[(){}\[\]<>,=*|:]|\.\.\.')
OPEN, CLOSE = ("(", "[", "{", "<"), (")", "]", "}", ">")
FIELDS = ("target-cpu", "target-features")
# Metadata nesting and size that a module flag may use. More gives `Unknown`.
DEPTH, SIZE = 32, 1 << 16


class Unknown(ValueError):
    """The machine of a function is not known."""


def tool_directory():
    """A directory with the pinned llvm-as and llvm-dis, and the VCSRevision.h of their build.

    GMIR_IR_TOOLS names it, else LLVM_BUILD_DIR, else the directory that
    integration/ir_tools.sh writes. A named directory that is not pinned is an error.
    """
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "lean-gmir/ir-tools" / PIN
    named = [os.environ.get(k) for k in ("GMIR_IR_TOOLS", "LLVM_BUILD_DIR") if os.environ.get(k)]
    for path in map(Path, named or [cache]):
        revision = path / "include/llvm/Support/VCSRevision.h"
        if revision.is_file() and PIN in revision.read_text(errors="replace") and all(
                (path / "bin" / t).is_file() for t in TOOLS):
            return path
        if named:
            raise Unknown(f"{path} has no llvm-as and llvm-dis of LLVM {PIN}")
    raise Unknown(f"no llvm-as and llvm-dis of LLVM {PIN}: run integration/ir_tools.sh")


YAML_START = re.compile(r"(?:[ \t\r\n]|#[^\r\n]*)*+---")


def yaml_breaks(text):
    """LLVM YAML recognizes CRLF, CR and LF, but no other line separators."""
    return text.replace("\r\n", "\n").replace("\r", "\n")


LITERAL = re.compile(r"\|(?:[+-]?[1-9]?|[1-9][+-])")
DOCUMENT = re.compile(r"(---|\.\.\.)(?:[ \t]+(" + LITERAL.pattern + r"))?(?:[ \t]+(?:#.*)?)?")


def literal_indent(header):
    digit = re.search(r"[1-9]", header)
    return int(digit[0]) if digit else None


def modules(text, *, indicators=False):
    """Read embedded literal blocks. Only PR extraction opts into YAML indicators."""
    found, lines, k = [], yaml_breaks(text.removeprefix("\ufeff")).split("\n"), 0
    while k < len(lines):
        line = lines[k]
        k += 1
        if not re.match(r"---[ \t]+[|>]", line):
            continue
        marker = DOCUMENT.fullmatch(line)
        if not marker or not marker[2] or (not indicators and marker[2] != "|"):
            raise Unknown("YAML block form " + line[:20])
        body = []
        while k < len(lines) and not re.match(r"(---|\.\.\.)([ \t]|$)", lines[k]):
            body.append(lines[k])
            k += 1
        filled = [x for x in body if x.strip()]
        indent = re.match(r" *", filled[0])[0] if filled else ""
        explicit = literal_indent(marker[2])
        if explicit:
            indent = " " * explicit
        if not filled or not indent or any(not x.startswith(indent) or "\t" in x[:len(x) - len(x.lstrip())]
                                            for x in filled):
            raise Unknown("indentation of the embedded IR")
        ir = "\n".join(x[len(indent):] for x in body) + "\n"
        if "-" in marker[2]:
            ir = ir.rstrip("\n")
        elif indicators and "+" not in marker[2]:
            ir = ir.rstrip("\n") + "\n"
        found.append(ir)
    return found


@lru_cache(maxsize=64)
def canonical(ir):
    """The module text that the pinned llvm-dis prints for the module that the pinned llvm-as reads."""
    tools = tool_directory() / "bin"
    with tempfile.TemporaryDirectory(prefix="gmir-ir-") as tmp:
        source, code = Path(tmp) / "in.ll", Path(tmp) / "in.bc"
        source.write_text(ir)
        for argv in ([tools / "llvm-as", source, "-o", code], [tools / "llvm-dis", code, "-o", Path(tmp) / "out.ll"]):
            run = subprocess.run(argv, capture_output=True, text=True, timeout=120)
            if run.returncode:
                lines = [x.replace(str(argv[0]) + ": ", "").replace(str(source), "IR")
                         for x in run.stderr.splitlines() if x.strip()] or ["exit %d" % run.returncode]
                raise Unknown(f"{Path(argv[0]).name}: {'; '.join(lines[:2])[:240]}")
        return (Path(tmp) / "out.ll").read_text()


def tokens(text):
    found, at = [], 0
    while at < len(text):
        m = TOKEN.match(text, at)
        if not m:
            raise Unknown("printed form " + text[at:at + 40])
        if not m[0].isspace():
            found.append(m[0])
        at = m.end()
    return found


def unescape(text):
    """LLLexer consumes doubled backslashes and hex escapes in one pass."""
    return re.sub(r"\\(\\|[0-9A-Fa-f]{2})", lambda m: "\\" if m[1] == "\\" else chr(int(m[1], 16)), text)


def string(token):
    return unescape(token[token.index('"') + 1:-1])


def name_of(token):
    return string(token) if token[1:2] == '"' else unescape(token[1:])


class Module:
    """The parts of one printed module that select the machine."""

    def __init__(self, text):
        self.triple = self.layout = None
        self.groups, self.nodes, self.named, self.functions, headers = {}, {}, {}, {}, []
        for line in text.split("\n"):
            if m := re.fullmatch(r'target (triple|datalayout) = ("[^"]*")', line):
                key = "triple" if m[1] == "triple" else "layout"
                if getattr(self, key) is not None:
                    raise Unknown("two values of target " + m[1])
                setattr(self, key, string(m[2]))
            elif m := re.fullmatch(r"attributes #(\d+) = \{ (.*) \}", line):
                self.add(self.groups, m[1], m[2])
            elif m := re.fullmatch(r"!(\d+) = (.*)", line):
                self.add(self.nodes, m[1], m[2])
            elif m := re.fullmatch(r"!([-\w$.\\]+) = !\{(.*)\}", line):
                self.add(self.named, unescape(m[1]), m[2])
            elif line.startswith("define "):
                if not line.endswith(" {"):
                    raise Unknown("function header " + line[:40])
                headers.append(line[len("define "):-2])
            elif line.startswith(("target ", "attributes ", "!")):
                raise Unknown("module line " + line[:40])
        for header in headers:  # The attribute groups follow the functions.
            self.header(header)
        self.flags = sorted(self.expand(x) for x in self.refs(self.named.get("llvm.module.flags", "")))

    @staticmethod
    def add(table, key, value):
        if key in table:
            raise Unknown("two definitions of " + key)
        table[key] = value

    @staticmethod
    def refs(text):
        found = [x.strip() for x in text.split(",")] if text.strip() else []
        if not all(re.fullmatch(r"!\d+", x) for x in found):
            raise Unknown("named metadata " + text[:40])
        return found

    def expand(self, ref, depth=0, size=None):
        """The text of a metadata node, with each node that it names written in place."""
        size = size if size is not None else [0]
        if depth > DEPTH or ref[1:] not in self.nodes:
            raise Unknown("metadata node " + ref)
        parts = re.split(r'("[^"]*")', self.nodes[ref[1:]])
        out = "".join(p if k % 2 else re.sub(r"(?<![\w.$\\])!\d+\b", lambda m: "(" + self.expand(m[0], depth + 1, size) + ")", p)
                      for k, p in enumerate(parts))
        size[0] += len(out)
        if size[0] > SIZE:
            raise Unknown("metadata size")
        return out

    def header(self, text):
        """The machine part of one function header: each part except the names and the debug location.

        `#N` becomes the attribute set of group N, and `!N` the text of node N.
        """
        words = tokens(text)
        at = next((k for k, w in enumerate(words) if w[0] == "@"), None)
        if at is None or words[at + 1:at + 2] != ["("]:
            raise Unknown("function header " + text[:40])
        name, depth, k, out = name_of(words[at]), 0, at + 1, [*words[:at], "@"]
        while True:
            if k == len(words):
                raise Unknown("parameter list of " + name)
            w = words[k]
            depth += (w in OPEN) - (w in CLOSE)
            # The last word of a parameter is its name.
            out.append("%" if depth == 1 and w[0] == "%" and words[k + 1:k + 2] in ([","], [")"]) else w)
            k += 1
            if depth == 0:
                break
        attributes = {}
        while k < len(words):
            w = words[k]
            if w == "!dbg":
                k += 2
                continue
            if w[0] == "#":
                if w[1:] not in self.groups:
                    raise Unknown("attribute group " + w)
                group = tokens(self.groups[w[1:]])
                self.strings(group, attributes)  # The printed form has each function attribute in a group.
                out += ["{", *group, "}"]
            elif re.fullmatch(r"!\d+", w):
                out.append("(" + self.expand(w) + ")")
            else:
                out.append(w)
            k += 1
        self.add(self.functions, name, dict(header=" ".join(out), attributes=attributes))

    @staticmethod
    def strings(words, found):
        """The target string attributes `"key"="value"` of an attribute set, outside each bracket."""
        depth = 0
        for k, w in enumerate(words):
            depth += (w in OPEN) - (w in CLOSE)
            if w[0] == '"' and depth == 0 and string(w) in FIELDS:
                value = string(words[k + 2]) if words[k + 1:k + 2] == ["="] and words[k + 2][0] == '"' else ""
                if found.setdefault(string(w), value) != value:
                    raise Unknown("two values of " + string(w))


@lru_cache(maxsize=16)
def describe(text):
    """The machine description of each IR function of a YAML MIR text.

    Returns dict(triple, layout, moduleFlags, functions), where each function
    has `header`, its printed header with the attribute sets and metadata in
    place, and `attributes`, its target CPU and features. Raises `Unknown`.
    """
    found = set(modules(text))
    if len(found) != 1:
        raise Unknown("no embedded IR module" if not found else "two different IR modules")
    module = Module(canonical(found.pop()))
    return dict(triple=module.triple or "", layout=module.layout or "", moduleFlags=module.flags,
                functions=module.functions)


def subtargets(text):
    """Per-function CPU and feature attributes, for reports. A text without a description gives none."""
    try:
        return {name: f["attributes"] for name, f in describe(text)["functions"].items()}
    except Unknown:
        return {}


# Both machine summaries in ComparisonContract/v3 bind the ABI.
# Keep the little-endian spelling for existing captures.
COPY_ABI = {True: "abstract-physical-copies", False: "abstract-physical-copies-big-endian"}


def byte_order(layout):
    """True for little endian. A layout without exactly one `e` or `E` part gives None.

    llvm-as can add parts to an old layout (UpgradeDataLayoutString), so the order part need not come first.
    """
    found = [x for x in (layout or "").split("-") if x in ("e", "E")]
    return {"e": True, "E": False}[found.pop()] if len(found) == 1 else None


def same_target(texts, reports):
    """True if two snapshots have one triple and one data layout.

    The fields as written decide if they are equal. Otherwise the module text of the pinned tools
    decides, because the same module can have another spelling. Then the reports get its fields.
    """
    if len({(r["triple"], r["layout"]) for r in reports}) == 1:
        for report in reports:
            report["littleEndian"] = byte_order(report["layout"])
        return True
    try:
        fields = [dict(triple=d["triple"], layout=d["layout"]) for d in map(describe, texts)]
    except Unknown:
        return False
    if fields[0] != fields[1]:
        return False
    for report, found in zip(reports, fields, strict=True):
        report.update(found, littleEndian=byte_order(found["layout"]))
    return True


def target_fields(text, *, indicators=False):
    """Read the last decoded value of each target field in the IR module header."""
    # A document marker inside an IR string or comment does not start MIR.
    text = text.removeprefix("\ufeff")
    if YAML_START.match(text):
        embedded = set(modules(text, indicators=indicators))
        if len(embedded) > 1:
            raise Unknown("two different IR modules")
        text = next(iter(embedded), "")
    # LLParser reads consecutive target and source_filename assignments.
    # Comments and whitespace separate tokens, not declarations.
    # LLLexer::SkipCComment consumes the character after each star, even another star.
    gap = r'(?:[ \t\r\n\0]|;[^\r\n]*|/\*(?:[^*]|\*[^/])*+\*/)*+'
    declaration = re.compile(rf'{gap}(?:target\b{gap}(triple|datalayout)|source_filename){gap}={gap}"([^"]*)"', re.S)
    fields, pos = {}, 0
    while m := declaration.match(text, pos):
        if m[1]:
            fields[m[1]] = unescape(m[2])
        pos = m.end()
    return dict(triple=fields.get("triple", ""), layout=fields.get("datalayout", ""))
