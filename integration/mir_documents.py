"""Shared MIR mapping reader for snapshot extraction and strict replay."""
from dataclasses import dataclass, field
import re

from target import DOCUMENT, LITERAL, literal_indent
from worker import require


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
