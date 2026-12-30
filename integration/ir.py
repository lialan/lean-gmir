"""Translate a small, checked subset of LLVM IR to reference GMIR."""
import json
import re

from mir import REGISTER, Unsupported
from ir_layout import check, check_p0_layout as check_p0_layout
from target import CLOSE, OPEN, name_of, yaml_breaks
from worker import native_run, require

# Index the original source, including its line numbers and FileCheck comments.
# The compiler remains responsible for validating the IR. Keep strings and
# comments opaque so braces and attribute references in them have no effect.
TOKEN = re.compile(r';[^\n]*|/\*(?:[^*]|\*[^/])*+\*/|[@%!]?"[^"]*"|'
                   r'[@%!]?[\w.$-]+|#\d+|/\*|\S')


def source_tokens(text):
    line, pos = 1, 0
    for match in TOKEN.finditer(text):
        line += text.count("\n", pos, match.start())
        pos = match.start()
        word = match[0]
        require(word not in ('"', '/*'), "incomplete IR string or comment")
        if not word.startswith((";", "/*")):
            yield word, line, pos


def header(tokens, start, *, decode=name_of, extended=False):
    """Read through the opening body brace, balancing aggregate types and arguments."""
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
                name = decode(word)
                require(name, "empty IR function name")
                continue
            if name is not None and not arguments:
                require(word == "(", "invalid IR function header")
                arguments = True
            elif arguments:
                # Live selection can skip complete aggregate operands. The
                # reference decoder rejects these unsupported header forms.
                if operands:
                    operands -= 1
                elif word == "{":
                    return name, refs, signature
                elif word in ("prefix", "prologue", "!"):
                    require(extended, "ambiguous IR function header")
                    operands = 1 if word == "!" else 2  # metadata tuple or type + constant
                elif word.startswith("#"):
                    refs.append((pos, word))
        if word in OPEN:
            stack.append(CLOSE[OPEN.index(word)])
        elif word in CLOSE:
            require(stack and stack.pop() == word, "unbalanced IR function header")
    raise ValueError("incomplete IR function header")


def definitions(text):
    """Bind complete source definitions to the same names as PR selection."""
    try:
        return dict(native_run("ir-info", "definitions", text=yaml_breaks(text))["definitions"])
    except ValueError as exc:
        raise Unsupported(str(exc)) from exc


def fold_insert_extract(lines):
    """Recognize a scalar splat seed built by inserting and reading lane zero."""
    if not any("G_IMPLICIT_DEF" in line for line in lines):
        return lines
    # The undef vector must have no other uses. The inserted lane is always
    # in bounds for a positive vscale and the extract reads only that lane.
    text = "\n".join(lines)
    counts = re.findall(REGISTER, text)
    pattern = (rf"^({REGISTER}):_\((<vscale x [1-9]\d* x i64>)\) = G_IMPLICIT_DEF\n"
               rf"({REGISTER}):_\(i64\) = G_CONSTANT i64 (-?\d+)\n"
               rf"({REGISTER}):_\(i64\) = G_CONSTANT i64 0\n"
               rf"({REGISTER}):_\(\2\) = G_INSERT_VECTOR_ELT \1, \3\(i64\), \5\(i64\)\n"
               rf"({REGISTER}):_\(i64\) = G_EXTRACT_VECTOR_ELT \6\(\2\), \5\(i64\)$")

    def replace(m):
        check(all(counts.count(m[i]) == n for i,n in [(1,2), (3,2), (5,3), (6,2)]),
              "shared insert/extract seed")
        return f"{m[7]}:_(i64) = G_CONSTANT i64 {m[4]}"

    return re.sub(pattern, replace, text, flags=re.M).splitlines()


def reference(definition, signature, target):
    check(definition, "unsupported definition or attributes")
    boundary, live, outputs = signature
    request = dict(definition=definition, triple=target["triple"], layout=target["layout"],
                   boundary=boundary, live=live, outputs=outputs)
    try:
        return native_run("ir-info", "reference", text=json.dumps(request))["reference"]
    except ValueError as exc:
        raise Unsupported(str(exc)) from exc
