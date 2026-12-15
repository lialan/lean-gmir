"""Extract scalar Boolean rewrites from expanded GlobalISel TableGen records."""

import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile


COMBINE = "llvm/Target/GlobalISel/Combine.td"
BITWISE = {"G_AND", "G_OR", "G_XOR"}


def records(llvm, revision=None):
    """Use a local working tree or the exact committed include tree for a PR."""
    with tempfile.TemporaryDirectory() as tmp:
        include = llvm.resolve() / "llvm/include"
        if revision:
            if not re.fullmatch("[0-9a-f]{40}", revision):
                raise ValueError("expected a full LLVM commit SHA")
            archive = subprocess.check_output(
                ["git", "-C", llvm, "archive", f"{revision}:llvm/include", "--", "*.td"],
                timeout=180)
            include = Path(tmp)
            with tarfile.open(fileobj=io.BytesIO(archive)) as files:
                if any(not (f.isfile() or f.isdir()) for f in files):
                    raise ValueError("unexpected non-file in LLVM archive")
                files.extractall(include, filter="data")
        source = f'include "llvm/Target/Target.td"\ninclude "{COMBINE}"\n'
        return json.loads(subprocess.check_output(
            ["llvm-tblgen", "--dump-json", "-I", include], cwd=tmp,
            input=source, text=True, timeout=180))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def identifier(name):
    require(isinstance(name, str) and re.fullmatch(r"[a-zA-Z_]\w*", name, re.ASCII),
            "expected a named register or rule")
    return name


def reference(value):
    require(isinstance(value, dict) and value.get("kind") == "def", "expected a definition")
    return value["def"]


def members(db, name):
    rule = db.get(identifier(name))
    require(rule, f"missing TableGen record {name}")
    if "GICombineRule" in rule["!superclasses"]:
        return [name]
    require("GICombineGroup" in rule["!superclasses"] and rule["Rules"],
            "expected a rule or nonempty combine group")
    names = [identifier(reference(r)) for r in rule["Rules"]]
    require(len(names) == len(set(names)), "duplicate group member")
    return names


def operator(node):
    require(isinstance(node, dict) and node.get("kind") == "dag", "expected a DAG")
    return reference(node["operator"])


def arguments(node, op):
    require(operator(node) == op, f"expected {op}")
    return node["args"]


def action(node, op):
    args = arguments(node, op)
    require(args and all(name is None for _, name in args), f"unsupported {op} pattern")
    return [value for value, _ in args]


def register(arg, typed=False):
    ty, name = arg
    require((not typed and ty is None) or reference(ty) == "i1", "expected scalar i1")
    return identifier(name)


def comparison(node, guards, root):
    dst, cc, left, right = arguments(node, "G_ICMP")
    require(register(dst, True) == root and cc[0] is None, "unexpected compare result or predicate")
    lhs, rhs = register(left, True), register(right, True)
    pred = identifier(cc[1])
    require(len({root, pred, lhs, rhs}) == 4, "ambiguous operand binding")
    require(len(guards) in (1, 2) and all(isinstance(g, str) for g in guards),
            "expected a predicate test and optional legality checks")
    match = re.fullmatch(
        rf"return \$\{{{pred}\}}\.getPredicate\(\) == CmpInst::ICMP_(EQ|NE|[SU][GL][ET]);",
        " ".join(guards[0].split()))
    require(match, "unsupported comparison guard")
    if len(guards) == 2:
        # Legalization can restrict when a rewrite fires. Prove the value
        # relation unconditionally and reject any other embedded C++.
        legal = r"Helper\.isLegalOrBeforeLegalizer\(\{TargetOpcode::G_(?:AND|OR|XOR), \{Ty\}\}\)"
        constant = r"Helper\.isConstantLegalOrBeforeLegalizer\(Ty\)"
        require(re.fullmatch(
            rf"LLT Ty = MRI\.getType\(\$\{{{root}\}}\.getReg\(\)\);\s*return {legal}"
            rf"(?:\s*&& (?:{constant}|{legal}))*;", " ".join(guards[1].split())),
            "unsupported legality guard")
    return lhs, rhs, match[1].lower()


def operand(arg, defined):
    value, name = arg
    if type(value) is int:
        require(name is None and value in (-1, 0, 1), "unsupported i1 literal")
        return f"i1 {value}"
    name = register(arg)
    require(name in defined, f"unbound operand ${name}")
    return f"%{name}"


def extract(rule):
    require("GICombineRule" in rule["!superclasses"] and not rule["Predicates"],
            "expected a rule without target predicates")
    (kind, name), = arguments(rule["Defs"], "defs")
    require(reference(kind) == "root", "expected a single root")
    root = identifier(name)
    node, *guards = action(rule["Action0"], "match")
    lhs, rhs, pred = comparison(node, guards, root)
    inputs = f"inputs %{lhs}:_(i1), %{rhs}:_(i1)\n"
    source = f"%{root}:_(i1) = G_ICMP intpred({pred}), %{lhs}, %{rhs}\nret %{root}\n"
    defined = {lhs, rhs}
    target = []
    for node in action(rule["Action1"], "apply"):
        op = operator(node)
        require(op in BITWISE, f"unsupported replacement {op}")
        dst, x, y = node["args"]
        dst = register(dst)
        require(dst not in defined and root not in defined, "redefinition or non-final root")
        target.append(f"%{dst}:_(i1) = {op} {operand(x, defined)}, {operand(y, defined)}\n")
        defined.add(dst)
    require(root in defined, "missing replacement root")
    return inputs, source, "".join(target) + f"ret %{root}\n"
