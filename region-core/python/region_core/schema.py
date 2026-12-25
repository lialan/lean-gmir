"""Closed, versioned document schemas.

A schema file describes one protocol in region-core/schema. Objects reject
unknown keys. Each message names the path of the offending field.
"""
from functools import cache
import json
from pathlib import Path

from . import profiles
from .canon import RegionError

ROOT = Path(__file__).resolve().parents[2] / "schema"
SCALARS = {"str": (str,), "int": (int,), "bool": (bool,), "null": (type(None),)}


class SchemaError(RegionError):
    pass


def fail(path, message):
    raise SchemaError(f"{path or 'document'}: {message}")


def build(kind, defs):
    """Compile a type description to a checker taking a value and its path."""
    if isinstance(kind, str):
        if kind == "any":
            return lambda v, p: None
        if kind not in SCALARS:
            # A definition can come later in the file, so look it up on use.
            return lambda v, p: defs[kind](v, p)
        types = SCALARS[kind]

        def scalar(v, p):
            if type(v) not in types:
                fail(p, "expected " + kind)
        return scalar
    (tag, arg), = ((k, v) for k, v in kind.items() if k != "optional")
    if tag == "enum":
        def enum(v, p):
            if v not in arg:
                fail(p, f"unexpected value {v!r}")
        return enum
    if tag == "list":
        item = build(arg, defs)

        def array(v, p):
            if type(v) is not list:
                fail(p, "expected a list")
            for i, x in enumerate(v):
                item(x, f"{p}[{i}]")
        return array
    if tag == "map":
        item = build(arg, defs)

        def mapping(v, p):
            if type(v) is not dict:
                fail(p, "expected an object")
            for k, x in v.items():
                item(x, f"{p}.{k}")
        return mapping
    if tag == "nullable":
        item = build(arg, defs)
        return lambda v, p: None if v is None else item(v, p)
    if tag == "object":
        required = {k: build(t, defs) for k, t in arg.items()}
        optional = {k: build(t, defs) for k, t in kind.get("optional", {}).items()}
        fields = required | optional

        def record(v, p):
            if type(v) is not dict:
                fail(p, "expected an object")
            for k in required:
                if k not in v:
                    fail(f"{p}.{k}" if p else k, "missing field")
            for k, x in v.items():
                if k not in fields:
                    fail(f"{p}.{k}" if p else k, "unknown field")
                fields[k](x, f"{p}.{k}" if p else k)
        return record
    raise ValueError("bad schema type " + tag)


@cache
def load(name):
    spec = json.loads((ROOT / (name.replace("/", ".") + ".json")).read_text())
    defs = {}
    for key, kind in spec.get("defs", {}).items():
        defs[key] = build(kind, defs)
    body = dict(spec["body"])
    body["object"] = dict(body["object"], schema="str", revision="int")
    return spec["revision"], build(body, defs)


def names():
    return sorted(p.stem.replace(".", "/") for p in ROOT.glob("*.v*.json"))


def check(doc, name):
    """Accept one listed (schema, revision) pair with a complete closed body."""
    if type(doc) is not dict:
        fail("", "expected an object")
    if name == "ComparisonContract/v3" and doc.get("schema") == "ComparisonContract/v2":
        fail("schema", "ComparisonContract/v2 evidence is obsolete, regenerate from the original MIR for ComparisonContract/v3")
    if doc.get("schema") != name:
        fail("schema", f"expected {name}, found {doc.get('schema')!r}")
    revision, body = load(name)
    if doc.get("revision") != revision:
        fail("revision", f"expected {revision}, found {doc.get('revision')!r}")
    body(doc, "")
    if name in ("ComparisonContract/v2", "ComparisonContract/v3"):
        profiles.check(doc)
    return doc


def stamp(name, **fields):
    return dict(schema=name, revision=load(name)[0], **fields)
