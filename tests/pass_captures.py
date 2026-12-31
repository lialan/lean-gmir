"""Read the saved compiler output of the GlobalISel passes: tests/data/pass-captures.json.xz and the archive corpus5.tar.xz."""
import json
import lzma
from pathlib import Path
import re

TESTS = Path(__file__).resolve().parent
CAPTURES = TESTS / "data/pass-captures.json.xz"
HISTORY = TESTS / "gmir/fixtures/corpus5.tar.xz"
SIDES = ("before", "after")


def records():
    """One record for each source file and pass, with the text of the two sides."""
    return json.loads(lzma.decompress(CAPTURES.read_bytes()))["records"]


def functions(text):
    """The part of a MIR file before the first function, and the document of each function."""
    parts = re.split(r"(?m)^(?=---$)", text)
    named = [(m[1], p) for p in parts if (m := re.search(r"(?m)^name:\s+(\S+)", p))]
    head = "".join(p for p in parts if not re.search(r"(?m)^name:\s", p))
    if len(dict(named)) != len(named):
        raise ValueError("a function name occurs two times")
    return head, dict(named)


def split(text):
    """Each function as a complete MIR file."""
    header, docs = functions(text)
    return {name: header + doc for name, doc in docs.items()}
