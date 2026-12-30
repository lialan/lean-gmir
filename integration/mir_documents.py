"""Bind native MIR document ranges to original patch and replay coordinates."""
from dataclasses import dataclass

from worker import native_run


@dataclass
class MIRDocument:
    start: int | None
    name: str
    flags: dict
    rows: list
    body: list | None


def yaml_scalar(raw):
    return native_run("mir-text", "scalar", "", text=raw)["value"]


def mir_documents(rows):
    """Preserve the caller's line numbers, including None for deleted lines."""
    rows = list(rows)
    text = "\n".join(line for _, line in rows)
    documents = native_run("mir-text", "documents", "", text=text)["documents"]
    if rows:
        pos, line = rows[0]
        rows[0] = pos, line.removeprefix("\ufeff")
    for doc in documents:
        begin, end, body = doc["begin"], doc["end"], doc["body"]
        yield MIRDocument(rows[begin - 1][0] if begin else 0, doc["name"], doc["flags"],
                          rows[begin:end], None if body is None else [rows[i] for i in body])
