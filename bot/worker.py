"""Placeholder for a verifier. Accept one pinned request and emit one JSON result."""

import json
import sys


def verify(request):
    return {"status": "UNSUPPORTED"}


if __name__ == "__main__":
    json.dump(verify(json.load(sys.stdin)), sys.stdout)
