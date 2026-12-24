#!/usr/bin/env python3
"""`gmir verify` with the mode that `gmir verify --pr` uses: the forward claim, and a certificate for both directions.

    cd CHECKOUT && python3 -B -S TESTS/reverse_requests.py FILE.. --output DIR

The command line of the product has this mode only for pull requests, which have no stable name. So `verdicts.py` runs a
request with `--reverse-diagnostics` through this program. It calls the functions of the checkout in the working directory.
"""
import argparse
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(namespace=argparse.Namespace(command="verify", equiv=False, explain=False))
    sys.path.insert(0, str(Path.cwd() / "integration"))
    import regions
    import verify

    class Batch(regions.Batch):
        def __init__(self, *a, **kw):
            super().__init__(*a, **kw, reverse_diagnostics=True)

        def local(self, text, name, source, put):
            # As in integration/live_pr.py: the claim is the forward one, and the other direction is a diagnosis.
            def forward(row):
                own = row.get("forward", row)
                put(dict(row, status=own["status"], reason=own.get("reason")))
            super().local(text, name, source, forward)
    regions.Batch = Batch
    print(json.dumps(verify.run_verification(args)))


if __name__ == "__main__":
    main()
