"""Certify the actual finite products used by semantic comparison tests."""
from functools import cache
import subprocess


def complete(widths, poison):
    return tuple(tuple(None if x == 1 << w else x for x, w in zip(row, widths, strict=True))
                 for row in finite(tuple((1 << w) + int(poison) for w in widths)))


@cache
def finite(sizes):
    # Encode poison as the last digit. Emit exactly the rows returned below.
    rows = [()]
    variables, indices = [], []
    for k, size in enumerate(sizes):
        rows = [(*row, i) for row in rows for i in range(size)]
        variables.append(f"(x{k} : Fin {size})")
        indices.append(f"x{k}.val")
    if variables:
        source = f"""set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
example : ∀ {' '.join(variables)}, [{', '.join(indices)}] ∈ ({[list(row) for row in rows]} : List (List Nat)) := by
  decide +kernel
"""
        subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True, check=True)
    return tuple(rows)
