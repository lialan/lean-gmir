"""Reproduce the frozen selection under fresh proofs, without promoting it."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
TOOL = ROOT / ".consumer/tools/gisel-rule-synth"
sys.path.insert(0, str(TOOL))
from girs import emit, known, smt, targets

db = json.loads((TOOL / "rules.json").read_text())
audit = []
checked = known.refresh(db, smt.Z3Backend(timeout_ms=60000), None, audit)
profiles = emit.load_profiles()
for name, p in profiles.items():
    frozen = known.pin(checked, p, targets.get(name))
    for key in ("order", "revisions"):
        if frozen["baseline"][key] != p["baseline"][key]:
            raise ValueError("historical selection changed")
td, inc, info = emit.emit(checked, profiles)
for name, data in [("td/GISynthCombines.td", td),
                   ("include/GISelEGraphSynth/GISynthGeneratedPredicates.inc", inc)]:
    if (ROOT / ".consumer" / name).read_text() != data:
        raise ValueError("historical generation changed: " + name)
if len(audit) != 1150 or info["records"] != 99:
    raise ValueError("unexpected baseline population")
(ROOT / ".build/ordinary.json").write_text(json.dumps(audit))
print(info)
