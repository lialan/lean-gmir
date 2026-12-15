#!/usr/bin/env bash
# Optional legacy consumer tests, kept outside the Lean runner.
set -euo pipefail
cd "$(dirname "$0")/.."
bash integration/setup.sh --check
export PYTHONDONTWRITEBYTECODE=1 GIRS_DIFFERENTIAL=1
tool=.consumer/tools/gisel-rule-synth
bash integration/extract.sh
python3 -m unittest discover -s tests
python3 "$tool/gi-rule-synth.py" recheck --timeout-ms 60000
python3 integration/baseline.py
python3 integration/fact_oracle.py
python3 integration/fold_oracle.py
for db in rules candidates; do
  python3 "$tool/gi-rule-synth.py" joint-recheck --rules "$tool/joint/$db.json" > ".build/$db.recheck.json"
done
python3 "$tool/gi-rule-synth.py" joint-emit --rules "$tool/joint/rules.json" --check
python3 integration/historical.py > .build/historical.jsonl
python3 integration/freeze.py
python3 integration/paired.py
