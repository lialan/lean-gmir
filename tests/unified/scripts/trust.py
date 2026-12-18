import re
import sys
from pathlib import Path

text = Path(sys.argv[1]).read_text()
found = re.findall(r"'UnifiedSmoke\.(\w+)' depends on axioms: \[([^\]]*)\]", text)
required = set("addZero dropPoison reverseFails reverseDefined saturate bitop permlane add_zero_generic fill".split())
for name, axioms in found:
    required.remove(name)
    expected = {'propext', 'Classical.choice', 'Quot.sound'}
    if name == 'bitop':
        expected.add('RjArith.Int.truthTable_xor3._native.bv_decide.ax_1_8')
    if {a.strip() for a in axioms.split(',')} != expected:
        raise SystemExit(f'unexpected trust boundary for {name}: {axioms}')
    print(name, 'compiler-dependent control' if name == 'bitop' else 'standard axioms only')
if required:
    raise SystemExit(f'missing axiom reports: {required}')
