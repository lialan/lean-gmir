"""Read Lean's #print axioms output independently of the proof generator."""
import re

AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_RESULT = r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"


def _dependencies(text):
    return {name.strip() for name in text.split(",") if name.strip()}


def check_axioms(test, output, name):
    """Require the first result for this exact name, including a result with no dependencies."""
    found = re.search(rf"'{re.escape(name)}' {_RESULT}", output)
    test.assertTrue(found, name)
    test.assertLessEqual(_dependencies(found[1] or ""), AXIOMS, name)


def axiom_rows(output):
    """Keep output order and duplicates for callers that check the whole inventory."""
    rows = re.findall(rf"'([\w.']+)' {_RESULT}", output)
    return [(name, _dependencies(deps)) for name, deps in rows]
