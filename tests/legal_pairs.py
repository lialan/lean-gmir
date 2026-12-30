"""The MIR text that the production tests of package B (Phase 2.7) give to the product. MachineVerifier must accept each file.

The case tables have a short form (legal_mir.py). `text` writes a snapshot from before the legalizer, so an operation on 4 or 8
bits is legal there. The function and its entry block declare each physical register that the function reads, one time each.
`declare` does the same for the text of another writer. `Verified` runs MachineVerifier on the files that the product read. A test
class puts it before `test_flags.Pairs`.
"""
import re
import unittest

import legal_mir
import region_fixtures as fx
from slots import each

STAGE = re.compile(r"^legalized: +true$", re.M)
SSA = "isSSA:           true\n"
TRACKED = "tracksRegLiveness: true\n"
LISTED = re.compile(r"^liveins:.*\n(?:  - \{.*\}\n)*", re.M)


def declare(text):
    """The snapshot with the live-in registers of each function, as after instruction selection of the arguments.

    A list that the writer made (`float_cases.declared`) is replaced."""
    head, *parts = re.split(r"(?m)^(?=---\nname:)", STAGE.sub("legalized:       false", text))
    out = [head]
    for part in parts:
        top, mark, body = part.partition("body:             |\n")
        top = LISTED.sub("", top)
        assert mark and SSA in top and "\nliveins:" not in top, "another form of a function"
        rows = body.splitlines()
        used = fx.read_first([s.strip() for s in rows if s.strip() != "..."])
        end = next((k for k, s in enumerate(rows) if k and s.startswith("  bb.")), len(rows))
        entry = [s for s in rows[1:end] if not s.strip().startswith("liveins:")]
        if used:
            entry.insert(int(entry[0].strip().startswith("successors:")), "    liveins: " + ", ".join(used))
        listed = "liveins:\n" + "".join(f"  - {{ reg: '{r}' }}\n" for r in used) if used else "liveins:         []\n"
        top = top.replace(SSA, SSA + TRACKED * (TRACKED not in top) + listed)
        out.append(top + mark + "\n".join([rows[0], *entry, *rows[end:]]) + "\n")
    return "".join(out)


def text(functions, full=True):
    """The snapshot of a case table: name -> the lines or the text of one side. Without `full` a narrow COPY stays."""
    rows = {n: x.splitlines() if isinstance(x, str) else x for n, x in functions.items()}
    change = legal_mir.valid if full else list
    return declare(fx.module({n: change([s.strip() for s in x if s.strip()]) for n, x in rows.items()}))


def faults(source):
    """Each function of a MIR file that is not in the form of `declare`. MachineVerifier does not need the list of the function."""
    out = []
    for part in re.split(r"(?m)^(?=---\nname:)", source)[1:]:
        name = re.search(r"^name: +(\S+)$", part, re.M)[1]
        top, _, body = part.partition("\nbody:")
        entry = re.split(r"(?m)^  bb\.", body)[1]
        listed = re.findall(r"^  - \{ reg: '(\$\w+)' \}$", top, re.M)
        blocks = [x.split(", ") for x in re.findall(r"^ +liveins: (.*)$", entry, re.M)]
        read = fx.read_first(body.splitlines()[1:])
        if len(re.findall(r"^liveins:", top, re.M)) != 1 or sorted(listed) != sorted(read) or blocks != [listed] * bool(listed):
            out.append(f"{name}: reads {read}, the function declares {listed} and the entry block {blocks}")
        if STAGE.search(top) or TRACKED.strip() not in top:
            out.append(f"{name}: the snapshot is not from before the legalizer, or it has no liveness")
    return out


def rejected(source):
    """What MachineVerifier and `faults` say about a MIR file. An empty list is good."""
    said = legal_mir.errors(fx.LLC, source)
    return [said] * (said is not None) + faults(source)


class Verified:
    """The files FILES in `self.root`, with `before` and `after` for the side, are the inputs of the product."""
    MODULE = staticmethod(text)
    FILES = "*/{}.mir"
    ILLEGAL = ()

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_machine_verifier_accepts_each_input(self):
        self.assertEqual(legal_mir.unnoticed(fx.LLC), [])
        for side in ("before", "after"):
            files = sorted(self.root.glob(self.FILES.format(side)))
            texts = [p.read_text() for p in files]
            names = [n for x in texts for n in re.findall(r"^name: +(\S+)$", x, re.M)]
            self.assertEqual(sorted(names), sorted(set(self.cases) - set(self.ILLEGAL)))
            for path, said in zip(files, each(rejected, texts), strict=True):
                with self.subTest(str(path.relative_to(self.root))):
                    self.assertEqual(said, [])
