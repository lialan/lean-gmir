"""Real integer Legalizer transformations (Phase 2.7, 27B14 and 27B18).

tests/gmir/fixtures/legalizer holds complete functions of the AMDGPU Legalizer tests of LLVM, byte for byte. Each
function has its input as MIR and the output of `llc -run-pass=legalizer` in its CHECK lines, which
`update_mir_test_checks.py` wrote. `read` turns both into bodies. It replaces the FileCheck names of the registers with
numbers and changes nothing else. The README of the directory gives the source and its limits.

A mutant changes one operand, one opcode or one literal of the recorded output.
"""
import re

import region_fixtures as fx
from flag_cases import OPEN, PROVED, REFUTED, VALID

DIRECTORY = fx.ROOT / "tests/gmir/fixtures/legalizer"
NAME = re.compile(r"\[\[(\w+)(:%\[0-9\]\+)?\]\]")


def read(file, name, prefix):
    """(input body, recorded output body) of one function."""
    text = (DIRECTORY / file).read_text()
    doc, = [d for d in re.split(r"^---\n", text, flags=re.M) if re.search(rf"^name: +{name}$", d, re.M)]
    body = doc.partition("body: |\n")[2].partition("\n...")[0]
    source = [s.strip() for s in body.splitlines() if s.strip() and not s.lstrip().startswith(";")]
    output, names = ["bb.0:"], {}

    def register(m):
        if m[2]:
            names[m[1]] = f"%{len(names)}"
        return names[m[1]]
    for line in re.findall(rf"^ *; {prefix}(?:-NEXT)?: (.*)$", body, re.M):
        if line != "{{  $}}":
            output.append(NAME.sub(register, line))
            assert "[[" not in output[-1] and "{{" not in output[-1], output[-1]
    assert len(output) > 2, (file, name, prefix)
    return source, output


# name: (file, function, FileCheck prefix, expected verdict, (old text, new text) of the mutant)
# A pair with VALID is correct, and the pipeline has no proof of it yet. The README of the directory gives the reasons.
CASES = {
    "add_s16": ("legalize-add.mir", "test_add_s16", "GFX6", PROVED, ("i32 65535", "i32 32767")),
    "add_s7": ("legalize-add.mir", "test_add_s7", "GFX6", PROVED, None),
    "add_s33": ("legalize-add.mir", "test_add_s33", "GFX6", VALID, None),
    # The carry of the low word enters the high word.
    "add_s96": ("legalize-add.mir", "test_add_s96", "GFX9", PROVED, ("G_UADDE %4, %7, %11", "G_UADDE %4, %7, %9")),
    "sub_s24": ("legalize-sub.mir", "test_sub_s24", "GFX6", PROVED, ("G_SUB %0, %1", "G_SUB %1, %0")),
    "sub_s96": ("legalize-sub.mir", "test_sub_s96", "GFX9", PROVED, ("G_USUBE %4, %7, %11", "G_USUBE %7, %4, %11")),
    # `register-alias`, no verdict: $vgpr2 is a part of the input $vgpr2_vgpr3. In merge_s64_s16x4 the input $vgpr1 is a
    # part of the output $vgpr1_vgpr2.
    "uadde_s64": ("legalize-uadde.mir", "test_uadde_s64", "CHECK", OPEN, None),
    "mul_s64": ("legalize-mul.mir", "test_mul_s64", "GFX6", VALID, ("G_ADD %10, %9", "G_ADD %10, %8")),
    "mul_s96": ("legalize-mul.mir", "test_mul_s96", "GFX6", VALID, ("G_ADD %27, %18", "G_ADD %27, %14")),
    "saddsat_s16": ("legalize-saddsat.mir", "saddsat_s16", "GFX6", VALID, None),
    "saddsat_s64": ("legalize-saddsat.mir", "saddsat_s64", "GFX6", VALID, ("G_XOR %13, %12", "G_AND %13, %12")),
    "merge_s32_s8x4": ("legalize-merge-values.mir", "test_merge_s32_s8_s8_s8_s8", "CHECK", PROVED, ("i32 24", "i32 23")),
    "merge_s64_s16x4": ("legalize-merge-values.mir", "test_merge_s64_s16_s16_s16_s16", "CHECK", OPEN, None),
    "merge_s96_s8x12": ("legalize-merge-values.mir", "test_merge_s96_s8_s8_s8_s8_s8_s8_s8_s8_s8_s8_s8_s8", "CHECK", PROVED,
                        ("G_OR %33, %36", "G_OR %33, %31")),
}


def build():
    out = {}
    for name, (file, function, prefix, expected, change) in CASES.items():
        source, output = read(file, function, prefix)
        out[name] = source, output, expected
        if change:
            old, new = change
            assert sum(s.count(old) for s in output) == 1, (name, old)
            out[name + "_mutant"] = source, [s.replace(old, new) for s in output], REFUTED
    return out


if __name__ == "__main__":
    for name, (source, output, _) in build().items():
        print(name, *source, "  ----", *output, sep="\n")
