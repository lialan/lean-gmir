"""Inventory the pure scalar DAG profile independently of any target or consumer."""
import hashlib
import re
import subprocess

from worker import HEADER, ROOT, require

TABLE = "llvm/include/llvm/Target/GenericOpcodes.td"
DEFS = "llvm/include/llvm/Support/TargetOpcodes.def"


def inventory(llvm=None):
    data = (ROOT / "mir-infra/support/opcodes.txt").read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "950f9a992255d2550934b01ce8034ae45ba31ec6de62ce0f68dde29efa1d6643",
            "changed generic opcode snapshot")
    names = data.decode().splitlines()
    if llvm:
        for path, pattern in [(TABLE, r"^def (G_\w+)\s*:"),
                              (DEFS, r"^HANDLE_TARGET_OPCODE\((G_\w+)\)")]:
            text = subprocess.check_output(["git","-C",llvm,"show",HEADER["llvm"]+":"+path],
                                           text=True)
            require(sorted(re.findall(pattern, text, re.M)) == names, "opcode drift in " + path)
    return names


if __name__ == "__main__":
    import sys
    sys.path.insert(0, str(ROOT / "tests"))
    from generic_cases import report
    report()
