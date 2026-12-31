"""Read the capture build's LLVM revision and check independent declarations."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]


def revision():
    script = (ROOT / "mir-infra/build.sh").read_text()
    pins = re.findall(r"^[ \t]*pin=(.*)$", script, re.M)
    if len(pins) != 1 or not re.fullmatch("[0-9a-f]{40}", pins[0]):
        raise SystemExit("expected one 40-digit LLVM revision in mir-infra/build.sh")
    return pins[0]


def check(pin):
    def expect(path, pattern):
        if re.findall(pattern, (ROOT / path).read_text(), re.M) != [pin]:
            raise SystemExit(f"{path}: expected LLVM revision {pin} for {pattern}")

    expect("GMIR/Worker.lean", r'^def pin := "([^"]+)"$')
    expect("mir-infra/gmir/LLVMPin.h", r'"([0-9a-f]{40})"')
    ci = ".github/workflows/ci.yml"
    expect(ci, r"name: pin, key: \w+, revision: (\w+),")
    expect(ci, r"^ +revisions=\((\w+)\)$")
    expect(".github/actions/prepare/action.yml", r"key: llvm-pin-(\w+)-")
    for workflow in (ci, ".github/workflows/release.yml"):
        expect(workflow, r"^ +LLVM_PIN: (\w+)$")
        expect(workflow, r"^ +key: native-llvm-(\w+)-")

    # Keep the tests' own expectations independent of the build.
    for script in ("capture", "mir-files", "standalone"):
        expect(f"mir-infra/tests/{script}.sh", r"^ *pin=(\w+)$")
    expect("mir-infra/tests/ir-facts.py", r'modelPin="(\w+)"')
    expect("tests/test_worker.py", r'llvm="(\w+)"')
    for module in ("gfx1250/capture", "region_fixtures", "test_smin3", "test_store_packing", "vector_passes"):
        expect(f"tests/{module}.py", r'^PIN = "(\w+)"$')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    pin = revision()
    if parser.parse_args().check:
        check(pin)
    print(pin)
