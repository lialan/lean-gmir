"""Time one benchmark command and keep the same numeric sidecar on macOS and Linux."""
from pathlib import Path
import resource
import subprocess
import sys
import time


def prefix(output, fields):
    if sys.platform == "darwin":
        # macOS /usr/bin/time has neither GNU format strings nor quiet mode.
        return [sys.executable, "-IS", str(Path(__file__).resolve()), str(output), fields]
    return ["/usr/bin/time", "-q", "-f", fields, "-o", str(output)]


def measure(output, fields, argv):
    # This process runs just one command. Counting children in the concurrent
    # test runner itself would include other jobs finishing at the same time.
    start = time.monotonic()
    result = subprocess.run(argv)
    elapsed = time.monotonic() - start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    peak = usage.ru_maxrss // 1024 if sys.platform == "darwin" else usage.ru_maxrss
    values = {"%e": f"{elapsed:.2f}", "%U": f"{usage.ru_utime:.2f}", "%S": f"{usage.ru_stime:.2f}", "%M": str(peak)}
    Path(output).write_text(" ".join(values[key] for key in fields.split()) + "\n")
    return result.returncode if result.returncode >= 0 else 128 - result.returncode


if __name__ == "__main__":
    sys.exit(measure(sys.argv[1], sys.argv[2], sys.argv[3:]))
