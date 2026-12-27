"""Time one benchmark command and keep the same sidecar formats on macOS and Linux."""
import json
from pathlib import Path
import resource
import subprocess
import sys
import time


def prefix(output, fields):
    if fields == "json" or sys.platform == "darwin":
        # macOS /usr/bin/time has neither GNU format strings nor quiet mode.
        return [sys.executable, "-IS", str(Path(__file__).resolve()), str(output), fields]
    return ["/usr/bin/time", "-q", "-f", fields, "-o", str(output)]


def peak_bytes(maxrss):
    """Darwin reports ru_maxrss in bytes, Linux reports KiB."""
    return maxrss if sys.platform == "darwin" else maxrss * 1024


def peak_kib(maxrss):
    return peak_bytes(maxrss) // 1024


def measure(output, fields, argv):
    # This process runs just one command. Counting children in the concurrent
    # test runner itself would include other jobs finishing at the same time.
    start = time.monotonic()
    result = subprocess.run(argv)
    elapsed = time.monotonic() - start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    peak = peak_kib(usage.ru_maxrss)
    if fields == "json":
        data = json.dumps(dict(seconds=round(elapsed, 2), cpu=round(usage.ru_utime + usage.ru_stime, 2),
                               peakKB=peak, code=result.returncode))
    else:
        values = {"%e": f"{elapsed:.2f}", "%U": f"{usage.ru_utime:.2f}", "%S": f"{usage.ru_stime:.2f}", "%M": str(peak)}
        data = " ".join(values[key] for key in fields.split()) + "\n"
    Path(output).write_text(data)
    return result.returncode if result.returncode >= 0 else 128 - result.returncode


if __name__ == "__main__":
    sys.exit(measure(sys.argv[1], sys.argv[2], sys.argv[3:]))
