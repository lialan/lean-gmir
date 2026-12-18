"""Invoke inside a fresh systemd-run --user --scope for each measurement."""
import datetime, json, os, sys, time
from pathlib import Path

name, *cmd = sys.argv[1:]
scope = Path('/sys/fs/cgroup' + Path('/proc/self/cgroup').read_text().strip().split('::')[1])
if not scope.name.startswith('run-') or not scope.name.endswith('.scope'):
    raise RuntimeError('Run inside a fresh transient scope')
out = Path(name)
start = datetime.datetime.now().astimezone().isoformat()
t = time.monotonic()
with out.with_suffix('.log').open('w') as f:
    pid = os.fork()
    if not pid:
        os.dup2(f.fileno(), 1)
        os.dup2(f.fileno(), 2)
        os.execvp(cmd[0], cmd)
    _, status, usage = os.wait4(pid, 0)
elapsed = time.monotonic() - t
result = dict(start=start, cwd=os.getcwd(), argv=cmd, exit=os.waitstatus_to_exitcode(status),
              wall_s=elapsed, peak_rss_kib=usage.ru_maxrss, scope=scope.name,
              cpu_s=usage.ru_utime + usage.ru_stime, involuntary_switches=usage.ru_nivcsw,
              tree_peak_bytes=int((scope/'memory.peak').read_text()),
              threads=os.environ.get('LEAN_NUM_THREADS'))
out.with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n')
print(result)
sys.exit(result['exit'])
