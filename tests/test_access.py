"""Exercise interleaved output from strace -f."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from access import executables
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


class Access(unittest.TestCase):
    @real_library_check
    def test_interleaved_executions(self):
        lines = [
            '10 execve("/tmp/leanchecker", ["leanchecker"], 0x0 <unfinished ...>\n',
            '11 execve("/tmp/gmir", ["gmir"], 0x0 <unfinished ...>\n',
            '12 execve("/bin/lake", ["lake", "env", "gmir"], 0x0) = 0\n',
            '11 <... execve resumed>) = -1 ENOENT (No such file or directory)\n',
            '10 <... execve resumed>) = 0\n',
        ]
        self.assertEqual(executables(lines), {"leanchecker", "lake"})
        self.assertEqual(executables(lines[:-1]), {"lake"})

    def test_forbidden_access(self):
        for line in ['openat(AT_FDCWD, "/lib/libz3.so.4", O_RDONLY) = -1 ENOENT',
                     'execve("/usr/bin/z3", ["z3"], 0x0 <unfinished ...>',
                     'connect(5, {sa_family=AF_INET6}, 28) = -1 ENETUNREACH']:
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, "unexpected"):
                executables(["123 " + line])
