# Install lean-gmir

You need Git, [elan](https://github.com/leanprover/elan#installation) and
Python 3.13 as `python3`. Elan downloads the pinned Lean toolchain on first
use. Standalone rewrites run without an LLVM build.

```sh
git clone --depth 1 --branch main https://github.com/lialan/lean-gmir.git
cd lean-gmir
lake build
export PATH="$PWD/.lake/build/bin:$PATH"
```

Run `gmir verify --help` to check the installation. Keep using the same
shell so that `gmir` stays on your path.

## Live LLVM PRs

Authenticate the GitHub CLI and run `gmir verify --pr <number>`.
The [live verifier](reference.md#live-llvm-prs) fetches LLVM from GitHub
and checks the full patch against current main in a separate bare Git
repository. The first fetch can take several minutes. No PR registration
or local LLVM checkout is required.

For supported IR tests the checker builds and executes PR code inside
Linux bubblewrap sandboxes. Enable unprivileged user namespaces and install
bubblewrap, tar, CMake, Ninja, Clang and LLD. Build tools other than
CMake must be available under `/usr`. A cold run can take several minutes
and needs several GiB of storage. If isolation or compilation fails, the
report identifies the affected runs as unsupported.
