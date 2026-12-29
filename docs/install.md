# Install lean-gmir

You need Git, [elan](https://github.com/leanprover/elan#installation) and
Python 3.13 as `python3`. Elan downloads the pinned Lean toolchain on first
use. The default C++ driver also needs a C++17 compiler, CMake, Ninja,
patch and shasum. The first build compiles LLVM and needs several GiB
of free space. To use the Python driver without building LLVM, skip the
LLVM steps and set `export GMIR_MIR_ENGINE=paired` after `lake build`.

```sh
git clone --depth 1 --branch main https://github.com/lialan/lean-gmir.git
cd lean-gmir
lake build
export PATH="$PWD/.lake/build/bin:$PATH"

# Skip the init and fetch if MIR_LLVM_REPO already contains the pin.
export MIR_LLVM_REPO="$PWD/.build/llvm.git"
git init --bare "$MIR_LLVM_REPO"
git --git-dir="$MIR_LLVM_REPO" fetch --depth=1 https://github.com/llvm/llvm-project.git \
  37a1706d0eac1774701a0a44d9fb4fa542f56fde
JOBS=2 sh mir-infra/bootstrap.sh
```

Run `gmir verify --help` to check the installation. Keep using the same
shell so that `gmir` stays on your path. For an existing static LLVM
build, see [the native build instructions](../mir-infra/README.md#build-in-a-worktree).

## Choose a driver

```sh
gmir verify examples/xor.mir                         # C++ by default
GMIR_MIR_ENGINE=native gmir verify examples/xor.mir  # Explicit C++
GMIR_MIR_ENGINE=paired gmir verify examples/xor.mir  # Python
```

Use the same driver for generation and replay. For example, replay a
Python region run with `GMIR_MIR_ENGINE=paired gmir replay --strict --evidence DIR`.
Missing tools and unsupported options never switch drivers automatically.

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
