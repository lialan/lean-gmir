# Install lean-gmir

| Platform | Method |
| --- | --- |
| Linux x86_64, glibc 2.35 or later | [Prebuilt package](#prebuilt-package) or [container](#container) |
| macOS arm64 | [Build from source](#build-from-source). The project's CI does not test this platform. |
| Other platforms with Lean 4 and LLVM | Build from source, untested. Windows does not work. |

The release workflow checks each package on Ubuntu 22.04 and 24.04, and the
container on x86_64, before it publishes them. The
[releases page](https://github.com/lialan/lean-gmir/releases) lists the
versions. If it has none, build from source.

## Prebuilt package

The package contains gmir, its C++ driver, the patched LLVM tools and the
compiled Lean library. You do not build LLVM. Install these programs first:

- [elan](https://github.com/leanprover/elan#installation). A proof check runs
  the Lean toolchain that the package names. The search for a counterexample
  runs the SAT solver `cadical` of that toolchain.
- Python 3 as `python3`, only the standard library. The releases are checked
  with Python 3.13.
- The system libraries `liblzma5` and `libstdc++6` (version 12 or later). Ubuntu
  22.04 and Debian 12 have suitable versions.

Set `version` to a version from the releases page.

```sh
version=vX.Y.Z
name=lean-gmir-$version-linux-x86_64
url=https://github.com/lialan/lean-gmir/releases/download/$version
curl -fLO "$url/$name.tar.gz" -O "$url/$name.tar.gz.sha256"
sha256sum -c "$name.tar.gz.sha256"
tar -xzf "$name.tar.gz"
cd "$name"
elan toolchain install "$(cat lean-toolchain)"
export PATH="$PWD/bin:$PATH"
gmir verify examples/xor.mir
```

Expect `PROVED`. Install the toolchain before the first proof as shown.
Otherwise elan downloads it during a proof, which has a time limit.

You can move the directory, but keep its files together: gmir finds the
other files from its own location. `PACKAGE` records the source commit, the
LLVM commit and the Lean version. The documents in the package link to some
source files that only the repository has.

## Container

The image contains the package, Python 3.13 and the parts of the Lean
toolchain that gmir needs: `lean`, `lake`, `leanchecker` and the SAT solver
`cadical`.

```sh
version=vX.Y.Z
image=ghcr.io/lialan/lean-gmir:$version
docker run --rm "$image" gmir verify examples/xor.mir
```

To check your own files and keep the evidence, mount a directory.

```sh
docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/work" -w /work "$image" \
  gmir verify my-rewrite.mir --output proof
```

The image does not support `gmir verify --pr`, which needs Git, the GitHub
CLI and a nested sandbox. Use the package or a source build for that.

## Build from source

You need Git, [elan](https://github.com/leanprover/elan#installation) and
Python 3.13 as `python3`. Elan downloads the pinned Lean toolchain on first
use. The toolchain includes the SAT solver `cadical`, so you do not install a
solver. The C++ driver also needs Clang with C++17 support, CMake, Ninja,
patch and shasum. The first build compiles LLVM.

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

`JOBS` is the number of parallel compiler processes. The first build uses
`clang` and `clang++` from your path. If Lean's `clang` comes first, it lacks
the system C headers. Run `export CC=/usr/bin/clang CXX=/usr/bin/clang++`
before bootstrapping to select the system Clang. Later builds reuse the
compilers recorded by CMake.

Run `gmir verify --help` to check the installation. Keep using the same
shell so that `gmir` stays on your path. For an existing static LLVM
build, see [the native build instructions](../mir-infra/README.md#build-in-a-worktree).

On Linux x86_64, `sh mir-infra/package.sh` makes a package from the finished
build of a clean checkout. The comment in the [Dockerfile](../Dockerfile)
shows how to make the image from it.

## Disk, memory and time

| Item | Measured |
| --- | --- |
| Package | 227 MB to download, 0.8 GB unpacked |
| Lean toolchain | 3.3 GB |
| Container image | 3.6 GB |
| Source build | 1.8 GB LLVM sources, 3.4 GB LLVM build, 0.3 GB C++ driver, 0.7 GB Lean library, plus the toolchain and the Git fetch |
| `lake build` | 3 to 6 minutes on a GitHub-hosted runner |
| LLVM build | 2,498 steps, about 1.7 hours of compiler time in total. With `JOBS=2`, expect about one hour (estimate). |
| `gmir verify examples/xor.mir`, first time | 41 seconds and 5.4 GB of memory with four threads |
| `gmir verify examples/xor.mir`, later | 4.4 seconds and 1.7 GB of memory, on a different machine with 32 cores |

Before it reports a proof, gmir checks its Lean library. It makes this check
one time for the same library and toolchain, and
[remembers the success](reference.md#the-check-of-the-lean-library). The first check takes
most of the time and memory of a small command, and its memory use increases
with the number of threads. One check used 39 GB on a machine with 32
hardware threads. Set `LEAN_NUM_THREADS=4` on a machine with many cores.
The container has this setting.

## Check verification and replay

```sh
gmir verify examples/xor.mir --output xor-proof
gmir replay --strict --evidence xor-proof
```

Expect `PROVED` and then `ACCEPTED`. Leave `GMIR_MIR_ENGINE` unset or set
it to `native`. Other values cause an error.

To check the solver, verify a rewrite that is wrong. Expect `REFUTED`.

```sh
gmir verify examples/weak.mir
```

gmir starts `cadical` from the directory that contains the `lean` program of
the toolchain. If this program does not start, each command that checks a claim
stops with the diagnostic `SOLVER_START` and the path. Install the complete
toolchain again with `elan toolchain uninstall` and `elan toolchain install`.

## Live LLVM PRs

Authenticate the GitHub CLI and run `gmir verify --pr <number>`.
The [live verifier](reference.md#live-llvm-prs) fetches LLVM from GitHub
and checks the full patch against current main in a separate bare Git
repository. The first fetch can take several minutes. No PR registration
or local LLVM checkout is required.

For supported IR tests the checker builds and executes PR code inside
Linux bubblewrap sandboxes. Enable unprivileged user namespaces and install
bubblewrap, tar, flock (util-linux), CMake, Ninja, Clang and LLD. Build tools
other than CMake must be available under `/usr`. A cold run can take several
minutes and needs several GiB of storage. If isolation or compilation fails,
the report identifies the affected runs as unsupported.
