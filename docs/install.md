# Install lean-gmir

You need Git, [elan](https://github.com/leanprover/elan#installation) and
Python 3.13 as `python3`. Elan downloads the pinned Lean toolchain on first
use. The bundled checks run without an LLVM build.

```sh
git clone --depth 1 --branch main https://github.com/lialan/lean-gmir.git
cd lean-gmir
lake build
export PATH="$PWD/.lake/build/bin:$PATH"
```

Run `gmir verify --help` to check the installation. Keep using the same
shell so that `gmir` stays on your path.
