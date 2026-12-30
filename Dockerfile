# Runtime image. It starts from the prebuilt package and compiles nothing.
#
#   sh mir-infra/package.sh VERSION
#   docker build --build-arg PACKAGE=.build/package/lean-gmir-VERSION-linux-x86_64.tar.gz \
#     -t lean-gmir .
#   docker run --rm lean-gmir gmir verify examples/xor.mir
FROM python:3.13-slim-bookworm AS files
ARG PACKAGE
RUN apt-get update -q && apt-get install -qy --no-install-recommends ca-certificates curl
COPY ${PACKAGE} /package.tar.gz
RUN mkdir /opt/lean-gmir && tar -xzf /package.tar.gz --strip-components=1 -C /opt/lean-gmir
# Install the toolchain that the package names. A proof check needs lake,
# lean, leanchecker and the compiled Lean library. The search for a
# counterexample starts the SAT solver cadical from the directory of lean.
# Remove the C toolchain, the static libraries and the editor files.
RUN curl -sSfL --retry 5 -o /elan-init.sh \
      https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  && sh /elan-init.sh -y --no-modify-path --default-toolchain none \
  && "$HOME/.elan/bin/elan" toolchain install "$(cat /opt/lean-gmir/lean-toolchain)" \
  && cd /opt/lean-gmir \
  && mv "$("$HOME/.elan/bin/lean" --print-prefix)" /opt/lean \
  && cd /opt/lean \
  && find . \( -name '*.a' -o -name '*.ilean' \) -delete \
  && rm -rf include lib/clang lib/glibc lib/libclang-cpp.so* lib/libLLVM*.so* \
  && find bin -type f ! -name lean ! -name lake ! -name leanchecker \
       ! -name cadical -delete \
  && test -x bin/cadical

FROM python:3.13-slim-bookworm
LABEL org.opencontainers.image.source=https://github.com/lialan/lean-gmir \
      org.opencontainers.image.description="Lean checker for LLVM GlobalISel rewrites"
# The C++ driver and the patched llc need these libraries.
RUN apt-get update -q \
  && apt-get install -qy --no-install-recommends liblzma5 libstdc++6 \
  && rm -rf /var/lib/apt/lists/*
COPY --from=files /opt/lean /opt/lean
COPY --from=files /opt/lean-gmir /opt/lean-gmir
# The memory use of the library check increases with the number of threads.
ENV PATH=/opt/lean-gmir/bin:/opt/lean/bin:$PATH \
    LEAN_NUM_THREADS=4 \
    PYTHONDONTWRITEBYTECODE=1
WORKDIR /opt/lean-gmir
CMD ["gmir", "--help"]
