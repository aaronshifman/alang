# The Linux image scripts/sanitize-linux.sh runs the sanitizer checks in: Rust and clang 19
# with its sanitizer runtimes (TSan and ASan don't run on macOS 26).
FROM rust:1.97.1-bookworm
RUN apt-get update \
    && apt-get install -y --no-install-recommends clang-19 llvm-19 libclang-rt-19-dev \
    && rm -rf /var/lib/apt/lists/* \
    && ln -sf /usr/bin/clang-19 /usr/local/bin/clang \
    && clang --version
RUN rustup component add rustfmt clippy
