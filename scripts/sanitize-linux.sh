#!/usr/bin/env bash
# Runs the native runtime's sanitizer checks in Linux, in Docker: alang-llvm's sanitizer tests
# (ThreadSanitizer and AddressSanitizer), then each PROGRAM.alang given (its `main`) built with
# ALANG_SANITIZE=thread and =address and run RUNS times (default 3) under ALANG_THREADS=8.
# ALANG_CHECK_LEAKS and ASAN_OPTIONS are passed through to those runs. Exits non-zero if anything
# fails or a sanitizer reports.
#
#   scripts/sanitize-linux.sh [PROGRAM.alang ...]
#
# A sanitizer test that would skip fails instead (ALANG_REQUIRE_SANITIZERS=1). The image
# (alang-san) is built from scripts/sanitize.Dockerfile on first use (`docker rmi alang-san` after
# editing it); build output is cached in the Docker volume alang-san-target (ALANG_SAN_VOLUME).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
image=${ALANG_SAN_IMAGE:-alang-san}
volume=${ALANG_SAN_VOLUME:-alang-san-target}
docker image inspect "$image" >/dev/null 2>&1 \
    || docker build -t "$image" -f "$root/scripts/sanitize.Dockerfile" "$root/scripts"
# The image has no crates: the host's registry is mounted read-only as the container's, and every
# build runs offline. `cargo fetch` (no --target: every platform's dependencies, Linux-only ones
# included) fills it first; it does nothing once they are cached.
registry=${CARGO_HOME:-$HOME/.cargo}/registry
(cd "$root" && cargo fetch --locked -q)
progs=() mounts=(-v "$registry:/usr/local/cargo/registry:ro" -e CARGO_NET_OFFLINE=true)
for p in "$@"; do
    [ -f "$p" ] || { echo "no such file: $p" >&2; exit 2; }
    d=$(cd "$(dirname "$p")" && pwd)
    i=${#progs[@]}
    mounts+=(-v "$d/$(basename "$p"):/progs/$i.alang:ro")
    progs+=("$(basename "$p" .alang | tr -c 'A-Za-z0-9_.\n-' _)")
done
exec docker run --rm -v "$root:/src:ro" -v "$volume:/target" "${mounts[@]+"${mounts[@]}"}" \
    -e ALANG_CHECK_LEAKS="${ALANG_CHECK_LEAKS:-}" -e RUNS="${RUNS:-3}" \
    -e ALANG_REQUIRE_SANITIZERS=1 -e ASAN_OPTIONS="${ASAN_OPTIONS:-}" -e NAMES="${progs[*]+${progs[*]}}" \
    "$image" bash -c '
set -u
export CARGO_TARGET_DIR=/target
fail=0
cd /src
for t in "stress thread_sanitizer" "stress address_sanitizer" "stress sanitized_builds_link" \
         "handlers handlers_run_clean_under_thread_sanitizer"; do
    set -- $t
    echo "== test $1 $2"
    cargo test --locked -q -p alang-llvm --test "$1" "$2" -- --exact 2>&1 | tail -n 30 \
        | tee /tmp/test.log
    grep -q "test result: ok. 1 passed" /tmp/test.log || fail=1
done
cargo build --locked -q -p alang-cli || { echo "alang-cli: build failed"; exit 1; }
read -r -a names <<< "$NAMES"
for i in "${!names[@]}"; do
    n=${names[$i]} db=/tmp/$i.db
    /target/debug/alang define --codebase "$db" "/progs/$i.alang" >/dev/null \
        || { echo "$n: define failed"; fail=1; continue; }
    for k in thread address; do
        ALANG_SANITIZE=$k /target/debug/alang build --codebase "$db" --main main -o "/tmp/$i-$k" \
            >/dev/null || { echo "$n $k: build failed"; fail=1; continue; }
        for r in $(seq 1 "$RUNS"); do
            ALANG_THREADS=8 timeout 600 "/tmp/$i-$k" >/tmp/out 2>/tmp/err; c=$?
            s=$(grep -c Sanitizer /tmp/err || true)
            echo "$n $k run $r: exit $c, sanitizer lines $s, stdout $(head -c 40 /tmp/out | tr "\n" " ")"
            grep -q "ASan is ignoring" /tmp/err && s=$((s + 1))
            if [ "$c" != 0 ] || [ "$s" != 0 ]; then fail=1; head -n 60 /tmp/err; fi
        done
    done
done
[ "$fail" = 0 ] && echo "== all clean" || echo "== FAILED"
exit "$fail"
'
