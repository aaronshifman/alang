#!/usr/bin/env bash
# Runs the native runtime's sanitizer checks in Linux, in Docker: alang-llvm's sanitizer tests
# (ThreadSanitizer and AddressSanitizer) and alang-mcp's http_stress ones, then each
# PROGRAM.alang given (its `main`) built with ALANG_SANITIZE=thread and =address and run RUNS
# times (default 3) under ALANG_THREADS=8. ALANG_CHECK_LEAKS and ASAN_OPTIONS are passed through
# to those runs. Exits non-zero if anything fails or a sanitizer reports.
#
# A program whose name contains `tls` needs a TLS peer, and alang has no `tls-accept`: for it the
# script first starts the test kit's echo server (alang-tls-testkit's `tls-echo`, a fresh test CA
# and Mode::Echo), runs the program as `PROGRAM PORT CA-PEM-FILE`, and afterwards kills that
# server by its PID.
#
# A program may `use` std (http_stress uses std.http, for example). No step is needed for it: each
# program goes into a fresh codebase file, and the CLI installs std (`builtin`) into every
# codebase it creates, so `alang lib install builtin` there would only fail with lib.mount_taken.
#
#   scripts/sanitize-linux.sh [PROGRAM.alang ...]
#   scripts/sanitize-linux.sh --print-volume
#
# A sanitizer test that would skip fails instead (ALANG_REQUIRE_SANITIZERS=1). The image
# (alang-san) is built from scripts/sanitize.Dockerfile on first use (`docker rmi alang-san` after
# editing it); build output is cached in a Docker volume per checkout,
# alang-san-target-<cksum of the checkout path> (ALANG_SAN_VOLUME overrides; `--print-volume`
# prints it).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
image=${ALANG_SAN_IMAGE:-alang-san}
# Build output is cached per checkout (ALANG_SAN_VOLUME overrides): checkouts sharing one
# target directory would block on its lock and rebuild for each other's sources.
volume=${ALANG_SAN_VOLUME:-alang-san-target-$(printf '%s' "$root" | cksum | cut -d' ' -f1)}
if [ "${1:-}" = "--print-volume" ]; then echo "$volume"; exit 0; fi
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
# False races inside the uninstrumented TLS archive (see the file); stress.rs sets it too.
export TSAN_OPTIONS=suppressions=/src/scripts/tsan.supp
fail=0
cd /src
for t in "alang-llvm stress thread_sanitizer" "alang-llvm stress address_sanitizer" \
         "alang-llvm stress sanitized_builds_link" \
         "alang-llvm handlers handlers_run_clean_under_thread_sanitizer" \
         "alang-mcp http_stress thread_sanitizer" "alang-mcp http_stress address_sanitizer"; do
    set -- $t
    echo "== test $1 $2 $3"
    cargo test --locked -q -p "$1" --test "$2" "$3" -- --exact 2>&1 | tail -n 30 \
        | tee /tmp/test.log
    grep -q "test result: ok. 1 passed" /tmp/test.log || fail=1
done
cargo build --locked -q -p alang-cli || { echo "alang-cli: build failed"; exit 1; }
read -r -a names <<< "$NAMES"
case " $NAMES " in *tls*)
    cargo build --locked -q -p alang-tls-testkit --bin tls-echo \
        || { echo "tls-echo: build failed"; exit 1; } ;;
esac
for i in "${!names[@]}"; do
    n=${names[$i]} db=/tmp/$i.db pargs=() echo_pid=
    /target/debug/alang define --codebase "$db" "/progs/$i.alang" >/dev/null \
        || { echo "$n: define failed"; fail=1; continue; }
    case $n in *tls*)
        /target/debug/tls-echo "/tmp/$i-ca.pem" >"/tmp/$i-port" 2>"/tmp/$i-echo.err" &
        echo_pid=$!
        for w in $(seq 1 100); do [ -s "/tmp/$i-port" ] && break; sleep 0.1; done
        port=$(head -n 1 "/tmp/$i-port")
        [ -n "$port" ] || { echo "$n: tls-echo did not start"; cat "/tmp/$i-echo.err"; fail=1
                            kill "$echo_pid" 2>/dev/null; continue; }
        echo "$n: tls-echo pid $echo_pid on port $port"
        pargs=("$port" "/tmp/$i-ca.pem") ;;
    esac
    for k in thread address; do
        ALANG_SANITIZE=$k /target/debug/alang build --codebase "$db" --main main -o "/tmp/$i-$k" \
            >/dev/null || { echo "$n $k: build failed"; fail=1; continue; }
        for r in $(seq 1 "$RUNS"); do
            ALANG_THREADS=8 timeout 600 "/tmp/$i-$k" "${pargs[@]+"${pargs[@]}"}" >/tmp/out 2>/tmp/err; c=$?
            s=$(grep -c Sanitizer /tmp/err || true)
            echo "$n $k run $r: exit $c, sanitizer lines $s, stdout $(head -c 40 /tmp/out | tr "\n" " ")"
            grep -q "ASan is ignoring" /tmp/err && s=$((s + 1))
            if [ "$c" != 0 ] || [ "$s" != 0 ]; then fail=1; head -n 60 /tmp/err; fi
        done
    done
    if [ -n "$echo_pid" ]; then kill "$echo_pid"; wait "$echo_pid" 2>/dev/null; fi
done
[ "$fail" = 0 ] && echo "== all clean" || echo "== FAILED"
exit "$fail"
'
