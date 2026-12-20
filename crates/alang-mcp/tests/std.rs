//! The std library gate (N3 spec §4–§5; plan docs/superpowers/plans/2026-11-25-alang-std-n3.md).
//!
//! Default: the embedded bundle is exactly what `std-src/` builds; a fresh image installs it;
//! every property passes; every exported pure term has a spec; assumptions and `div` are
//! inventoried; std.char and std.int reach exhaustive evidence.
//!
//! Regenerate `std/` after editing `std-src/` (then re-run without the variable):
//!   ALANG_STD_REGEN=1 cargo test -p alang-mcp --test std bundle_matches_sources
//! Mutation adequacy (slow; `ALANG_STD_ONLY=lib.std.list.` limits it to one prefix, or a
//! comma-separated list of prefixes):
//!   cargo test --release -p alang-mcp --test std -- --ignored

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::Duration;

use alang_check::adequacy::{AdequacyConfig, adequacy};
use alang_check::{CheckConfig, Evidence, Scope, Status, check};
use alang_interp::{Config, EvalOutcome};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_mcp::{Worker, tools};
use alang_store::{Bundle, Codebase, Item, Kind, Manifest};
use alang_types::ViaRole;
use serde_json::{Value, json};

/// The fixed stamp of every std note, so a rebuild is byte-identical (plan A2).
const CREATED: &str = "2026-11-25T00:00:00Z";

/// Every `(assume-total …)` in std, relative to `lib.std.` (plan A15). Each needs a `total:`
/// note saying why the function terminates.
const ASSUMPTIONS: &[&str] = &[
    "array.internal.fill-from",
    "bytes.internal.concat",
    "bytes.internal.index-from",
    "bytes.internal.map-strided",
    "fmt.internal.scan",
    "heap.internal.merge",
    "heap.internal.merge-all",
    "http.internal.index-from",
    "http.internal.ows-end",
    "http.internal.ows-start",
    "http.internal.req-run",
    "http.internal.run",
    "int.gcd",
    "int.internal.pow-up",
    "json.internal.digits",
    "json.internal.elems",
    "json.internal.members",
    "json.internal.negated",
    "json.internal.quote-go",
    "json.internal.str-go",
    "json.internal.value",
    "json.internal.ws",
    "list.internal.merge",
    "list.internal.merge-sort",
    "list.range",
    "net.internal.find-from",
    "random.internal.draw-below",
    "random.internal.draw-within",
    "regex.internal.add",
    "regex.internal.all",
    "regex.internal.alt-rest",
    "regex.internal.bt-find",
    "regex.internal.build",
    "regex.internal.char-start",
    "regex.internal.class-items",
    "regex.internal.emit",
    "regex.internal.emit-alt",
    "regex.internal.emit-cat",
    "regex.internal.emit-opt",
    "regex.internal.emit-rep",
    "regex.internal.gen-ast",
    "regex.internal.parse-alt",
    "regex.internal.parse-atom",
    "regex.internal.parse-cat",
    "regex.internal.parse-group",
    "regex.internal.pieces",
    "regex.internal.scalars-from",
    "regex.internal.search",
    "string.internal.chars-from",
    "string.internal.concat",
    "task.internal.race-all",
    "task.par-map",
];

/// Exported terms that may keep `div`, relative to `lib.std.`, with the reason (plan A15).
const DIVERGENT: &[(&str, &str)] = &[
    (
        "array.array-to-list",
        "reads elements of a type variable out of the heap: one could be a function that calls \
         back into its reader through the array (Landin's knot)",
    ),
    (
        "array.array-map",
        "reads its array through internal.snapshot and array-get, at a type variable (as \
         array-to-list)",
    ),
    (
        "array.array-fold",
        "reads its array through internal.snapshot and array-get, at a type variable (as \
         array-to-list)",
    ),
    (
        "fs.walk-dir",
        "recurses on paths, not structure; termination rests on the file system (symlink \
         cycles end in an ELOOP error), which the checker cannot see",
    ),
    (
        "hashmap.hm-get",
        "reads a binding of type variables out of the map's mutable table: a stored key or value \
         could be a function that calls back into the map (Landin's knot), as array-to-list's",
    ),
    (
        "hashmap.hm-has",
        "reads stored keys out of the mutable table, as hm-get",
    ),
    (
        "hashmap.hm-put",
        "reads stored keys out of the mutable table, as hm-get",
    ),
    (
        "hashmap.hm-remove",
        "reads stored keys out of the mutable table, as hm-get",
    ),
    (
        "hashmap.hm-size",
        "reads the table, which holds keys and values of type variables, out of its Ref",
    ),
    ("hashmap.hm-update", "hm-get then hm-put or hm-remove"),
    ("hashmap.hm-fold", "folds over hm-to-list"),
    (
        "hashmap.hm-to-list",
        "reads every binding out of the mutable table, as hm-get",
    ),
    ("hashmap.hm-to-sorted-list", "sorts hm-to-list"),
    ("hashmap.hm-from-list", "hm-put of every pair"),
    (
        "http.get",
        "request's read loop: it ends when the response is complete or the peer closes, \
         which rests on the peer",
    ),
    (
        "http.stream",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.files",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.route",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.route-any",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.route-delete",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.route-get",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.route-head",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.route-options",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.route-patch",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.route-post",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.route-put",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.router-handler",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.router-wrap",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.wrap",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.recover",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.timeout-each",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.limit-body",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.cors",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.log-requests",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.http-serve",
        "div only in the handler/producer field rows (plan A5/A28)",
    ),
    (
        "http.http-handler",
        "div only in the body's and the result handler's rows",
    ),
    (
        "http.server-run",
        "serves until the listener is closed: it loops on accept, and each connection loops \
         while the peer keeps it alive, which rests on the peers and on whoever closes the \
         listener",
    ),
    (
        "http.server-stop",
        "reads the server's ConnState from its Mutex (with-mutex), and the checker gives such a \
         read div (a function read from shared storage could recurse through it). It loops \
         nowhere; it waits at most grace for server-run, then at most grace more for the cancelled \
         tasks to end",
    ),
    (
        "http.http-test",
        "drains the app's producers, which may not end",
    ),
    (
        "http.http-test-raw",
        "drains the app's producers, which may not end",
    ),
    (
        "http.post",
        "request's read loop: it ends when the response is complete or the peer closes, \
         which rests on the peer",
    ),
    (
        "http.request",
        "reads until the response is complete or the peer closes, which rests on the peer: a \
         peer that keeps the connection open and sends nothing never ends it (redirects are \
         bounded by max-redirects)",
    ),
    (
        "net.reader-exact",
        "reads until n bytes or EOF arrive, which rests on the peer: a peer that keeps the \
         connection open and sends nothing never ends it",
    ),
    (
        "net.reader-line",
        "reads until a \\n or EOF arrives, which rests on the peer: a peer that keeps the \
         connection open and sends no \\n never ends it",
    ),
    (
        "net.reader-line-max",
        "reads until the line is complete, too long, or EOF; with the line bounded, what is \
         left unbounded is time: a peer that keeps the connection open and sends nothing never \
         ends it",
    ),
    (
        "net.reader-until",
        "reads until the delimiter or EOF arrives, which rests on the peer: a peer that keeps \
         the connection open and never sends it never ends it",
    ),
    (
        "net.reader-until-max",
        "reads until the piece is complete, too long, or EOF; with the piece bounded, what is \
         left unbounded is time: a peer that keeps the connection open and sends nothing never \
         ends it",
    ),
    (
        "net.serve",
        "accepts until the listener is closed (tcp-accept gives Closed), which is some other \
         task's call, out of the checker's sight",
    ),
    (
        "task.worker-pool",
        "its workers receive until the input channel is closed and empty, so an input that \
         is never closed never ends; closing it is the caller's job, out of the checker's sight",
    ),
];

/// Mutants allowed to survive (plan A14): (subject relative to `lib.std.`, mutant path,
/// diff as adequacy prints it, reason).
const SURVIVORS: &[(&str, &str, &str, &str)] = &[
    (
        "array.array-map",
        "lib.std.array.array-map/body/fn-body/let-body/else/let-body/bind[0]/arg[1]/arg[0]/arg[1]",
        "- s\n+ a",
        "equivalent: the first element is read before f has ever run, and s is a fresh copy of \
         a, so (array-get 0 a) and (array-get 0 s) are the same value; reads after f has run \
         go through internal.map-from, where the snapshot law kills the same swap",
    ),
    (
        "array.internal.snapshot",
        "lib.std.array.internal.snapshot/body/fn-body/let-body/let-body/bind[0]/arg[2]",
        "- 1\n+ 0",
        "equivalent: the copy is made with (array-new n (array-get 0 a)), so index 0 already \
         holds a's first element and copying from 0 instead of 1 only writes it again",
    ),
    (
        "bytes.bytes-eq-ct",
        "lib.std.bytes.bytes-eq-ct/body/fn-body/let-body/then/arg[0]/arg[0]/fn-body",
        "- (bit-or d (bit-xor (bytes-get i a) (bytes-get i b)))\n+ (bit-or (bit-xor (bytes-get i a) (bytes-get i b)) d)",
        "equivalent: bit-or is commutative",
    ),
    (
        "bytes.bytes-eq-ct",
        "lib.std.bytes.bytes-eq-ct/body/fn-body/let-body/then/arg[0]/arg[0]/fn-body/arg[1]",
        "- (bit-xor (bytes-get i a) (bytes-get i b))\n+ (bit-xor (bytes-get i b) (bytes-get i a))",
        "equivalent: bit-xor is commutative",
    ),
    (
        "bytes.bytes-split-at",
        "lib.std.bytes.bytes-split-at/body/fn-body/let-body/bind[0]",
        "- (lib.std.int.clamp 0 n i)\n+ (lib.std.int.clamp 0 i n)",
        "equivalent: clamp lo hi x is (max lo (min x hi)) and min is commutative, so both are \
         (max 0 (min i n))",
    ),
    (
        "float.approx-eq",
        "lib.std.float.approx-eq/body/fn-body/else/then/bind[0]/arg[0]",
        "- (-. x y)\n+ (-. y x)",
        "equivalent: only finite, distinct x and y reach it, and for them IEEE subtraction is \
         exactly antisymmetric (y - x is -(x - y), the rounding is symmetric); float-abs \
         drops the sign",
    ),
    (
        "float.approx-eq",
        "lib.std.float.approx-eq/body/fn-body/else/then/let-body/else/arg[1]/arg[1]",
        "- (lib.std.float.float-max (lib.std.float.float-abs x) (lib.std.float.float-abs y))\n+ (lib.std.float.float-max (lib.std.float.float-abs y) (lib.std.float.float-abs x))",
        "equivalent: float-max is commutative, NaNs and signed zeros included (its spec)",
    ),
    (
        "float.float-clamp",
        "lib.std.float.float-clamp/body/fn-body",
        "- (lib.std.float.float-max lo (lib.std.float.float-min x hi))\n+ (lib.std.float.float-max (lib.std.float.float-min x hi) lo)",
        "equivalent: float-max is commutative, NaNs and signed zeros included (its spec)",
    ),
    (
        "float.float-clamp",
        "lib.std.float.float-clamp/body/fn-body/arg[1]",
        "- (lib.std.float.float-min x hi)\n+ (lib.std.float.float-min hi x)",
        "equivalent: float-min is commutative, NaNs and signed zeros included (its spec)",
    ),
    (
        "float.round-to",
        "lib.std.float.round-to/body/fn-body/then/cond",
        "- (>= digits 0)\n+ (> digits 0)",
        "equivalent: the conditions differ only at digits = 0, where both arms scale by \
         10^0 = 1.0 and give (round x) when |x| < 2^52 and x (already whole) otherwise",
    ),
    (
        "float.round-to",
        "lib.std.float.round-to/body/fn-body/then/cond/arg[1]",
        "- 0\n+ 1",
        "equivalent: (>= digits 1) differs from (>= digits 0) only at digits = 0, where both \
         arms scale by 10^0 = 1.0 and give (round x) when |x| < 2^52 and x otherwise",
    ),
    (
        "float.round-to",
        "lib.std.float.round-to/body/fn-body/then/else/let-body/else/let-body/cond",
        "- (<. (lib.std.float.float-abs y) lib.std.float.internal.whole-from)\n+ (<=. (lib.std.float.float-abs y) lib.std.float.internal.whole-from)",
        "equivalent: the arms differ only when x / 10^m rounds to exactly ±2^52 (m = -digits), \
         where the mutant gives (round y) * 10^m = 2^52 * 10^m instead of x. For each m at most \
         one double x has that quotient, and 2^52 * 10^m rounds back to it; from m = 293, \
         2^52 * 10^m overflows and no finite x has it (test \
         the_round_to_boundary_survivor_is_equivalent checks every m)",
    ),
    (
        "fmt.fmt-int-pad",
        "lib.std.fmt.fmt-int-pad/body/fn-body/then/cond",
        "- (< width 1)\n+ (<= width 1)",
        "equivalent: for n < 0, (show n) has at least 2 chars, so padding the digits to width - 1 \
         gives (show n) whenever width <= 2",
    ),
    (
        "fmt.fmt-int-pad",
        "lib.std.fmt.fmt-int-pad/body/fn-body/then/cond/arg[1]",
        "- 1\n+ 0",
        "equivalent: for n < 0, (show n) has at least 2 chars, so padding the digits to width - 1 \
         gives (show n) whenever width <= 2",
    ),
    (
        "fmt.fmt-int-pad",
        "lib.std.fmt.fmt-int-pad/body/fn-body/then/cond/arg[1]",
        "- 1\n+ 2",
        "equivalent: for n < 0, (show n) has at least 2 chars, so padding the digits to width - 1 \
         gives (show n) whenever width <= 2",
    ),
    (
        "fmt.internal.radix",
        "lib.std.fmt.internal.radix/body/fn-body/let-body/arg[0]/arg[1]/arg[0]/arg[0]/fn-body",
        "- (bit-and (shift-right-logical (* bits i) u) mask)\n+ (bit-and mask (shift-right-logical (* bits i) u))",
        "equivalent: bit-and is commutative",
    ),
    (
        "fmt.internal.places",
        "lib.std.fmt.internal.places/body/fn-body",
        "- (lib.std.int.clamp 0 100 d)\n+ (lib.std.int.clamp 0 d 100)",
        "equivalent: clamp lo hi x is (max lo (min x hi)) and min is commutative, so both are \
         (max 0 (min d 100))",
    ),
    (
        "fmt.internal.scale",
        "lib.std.fmt.internal.scale/body/fn-body/cond",
        "- (>= s 0)\n+ (> s 0)",
        "equivalent: the arms differ only at s = 0, where the rounding arm keeps all \
         (length ds) digits (take gives ds, nth gives None) and adds nothing, as appending \
         no zeros does",
    ),
    (
        "fmt.internal.scale",
        "lib.std.fmt.internal.scale/body/fn-body/cond/arg[1]",
        "- 0\n+ 1",
        "equivalent: (>= s 1) differs from (>= s 0) only at s = 0, where the rounding arm keeps \
         all (length ds) digits (take gives ds, nth gives None) and adds nothing, as appending \
         no zeros does",
    ),
    (
        "fmt.internal.scan",
        "lib.std.fmt.internal.scan/body/fn-body/then/arm[0]/rhs/arg[0]/arg[1]/arg[0]/arg[0]/arg[1]",
        "- n\n+ i",
        "equivalent: i starts at 0 and grows by 1, or by 2 only when byte i + 1 exists (at? \
         checks i + 1 < n), so the recursion stops at the first i >= n with i = n here",
    ),
    (
        "fmt.internal.scan",
        "lib.std.fmt.internal.scan/body/fn-body/then/arm[1]/rhs/arg[0]/arg[0]",
        "- n\n+ i",
        "equivalent: i starts at 0 and grows by 1, or by 2 only when byte i + 1 exists (at? \
         checks i + 1 < n), so the recursion stops at the first i >= n with i = n here",
    ),
    (
        "fs.internal.below",
        "lib.std.fs.internal.below/body/fn-body/else/let-body/then",
        "- (if (eq k u) (None) (Some (substring (string-length u) (string-length k) k)))\n+ (if false (None) (Some (substring (string-length u) (string-length k) k)))",
        "equivalent: k is a key of the model, path-normalize'd, so it never ends with / unless \
         it is \"/\", which is never a key (a write there is IsDirectory); u = (internal.under \
         d) always ends with /, so (eq k u) is always false",
    ),
    (
        "fs.internal.below",
        "lib.std.fs.internal.below/body/fn-body/else/let-body/then/cond/arg[1]",
        "- u\n+ d",
        "equivalent: here k starts with u, which is d with a / added unless d already ends with \
         one; so (eq k d) is (eq k u) when d ends with / and false otherwise, and (eq k u) is \
         always false (see the entry above)",
    ),
    (
        "hashmap.hm-to-sorted-list",
        "lib.std.hashmap.hm-to-sorted-list/body/fn-body/arg[0]/fn-body/arm[0]/rhs",
        "- k\n+ p",
        "equivalent: the bindings' keys are distinct under the default keys (the only ones \
         hm-to-sorted-list's callers can build), so ordering the pairs by the whole pair \
         orders them by key",
    ),
    (
        "hashmap.internal.find",
        "lib.std.hashmap.internal.find/body/fn-body/arm[1]/rhs/arg[5]",
        "- (bit-and (+ i 1) mask)\n+ (bit-and mask (+ i 1))",
        "equivalent: bit-and is commutative",
    ),
    (
        "hashmap.internal.find",
        "lib.std.hashmap.internal.find/body/fn-body/arm[2]/rhs/else/arg[5]",
        "- (bit-and (+ i 1) mask)\n+ (bit-and mask (+ i 1))",
        "equivalent: bit-and is commutative",
    ),
    (
        "hashmap.internal.free",
        "lib.std.hashmap.internal.free/body/fn-body/arm[0]/rhs/arg[2]",
        "- (bit-and (+ i 1) mask)\n+ (bit-and mask (+ i 1))",
        "equivalent: bit-and is commutative",
    ),
    (
        "hashtrie.internal.chunk",
        "lib.std.hashtrie.internal.chunk/body/fn-body/arm[1]/rhs",
        "- (bit-and h mk)\n+ (bit-and mk h)",
        "equivalent: bit-and is commutative",
    ),
    (
        "hashtrie.internal.pair-node",
        "lib.std.hashtrie.internal.pair-node/body/fn-body/arm[1]/rhs/let-body/else/else/arg[0]/arg[0]/arg[0]",
        "- ca\n+ cb",
        "equivalent: the else arm runs when neither (< ca cb) nor (< cb ca) holds, so ca = cb there",
    ),
    (
        "hashtrie.internal.put-here",
        "lib.std.hashtrie.internal.put-here/body/fn-body/then/arm[0]/rhs/arg[0]/arg[0]",
        "- h2\n+ h",
        "equivalent: the then arm runs only when (eq h h2)",
    ),
    (
        "heap.heap-insert",
        "lib.std.heap.heap-insert/body/fn-body/arm[0]/rhs/arg[2]",
        "- (lib.std.heap.internal.merge (lib.std.heap.internal.cmp-of o) (lib.std.heap.HeapNode 1 x (lib.std.heap.HeapLeaf) (lib.std.heap.HeapLeaf)) t)\n+ (lib.std.heap.internal.merge (lib.std.heap.internal.cmp-of o) t (lib.std.heap.HeapNode 1 x (lib.std.heap.HeapLeaf) (lib.std.heap.HeapLeaf)))",
        "equivalent up to tie order: under a strict order every valid heap pops the same \
         sequence, and the mutant keeps the heap valid (leftist, ranked, heap-ordered) and O(log n); it changes only \
         which of two elements that compare 0 under the heap's order pops first. Under compare \
         those are eq; for a heap-empty-by/heap-from-list-by order they pop in an order \
         that depends on how the heap was built (heap.Heap caveat (4)) (merge is symmetric but for which tree wins a tie at the roots)",
    ),
    (
        "heap.heap-merge",
        "lib.std.heap.heap-merge/body/fn-body/arm[0]/rhs/arm[0]/rhs/arm[1]/rhs/let-body/arg[2]/arg[2]/cond",
        "- (lib.std.heap.internal.same-order o p)\n+ (lib.std.heap.internal.same-order p o)",
        "equivalent: same-order is symmetric (true only when both orders are ByCompare; its \
         examples prop checks all four cases)",
    ),
    (
        "heap.heap-pop-min",
        "lib.std.heap.heap-pop-min/body/fn-body/arm[0]/rhs/arm[1]/rhs/arg[0]/arg[1]/arg[2]",
        "- (lib.std.heap.internal.merge (lib.std.heap.internal.cmp-of c) l r)\n+ (lib.std.heap.internal.merge (lib.std.heap.internal.cmp-of c) r l)",
        "equivalent up to tie order: under a strict order every valid heap pops the same \
         sequence, and the mutant keeps the heap valid (leftist, ranked, heap-ordered) and O(log n); it changes only \
         which of two elements that compare 0 under the heap's order pops first. Under compare \
         those are eq; for a heap-empty-by/heap-from-list-by order they pop in an order \
         that depends on how the heap was built (heap.Heap caveat (4)) (merge is symmetric but for which tree wins a tie at the roots)",
    ),
    (
        "heap.heap-to-sorted",
        "lib.std.heap.heap-to-sorted/body/fn-body/scrutinee/arg[2]/arg[0]",
        "- 0\n+ -1",
        "equivalent: (range -1 n) adds one fold step after the heap is empty, where heap-pop-min \
         gives None and the step keeps the accumulator",
    ),
    (
        "heap.internal.merge",
        "lib.std.heap.internal.merge/body/fn-body/arm[1]/rhs/arm[1]/rhs/cond",
        "- (<= (cmp x y) 0)\n+ (< (cmp x y) 0)",
        "equivalent up to tie order: under a strict order every valid heap pops the same \
         sequence, and the mutant keeps the heap valid (leftist, ranked, heap-ordered) and O(log n); it changes only \
         which of two elements that compare 0 under the heap's order pops first. Under compare \
         those are eq; for a heap-empty-by/heap-from-list-by order they pop in an order \
         that depends on how the heap was built (heap.Heap caveat (4)) (on a tie the other root goes on top)",
    ),
    (
        "heap.internal.merge",
        "lib.std.heap.internal.merge/body/fn-body/arm[1]/rhs/arm[1]/rhs/cond/arg[1]",
        "- 0\n+ -1",
        "equivalent up to tie order: under a strict order every valid heap pops the same \
         sequence, and the mutant keeps the heap valid (leftist, ranked, heap-ordered) and O(log n); it changes only \
         which of two elements that compare 0 under the heap's order pops first. Under compare \
         those are eq; for a heap-empty-by/heap-from-list-by order they pop in an order \
         that depends on how the heap was built (heap.Heap caveat (4)) ((<= c -1) is (< c 0) on Ints: on a tie the other root goes on top)",
    ),
    (
        "heap.internal.merge",
        "lib.std.heap.internal.merge/body/fn-body/arm[1]/rhs/arm[1]/rhs/else",
        "- (lib.std.heap.internal.node y tl (lib.std.heap.internal.merge cmp s tr))\n+ (lib.std.heap.internal.node y (lib.std.heap.internal.merge cmp s tr) tl)",
        "equivalent up to tie order: under a strict order every valid heap pops the same \
         sequence, and the mutant keeps the heap valid (leftist, ranked, heap-ordered) and O(log n); it changes only \
         which of two elements that compare 0 under the heap's order pops first. Under compare \
         those are eq; for a heap-empty-by/heap-from-list-by order they pop in an order \
         that depends on how the heap was built (heap.Heap caveat (4)) (node puts the higher-ranked child on the left, so the swap \
         differs only when the two ranks are equal, and then only in which child is left)",
    ),
    (
        "heap.internal.merge",
        "lib.std.heap.internal.merge/body/fn-body/arm[1]/rhs/arm[1]/rhs/else/arg[2]",
        "- (lib.std.heap.internal.merge cmp s tr)\n+ (lib.std.heap.internal.merge cmp tr s)",
        "equivalent up to tie order: under a strict order every valid heap pops the same \
         sequence, and the mutant keeps the heap valid (leftist, ranked, heap-ordered) and O(log n); it changes only \
         which of two elements that compare 0 under the heap's order pops first. Under compare \
         those are eq; for a heap-empty-by/heap-from-list-by order they pop in an order \
         that depends on how the heap was built (heap.Heap caveat (4)) (merge is symmetric but for which tree wins a tie at the roots)",
    ),
    (
        "heap.internal.merge",
        "lib.std.heap.internal.merge/body/fn-body/arm[1]/rhs/arm[1]/rhs/then",
        "- (lib.std.heap.internal.node x sl (lib.std.heap.internal.merge cmp sr t))\n+ (lib.std.heap.internal.node x (lib.std.heap.internal.merge cmp sr t) sl)",
        "equivalent up to tie order: under a strict order every valid heap pops the same \
         sequence, and the mutant keeps the heap valid (leftist, ranked, heap-ordered) and O(log n); it changes only \
         which of two elements that compare 0 under the heap's order pops first. Under compare \
         those are eq; for a heap-empty-by/heap-from-list-by order they pop in an order \
         that depends on how the heap was built (heap.Heap caveat (4)) (node puts the higher-ranked child on the left, so the swap \
         differs only when the two ranks are equal, and then only in which child is left)",
    ),
    (
        "heap.internal.merge",
        "lib.std.heap.internal.merge/body/fn-body/arm[1]/rhs/arm[1]/rhs/then/arg[2]",
        "- (lib.std.heap.internal.merge cmp sr t)\n+ (lib.std.heap.internal.merge cmp t sr)",
        "equivalent up to tie order: under a strict order every valid heap pops the same \
         sequence, and the mutant keeps the heap valid (leftist, ranked, heap-ordered) and O(log n); it changes only \
         which of two elements that compare 0 under the heap's order pops first. Under compare \
         those are eq; for a heap-empty-by/heap-from-list-by order they pop in an order \
         that depends on how the heap was built (heap.Heap caveat (4)) (merge is symmetric but for which tree wins a tie at the roots)",
    ),
    (
        "heap.internal.pairs",
        "lib.std.heap.internal.pairs/body/fn-body/arm[1]/rhs/arm[1]/rhs/arg[0]",
        "- (lib.std.heap.internal.merge cmp a b)\n+ (lib.std.heap.internal.merge cmp b a)",
        "equivalent up to tie order: under a strict order every valid heap pops the same \
         sequence, and the mutant keeps the heap valid (leftist, ranked, heap-ordered) at the same cost; it changes \
         only which of two elements that compare 0 under the heap's order pops first. Under compare \
         those are eq; for a heap-empty-by/heap-from-list-by order they pop in an order \
         that depends on how the heap was built (heap.Heap caveat (4)) (merge is symmetric but for which tree wins a tie at the roots)",
    ),
    (
        "http.internal.number",
        "lib.std.http.internal.number/body/fn-body/else/arg[1]/arg[0]/arg[0]",
        "- 0\n+ -4611686018427387904",
        "equivalent: the fold starts from the least Int instead of 0, and the first digit's step \
         multiplies it by base (10 or 16, both even), which wraps it to 0; the overflow test \
         (> v (/ room base)) is false for it as for 0, since room >= 0",
    ),
    (
        "http.internal.push-piece",
        "lib.std.http.internal.push-piece/body/fn-body/arm[0]/rhs/then/arg[0]/arg[0]",
        "- lvl\n+ l",
        "equivalent: the branch is taken only when (eq l lvl)",
    ),
    (
        "http.internal.remove-dots",
        "lib.std.http.internal.remove-dots/body/fn-body/arm[0]/rhs/scrutinee/arg[1]/arg[1]",
        "- false\n+ true",
        "equivalent: the fold's starting flag is read only when no segment came (every segment \
         sets it), and then the stack is empty, which adds no trailing / either way",
    ),
    (
        "http.internal.body-step",
        "lib.std.http.internal.body-step/body/fn-body/let-body/arm[0]/rhs/else/else/cond",
        "- (< n r)\n+ (<= n r)",
        "equivalent: when the buffer holds exactly the r bytes left, the mutant takes them all and \
         goes on with (Sized 0), whose next step is the same BodyEnd (the same body, an empty \
         rest) that the original gives at once",
    ),
    (
        "http.internal.parse-absolute",
        "lib.std.http.internal.parse-absolute/body/fn-body/arm[1]/rhs/let-body/then/let-body/arm[1]/rhs/let-body/let-body/scrutinee/arg[0]/then/arg[2]",
        "- a\n+ rest",
        "equivalent: a is a prefix of rest (the bytes before the first / or ?), so the substring \
         of rest that drops a's final ':' is the same as a's",
    ),
    (
        "http.internal.body-step",
        "lib.std.http.internal.body-step/body/fn-body/let-body/arm[5]/rhs/arm[2]/rhs/else/cond/cond/cond/arg[0]",
        "- l\n+ buf",
        "equivalent: buf starts with the trailer line l, which is not empty here (an empty line \
         ended the trailers before), so both start with the same byte: folded? agrees",
    ),
    (
        "http.internal.fields",
        "lib.std.http.internal.fields/body/fn-body/arg[0]/fn-body/arm[0]/rhs/cond",
        "- (if (eq (string-length k) (string-length n)) (eq (lib.std.http.internal.lower k) n) false)\n+ (if true (eq (lib.std.http.internal.lower k) n) false)",
        "equivalent: the length test only skips lowering names that cannot match (lowering keeps \
         a string's length), so without it the comparison decides the same",
    ),
    (
        "http.internal.fields",
        "lib.std.http.internal.fields/body/fn-body/arg[0]/fn-body/arm[0]/rhs/cond/cond/arg[0]/arg[0]",
        "- k\n+ n",
        "equivalent: the length test becomes (eq (string-length n) (string-length n)), true, \
         which drops the shortcut as the if.const survivor above does",
    ),
    (
        "http.internal.fields",
        "lib.std.http.internal.fields/body/fn-body/arg[0]/fn-body/arm[0]/rhs/cond/cond/arg[1]/arg[0]",
        "- n\n+ k",
        "equivalent: the length test becomes (eq (string-length k) (string-length k)), true, \
         which drops the shortcut as the if.const survivor above does",
    ),
    (
        "http.request-parser",
        "lib.std.http.request-parser/body/fn-body/arg[0]",
        "- (lib.std.int.max 0 max-head)\n+ (lib.std.int.max max-head 0)",
        "equivalent: max is commutative (it returns one argument, at least both; its spec)",
    ),
    (
        "http.request-parser",
        "lib.std.http.request-parser/body/fn-body/arg[1]",
        "- (lib.std.int.max 0 max-body)\n+ (lib.std.int.max max-body 0)",
        "equivalent: max is commutative (it returns one argument, at least both; its spec)",
    ),
    (
        "http.internal.ows-start",
        "lib.std.http.internal.ows-start/body/fn-body/then",
        "- i\n+ e",
        "equivalent: the branch is taken when (>= i e), and every call has i <= e (trim-bytes \
         passes 0 <= i <= e, and the recursion steps i by 1 only while i < e), so there i = e",
    ),
    (
        "http.internal.ows-end",
        "lib.std.http.internal.ows-end/body/fn-body/then",
        "- e\n+ i",
        "equivalent: the branch is taken when (<= e i), and every call has i <= e (trim-bytes \
         passes ows-start's result, at most e, and the recursion steps e down by 1 only while \
         e > i), so there e = i",
    ),
    (
        "http.internal.request-line",
        "lib.std.http.internal.request-line/body/fn-body/scrutinee/arg[2]",
        "- 0\n+ 1",
        "equivalent: the search for the first space skips byte 0 only; when byte 0 is a space \
         the original's method is empty and the mutant's holds that space, and neither is a \
         token, so both are (Err 400)",
    ),
    (
        "http.internal.request-line",
        "lib.std.http.internal.request-line/body/fn-body/arm[1]/rhs/scrutinee/arg[2]/arg[1]",
        "- 1\n+ 2",
        "equivalent: the search for the second space skips the byte just after the first one \
         only; when that byte is a space the original's target is empty and the mutant's starts \
         with that space (or there is no second space), and both are (Err 400)",
    ),
    (
        "http.response-parser",
        "lib.std.http.response-parser/body/fn-body/arg[1]",
        "- (lib.std.int.max 0 mx)\n+ (lib.std.int.max mx 0)",
        "equivalent: max is commutative (it returns one argument, at least both; its spec)",
    ),
    (
        "http.limit-body",
        "lib.std.http.limit-body/body/fn-body/fn-body/cond/arg[1]",
        "- (lib.std.int.max 0 n)\n+ (lib.std.int.max n 0)",
        "equivalent: max is commutative (it returns one argument, at least both; its spec)",
    ),
    (
        "http.server-opts",
        "lib.std.http.server-opts/body/fn-body/arg[4]",
        "- (lib.std.int.max 1 max-connections)\n+ (lib.std.int.max max-connections 1)",
        "equivalent: max is commutative (it returns one argument, at least both; its spec)",
    ),
    (
        "http.internal.backoff",
        "lib.std.http.internal.backoff/body/fn-body/else",
        "- (lib.std.int.min 1000 (* 2 d))\n+ (lib.std.int.min (* 2 d) 1000)",
        "equivalent: min is commutative (it returns one argument, at most both; its spec)",
    ),
    (
        "http.internal.request-loop",
        "lib.std.http.internal.request-loop/body/fn-body/arm[0]/rhs/arm[0]/rhs/let-body/arm[1]/rhs/arg[4]",
        "- now-busy\n+ busy",
        "equivalent: after EOF (the Eof arm feeds the empty chunk) parse-request never gives \
         ReqNeedMore (EOF ends the request: ReqEof, ReqBad or ReqDone), so request-loop never \
         reads the busy flag again",
    ),
    (
        "int.abs",
        "lib.std.int.abs/body/fn-body/cond",
        "- (< x 0)\n+ (<= x 0)",
        "equivalent: the branches differ only at x = 0, where (- 0 x) is 0 = x",
    ),
    (
        "int.abs",
        "lib.std.int.abs/body/fn-body/cond/arg[1]",
        "- 0\n+ 1",
        "equivalent: (< x 1) differs from (< x 0) only at x = 0, where (- 0 x) is 0 = x",
    ),
    (
        "int.clamp",
        "lib.std.int.clamp/body/fn-body",
        "- (lib.std.int.max lo (lib.std.int.min x hi))\n+ (lib.std.int.max (lib.std.int.min x hi) lo)",
        "equivalent: max is commutative (it returns one argument, at least both; its spec)",
    ),
    (
        "int.clamp",
        "lib.std.int.clamp/body/fn-body/arg[1]",
        "- (lib.std.int.min x hi)\n+ (lib.std.int.min hi x)",
        "equivalent: min is commutative (it returns one argument, at most both; its spec)",
    ),
    (
        "json.json-pretty",
        "lib.std.json.json-pretty/body/fn-body/else/arm[1]/rhs/arg[0]/arg[1]/arg[0]/arg[0]/arg[0]",
        "- (lib.std.int.min indent 10)\n+ (lib.std.int.min 10 indent)",
        "equivalent: min is commutative (it returns one argument, at most both; its spec)",
    ),
    (
        "json.internal.escape",
        "lib.std.json.internal.escape/body/fn-body/arm[1]/rhs/else/cond/cond/arg[0]",
        "- 56320\n+ 56319",
        "equivalent: u = 56319 (0xDBFF) is a high surrogate and takes the branch above (55296 <= \
         u <= 56319) first, so the low-surrogate test never sees it; for every other u, 56319 <= \
         u and 56320 <= u agree",
    ),
    (
        "json.internal.hexval",
        "lib.std.json.internal.hexval/body/fn-body/cond/cond/arg[0]",
        "- 48\n+ 47",
        "equivalent: the only c the lower bound 47 adds is 47 ('/'), and then (- c 48) is -1, the \
         value for a non-hex byte anyway",
    ),
    (
        "json.internal.str-go",
        "lib.std.json.internal.str-go/body/fn-body/let-body",
        "- (if (> c 92) (lib.std.json.internal.str-go s b start (+ i 1) pieces) (if (> c 34) (if (eq c 92) (let ((done (if (eq start i) pieces (lib.std.list.Cons (substring start i s) pieces)))) (let ((k (+ i 2))) (match (bytes-get (+ i 1) b) (110 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons \"\\n\" done))) (34 (lib.std.json.internal.str-go s b (+ i 1) k done)) (92 (lib.std.json.internal.str-go s b (+ i 1) k done)) (116 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons \"\\t\" done))) (117 (match (lib.std.json.internal.escape b (+ i 1)) ((Err e) (Err e)) ((Ok (Pair t j)) (lib.std.json.internal.str-go s b j j (lib.std.list.Cons t done))))) (47 (lib.std.json.internal.str-go s b (+ i 1) k done)) (114 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons \"\\r\" done))) (98 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons (char->string (int->char 8)) done))) (102 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons (char->string (int->char 12)) done))) (_ (lib.std.json.internal.fail i \"bad escape\"))))) (lib.std.json.internal.str-go s b start (+ i 1) pieces)) (if (eq c 34) (Ok (Pair (lib.std.string.join \"\" (lib.std.list.reverse (lib.std.list.Cons (substring start i s) pieces))) (+ i 1))) (if (< c 32) (lib.std.json.internal.fail i (if (lib.std.json.internal.end? b i) \"unterminated string\" \"control character in string\")) (lib.std.json.internal.str-go s b start (+ i 1) pieces)))))\n+ (if false (lib.std.json.internal.str-go s b start (+ i 1) pieces) (if (> c 34) (if (eq c 92) (let ((done (if (eq start i) pieces (lib.std.list.Cons (substring start i s) pieces)))) (let ((k (+ i 2))) (match (bytes-get (+ i 1) b) (110 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons \"\\n\" done))) (34 (lib.std.json.internal.str-go s b (+ i 1) k done)) (92 (lib.std.json.internal.str-go s b (+ i 1) k done)) (116 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons \"\\t\" done))) (117 (match (lib.std.json.internal.escape b (+ i 1)) ((Err e) (Err e)) ((Ok (Pair t j)) (lib.std.json.internal.str-go s b j j (lib.std.list.Cons t done))))) (47 (lib.std.json.internal.str-go s b (+ i 1) k done)) (114 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons \"\\r\" done))) (98 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons (char->string (int->char 8)) done))) (102 (lib.std.json.internal.str-go s b k k (lib.std.list.Cons (char->string (int->char 12)) done))) (_ (lib.std.json.internal.fail i \"bad escape\"))))) (lib.std.json.internal.str-go s b start (+ i 1) pieces)) (if (eq c 34) (Ok (Pair (lib.std.string.join \"\" (lib.std.list.reverse (lib.std.list.Cons (substring start i s) pieces))) (+ i 1))) (if (< c 32) (lib.std.json.internal.fail i (if (lib.std.json.internal.end? b i) \"unterminated string\" \"control character in string\")) (lib.std.json.internal.str-go s b start (+ i 1) pieces)))))",
        "equivalent: a fast path only. A byte above 92 is neither a quote, a backslash nor a \
         control byte, so the branches below the fast path continue the run for it too (the > 34 \
         branch, not 92, recurses at i + 1 with the same start and pieces)",
    ),
    (
        "json.internal.str-go",
        "lib.std.json.internal.str-go/body/fn-body/let-body/cond/arg[1]",
        "- 92\n+ 4611686018427387903",
        "equivalent: a fast path only. A byte above 92 is neither a quote, a backslash nor a \
         control byte, so the branches below the fast path continue the run for it too (the > 34 \
         branch, not 92, recurses at i + 1 with the same start and pieces)",
    ),
    (
        "json.internal.str-go",
        "lib.std.json.internal.str-go/body/fn-body/let-body/cond/arg[1]",
        "- 92\n+ 93",
        "equivalent: a fast path only. A byte above 92 is neither a quote, a backslash nor a \
         control byte, so the branches below the fast path continue the run for it too (the > 34 \
         branch, not 92, recurses at i + 1 with the same start and pieces)",
    ),
    (
        "json.internal.str-go",
        "lib.std.json.internal.str-go/body/fn-body/let-body/else/cond/arg[1]",
        "- 34\n+ 35",
        "equivalent: c = 35 skips the > 34 branch (it is not a backslash there) and is not a \
         quote or a control byte, so the last branch continues the run as the > 34 branch does",
    ),
    (
        "json.internal.str-go",
        "lib.std.json.internal.str-go/body/fn-body/let-body/else/then/then/bind[0]",
        "- (if (eq start i) pieces (lib.std.list.Cons (substring start i s) pieces))\n+ (if false pieces (lib.std.list.Cons (substring start i s) pieces))",
        "equivalent: an empty run is skipped only to save a piece: pushing the empty substring \
         instead leaves the joined text the same",
    ),
    (
        "json.json-parse",
        "lib.std.json.json-parse/body/fn-body/bind[0]/arg[1]",
        "- #x\"00\"\n+ #x\"01\"",
        "equivalent: the sentinel only has to end every scan: 1 is, like 0, not whitespace, a \
         digit, a hex digit or a plain string byte (it is a control byte), and end? finds the end \
         by length, not by the byte",
    ),
    (
        "json.internal.quote-go",
        "lib.std.json.internal.quote-go/body/fn-body/else/let-body/cond/arg[1]",
        "- 92\n+ 93",
        "equivalent: a fast path only. By its branch order esc is none for every c >= 32 except \
         34 and 92, so for c > 92 skipping the esc call or not gives the same pieces: quote-go \
         then takes the None arm, which continues the run as the fast path does",
    ),
    (
        "json.internal.quote-go",
        "lib.std.json.internal.quote-go/body/fn-body/else/let-body/cond/arg[1]",
        "- 92\n+ 4611686018427387903",
        "equivalent: a fast path only. By its branch order esc is none for every c >= 32 except \
         34 and 92, so for c > 92 skipping the esc call or not gives the same pieces: quote-go \
         then takes the None arm, which continues the run as the fast path does",
    ),
    (
        "json.internal.quote-go",
        "lib.std.json.internal.quote-go/body/fn-body/then/arg[0]/arg[0]/arg[1]",
        "- n\n+ i",
        "equivalent: i starts at 0 and grows by 1, and the recursion stops at the first i >= n, \
         so i = n here",
    ),
    (
        "json.internal.quote-go",
        "lib.std.json.internal.quote-go/body/fn-body/else/let-body",
        "- (if (> c 92) (lib.std.json.internal.quote-go s b n close start (+ i 1) acc) (match (lib.std.json.internal.esc c) ((Some t) (lib.std.json.internal.quote-go s b n close (+ i 1) (+ i 1) (lib.std.list.Cons t (lib.std.list.Cons (substring start i s) acc)))) ((None) (lib.std.json.internal.quote-go s b n close start (+ i 1) acc))))\n+ (if false (lib.std.json.internal.quote-go s b n close start (+ i 1) acc) (match (lib.std.json.internal.esc c) ((Some t) (lib.std.json.internal.quote-go s b n close (+ i 1) (+ i 1) (lib.std.list.Cons t (lib.std.list.Cons (substring start i s) acc)))) ((None) (lib.std.json.internal.quote-go s b n close start (+ i 1) acc))))",
        "equivalent: a fast path only. By its branch order esc is none for every c >= 32 except \
         34 and 92, so for c > 92 skipping the esc call or not gives the same pieces: quote-go \
         then takes the None arm, which continues the run as the fast path does",
    ),
    (
        "list.chunks",
        "lib.std.list.chunks/body/fn-body/arg[0]/cond",
        "- (< n 1)\n+ (<= n 1)",
        "equivalent: the conditions differ only at n = 1, where the then-arm's 1 is n",
    ),
    (
        "list.chunks",
        "lib.std.list.chunks/body/fn-body/arg[0]/cond/arg[1]",
        "- 1\n+ 2",
        "equivalent: (< n 2) differs from (< n 1) only at n = 1, where the then-arm's 1 is n",
    ),
    (
        "net.internal.room",
        "lib.std.net.internal.room/body/fn-body/else",
        "- (lib.std.int.max 1 (lib.std.int.min (- (+ m extra) (bytes-length b)) 65536))\n+ (lib.std.int.max (lib.std.int.min (- (+ m extra) (bytes-length b)) 65536) 1)",
        "equivalent: max is commutative (it returns one argument, at least both; its spec)",
    ),
    (
        "net.internal.room",
        "lib.std.net.internal.room/body/fn-body/else/arg[1]",
        "- (lib.std.int.min (- (+ m extra) (bytes-length b)) 65536)\n+ (lib.std.int.min 65536 (- (+ m extra) (bytes-length b)))",
        "equivalent: min is commutative (it returns one argument, at most both; its spec)",
    ),
    (
        "int.max",
        "lib.std.int.max/body/fn-body/cond",
        "- (>= a b)\n+ (> a b)",
        "equivalent: the branches differ only when a = b, where both return the same Int",
    ),
    (
        "int.min",
        "lib.std.int.min/body/fn-body/cond",
        "- (<= a b)\n+ (< a b)",
        "equivalent: the branches differ only when a = b, where both return the same Int",
    ),
    (
        "random.internal.mix",
        "lib.std.random.internal.mix/body/fn-body/bind[0]/arg[0]",
        "- (bit-xor z0 (shift-right-logical 30 z0))\n+ (bit-xor (shift-right-logical 30 z0) z0)",
        "equivalent: bit-xor is commutative",
    ),
    (
        "random.internal.mix",
        "lib.std.random.internal.mix/body/fn-body/let-body/bind[0]/arg[0]",
        "- (bit-xor z1 (shift-right-logical 27 z1))\n+ (bit-xor (shift-right-logical 27 z1) z1)",
        "equivalent: bit-xor is commutative",
    ),
    (
        "random.internal.mix",
        "lib.std.random.internal.mix/body/fn-body/let-body/let-body",
        "- (bit-xor z2 (shift-right-logical 31 z2))\n+ (bit-xor (shift-right-logical 31 z2) z2)",
        "equivalent: bit-xor is commutative",
    ),
    (
        "random.random-choose",
        "lib.std.random.random-choose/body/fn-body/arm[1]/rhs/scrutinee",
        "- (lib.std.random.random-int 0 (- (lib.std.list.length xs) 1) g)\n+ (lib.std.random.random-int (- (lib.std.list.length xs) 1) 0 g)",
        "equivalent: random-int swaps crossed bounds (its spec's swapped prop), so both draw from \
         0..=(length xs) - 1 alike",
    ),
    (
        "random.random-int",
        "lib.std.random.random-int/body/fn-body/bind[0]",
        "- (lib.std.int.min lo hi)\n+ (lib.std.int.min hi lo)",
        "equivalent: min is commutative (pinned uniquely by its one-of/below-both props)",
    ),
    (
        "random.random-int",
        "lib.std.random.random-int/body/fn-body/bind[1]",
        "- (lib.std.int.max lo hi)\n+ (lib.std.int.max hi lo)",
        "equivalent: max is commutative (pinned uniquely by its one-of/above-both props)",
    ),
    (
        "random.random-shuffle",
        "lib.std.random.random-shuffle/body/fn-body/arm[0]/rhs/arg[0]/arg[1]/arg[0]/fn-body/arm[0]/rhs",
        "- k\n+ p",
        "equivalent: sorting by the pair (Pair k x) instead of its key k orders by k first, and \
         the keys are distinct (successive draws of one stream never repeat), so x is never \
         compared and the order is the same",
    ),
    (
        "regex.internal.merge-ranges",
        "lib.std.regex.internal.merge-ranges/body/fn-body/arg[0]/arg[0]/fn-body/arm[0]/rhs/arm[0]/rhs/then/arg[0]/arg[1]",
        "- (lib.std.int.max d b)\n+ (lib.std.int.max b d)",
        "equivalent: max is commutative",
    ),
    (
        "regex.internal.cap",
        "lib.std.regex.internal.cap/body/fn-body",
        "- (lib.std.int.min s 1000000)\n+ (lib.std.int.min 1000000 s)",
        "equivalent: min is commutative",
    ),
    (
        "regex.internal.visit",
        "lib.std.regex.internal.visit/body/fn-body/let-body/let-body/else/arg[0]/arg[1]",
        "- (bit-or x (shift-left b 1))\n+ (bit-or (shift-left b 1) x)",
        "equivalent: bit-or is commutative",
    ),
    (
        "regex.internal.hex-escape",
        "lib.std.regex.internal.hex-escape/body/fn-body/arm[0]/rhs/then/arg[2]",
        "- 0\n+ -4611686018427387904",
        "equivalent: hex-braced's first digit takes v to v * 16 + h, and -2^62 * 16 = -2^66 wraps \
         to 0 in 63-bit arithmetic, so every value after it is the same; with no digit, v is \
         never read (\\x{} is an error on k = 0)",
    ),
    (
        "task.internal.start",
        "lib.std.task.internal.start/body/fn-body/arg[2]/arg[1]",
        "- (lib.std.int.max n 1)\n+ (lib.std.int.max 1 n)",
        "equivalent: max is commutative (it returns one argument, at least both; its spec)",
    ),
    (
        "task.par-map",
        "lib.std.task.par-map/body/fn-body/let-body/bind[0]/arg[0]",
        "- (lib.std.int.min n (lib.std.list.length xs))\n+ (lib.std.int.min (lib.std.list.length xs) n)",
        "equivalent: min is commutative (it returns one argument, at most both; its spec)",
    ),
    (
        "task.par-map",
        "lib.std.task.par-map/body/fn-body/let-body/bind[0]/arg[1]/fn-body/arm[0]/rhs/arg[0]",
        "- i\n+ p",
        "equivalent: each result is then tagged with (Pair i x) instead of i, and the sort \
         key is that pair. compare orders pairs by their first field first and stops at the \
         first difference; the indices i are distinct, so the order is the same and x is \
         never compared. The tags are dropped after sorting",
    ),
    (
        "task.par-map",
        "lib.std.task.par-map/body/fn-body/let-body/bind[0]/arg[2]/arg[0]/arg[0]/arg[0]",
        "- 0\n+ -1",
        "equivalent: the indices run from -1 instead of 0; they are only a sort key, still \
         distinct and in input order, and are dropped after sorting. zip drops range's extra \
         last index, so the channel's contents (k pairs) and capacity are unchanged",
    ),
    (
        "task.par-map",
        "lib.std.task.par-map/body/fn-body/let-body/let-body/arg[1]/arg[0]/fn-body/arm[0]/rhs",
        "- i\n+ p",
        "equivalent: the sort key becomes the whole (Pair i y) instead of i. compare orders \
         pairs by their first field first and stops at the first difference; the indices i \
         are distinct, so the order is the same and y is never compared",
    ),
];

/// (law, target) pairs, relative to `lib.std.`, whose adequacy is also measured (plan A14). A
/// target is usually internal, with no spec; one that has a spec too (its spec cannot reach some
/// behaviour, say) is mutated under both, and a mutant survives when some run left it alive and
/// no run killed it.
const LAW_TARGETS: &[(&str, &str)] = &[
    // std.array (P4): its index loops, under the laws on empty arrays, the snapshot that
    // array-map and array-fold read, and one call of f per element.
    ("array.array-map-left-to-right", "array.array-map"),
    ("array.empty-arrays", "array.array-map"),
    ("array.empty-arrays", "array.array-fold"),
    ("array.empty-arrays", "array.array-to-list"),
    ("array.empty-arrays", "array.array-fill"),
    ("array.empty-arrays", "array.internal.to-list-from"),
    ("array.empty-arrays", "array.internal.fill-from"),
    (
        "array.array-map-and-fold-read-a-snapshot",
        "array.array-map",
    ),
    (
        "array.array-map-and-fold-read-a-snapshot",
        "array.array-fold",
    ),
    (
        "array.array-map-and-fold-read-a-snapshot",
        "array.internal.snapshot",
    ),
    (
        "array.array-map-and-fold-read-a-snapshot",
        "array.internal.copy-from",
    ),
    (
        "array.array-map-and-fold-read-a-snapshot",
        "array.internal.map-from",
    ),
    (
        "array.array-map-and-fold-read-a-snapshot",
        "array.internal.fold-from",
    ),
    (
        "array.array-map-and-fold-read-a-snapshot",
        "array.internal.to-list-from",
    ),
    (
        "array.array-map-and-fold-read-a-snapshot",
        "array.internal.fill-from",
    ),
    (
        "array.array-map-and-fold-call-f-once-per-element",
        "array.array-map",
    ),
    (
        "array.array-map-and-fold-call-f-once-per-element",
        "array.array-fold",
    ),
    (
        "array.array-map-and-fold-call-f-once-per-element",
        "array.internal.map-from",
    ),
    (
        "array.array-map-and-fold-call-f-once-per-element",
        "array.internal.fold-from",
    ),
    ("bytes.concat-is-fold", "bytes.internal.concat"),
    ("bytes.concat-is-fold", "bytes.internal.pairs"),
    // with-memory-fs's model, under memory-fs-examples and its conformance rows (which pass
    // whenever a write fails, so alone they kill little), and walk-dir's walk, under
    // walk-lists-every-file (walk-dir's spec as a law: walk-dir is in NO_MUTANTS) and
    // walk-reports-errors (a stub Fs for what the memory model never gives).
    ("fs.memory-fs-examples", "fs.internal.first-seg"),
    ("fs.memory-fs-examples", "fs.internal.below"),
    ("fs.memory-fs-examples", "fs.internal.is-dir"),
    ("fs.memory-fs-examples", "fs.internal.under-file"),
    ("fs.memory-fs-examples", "fs.internal.children"),
    ("fs.memory-fs-examples", "fs.internal.mem-read"),
    ("fs.memory-fs-examples", "fs.internal.mem-write"),
    ("fs.memory-fs-examples", "fs.internal.mem-list"),
    ("fs.memory-fs-examples", "fs.internal.mem-info"),
    ("fs.walk-lists-every-file", "fs.internal.walk"),
    ("fs.walk-lists-every-file", "fs.internal.entries"),
    ("fs.walk-reports-errors", "fs.internal.walk"),
    ("fs.walk-reports-errors", "fs.internal.entries"),
    ("fs.with-memory-fs/append-read", "fs.internal.mem-read"),
    ("fs.with-memory-fs/append-read", "fs.internal.mem-write"),
    ("fs.with-memory-fs/list-after-write", "fs.internal.children"),
    ("fs.with-memory-fs/list-after-write", "fs.internal.mem-list"),
    ("fs.with-memory-fs/write-read", "fs.internal.mem-read"),
    ("fs.with-memory-fs/write-read", "fs.internal.mem-write"),
    // std.hashmap's probing and growing, under the std.map model with the default keys
    // and with keys forced to collide, and under the resizing law.
    ("hashmap.hm-agrees-with-map", "hashmap.internal.find"),
    ("hashmap.hm-agrees-with-map", "hashmap.internal.free"),
    ("hashmap.hm-agrees-with-map", "hashmap.internal.reserve"),
    ("hashmap.hm-agrees-with-map", "hashmap.internal.rebuild"),
    ("hashmap.hm-agrees-with-map", "hashmap.internal.move"),
    (
        "hashmap.hm-agrees-with-map",
        "hashmap.internal.insert-fresh",
    ),
    ("hashmap.hm-agrees-with-map", "hashmap.internal.where"),
    ("hashmap.hm-agrees-with-map", "hashmap.internal.home"),
    ("hashmap.hm-agrees-with-map", "hashmap.internal.mask"),
    (
        "hashmap.hm-agrees-under-collisions",
        "hashmap.internal.find",
    ),
    (
        "hashmap.hm-agrees-under-collisions",
        "hashmap.internal.free",
    ),
    (
        "hashmap.hm-agrees-under-collisions",
        "hashmap.internal.reserve",
    ),
    (
        "hashmap.hm-agrees-under-collisions",
        "hashmap.internal.rebuild",
    ),
    (
        "hashmap.hm-agrees-under-collisions",
        "hashmap.internal.move",
    ),
    (
        "hashmap.hm-agrees-under-collisions",
        "hashmap.internal.insert-fresh",
    ),
    (
        "hashmap.hm-agrees-under-collisions",
        "hashmap.internal.where",
    ),
    (
        "hashmap.hm-agrees-under-collisions",
        "hashmap.internal.home",
    ),
    (
        "hashmap.hm-agrees-under-collisions",
        "hashmap.internal.mask",
    ),
    ("hashmap.hm-survives-resizing", "hashmap.internal.reserve"),
    ("hashmap.hm-survives-resizing", "hashmap.internal.rebuild"),
    ("hashmap.hm-survives-resizing", "hashmap.internal.move"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.chunk"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.chunks"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.collapse"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.get"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.get-in"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.map-in"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.pair-node"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.put"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.put-in"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.remove"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.remove-in"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.trie-get"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.trie-put"),
    (
        "hashtrie.ht-agrees-with-map",
        "hashtrie.internal.trie-remove",
    ),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.walk"),
    ("hashtrie.ht-agrees-with-map", "hashtrie.internal.walk-in"),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.bucket-of",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.bucket-put",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.bucket-remove",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.chunk",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.chunks",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.collapse",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.get",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.get-in",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.lookup",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.map-in",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.pair-node",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.put",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.put-here",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.put-in",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.remove",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.remove-in",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.trie-get",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.trie-put",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.trie-remove",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.walk",
    ),
    (
        "hashtrie.ht-agrees-under-collisions",
        "hashtrie.internal.walk-in",
    ),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.bucket-of"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.bucket-put"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.bucket-remove"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.chunk"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.chunks"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.collapse"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.get"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.get-in"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.lookup"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.map-in"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.pair-node"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.put"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.put-here"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.put-in"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.remove"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.remove-in"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.trie-get"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.trie-put"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.trie-remove"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.walk"),
    ("hashtrie.ht-agrees-deep", "hashtrie.internal.walk-in"),
    (
        "hashtrie.ht-keeps-stored-keys",
        "hashtrie.internal.bucket-put",
    ),
    ("hashtrie.ht-keeps-stored-keys", "hashtrie.internal.put"),
    (
        "hashtrie.ht-keeps-stored-keys",
        "hashtrie.internal.put-here",
    ),
    ("hashtrie.ht-keeps-stored-keys", "hashtrie.internal.put-in"),
    (
        "hashtrie.ht-keeps-stored-keys",
        "hashtrie.internal.trie-put",
    ),
    (
        "hashtrie.ht-removal-is-canonical",
        "hashtrie.internal.bucket-of",
    ),
    (
        "hashtrie.ht-removal-is-canonical",
        "hashtrie.internal.bucket-remove",
    ),
    (
        "hashtrie.ht-removal-is-canonical",
        "hashtrie.internal.chunk",
    ),
    (
        "hashtrie.ht-removal-is-canonical",
        "hashtrie.internal.chunks",
    ),
    (
        "hashtrie.ht-removal-is-canonical",
        "hashtrie.internal.collapse",
    ),
    (
        "hashtrie.ht-removal-is-canonical",
        "hashtrie.internal.remove",
    ),
    (
        "hashtrie.ht-removal-is-canonical",
        "hashtrie.internal.remove-in",
    ),
    (
        "hashtrie.ht-removal-is-canonical",
        "hashtrie.internal.trie-remove",
    ),
    ("heap.ops-stay-valid", "heap.internal.merge"),
    ("heap.ops-stay-valid", "heap.internal.merge-all"),
    ("heap.ops-stay-valid", "heap.internal.node"),
    (
        "http.internal.parser-examples-hold",
        "http.internal.chunk-size",
    ),
    ("http.internal.parser-examples-hold", "http.internal.fields"),
    (
        "http.internal.parser-examples-hold",
        "http.internal.framing",
    ),
    ("http.internal.parser-examples-hold", "http.internal.sized"),
    ("http.internal.parser-examples-hold", "http.internal.eof"),
    (
        "http.internal.parser-examples-hold",
        "http.internal.headers",
    ),
    (
        "http.internal.parser-examples-hold",
        "http.internal.parse-head",
    ),
    ("http.internal.parser-examples-hold", "http.internal.step"),
    (
        "http.internal.parser-examples-hold",
        "http.internal.body-step",
    ),
    (
        "http.internal.parser-examples-hold",
        "http.internal.te-framing",
    ),
    ("http.internal.parser-agrees", "http.internal.body-step"),
    ("http.internal.parser-agrees", "http.internal.chunk-size"),
    ("http.internal.parser-agrees", "http.internal.drop-cr"),
    ("http.internal.parser-agrees", "http.internal.eof"),
    ("http.internal.parser-agrees", "http.internal.fields"),
    ("http.internal.parser-agrees", "http.internal.finish"),
    ("http.internal.parser-agrees", "http.internal.framing"),
    ("http.internal.parser-agrees", "http.internal.headers"),
    ("http.internal.parser-agrees", "http.internal.parse-head"),
    ("http.internal.parser-agrees", "http.internal.run"),
    ("http.internal.parser-agrees", "http.internal.sized"),
    ("http.internal.parser-agrees", "http.internal.step"),
    ("http.internal.parser-agrees", "http.internal.te-framing"),
    ("http.internal.req-examples-hold", "http.internal.req-head"),
    ("http.internal.req-examples-hold", "http.internal.req-run"),
    ("http.internal.req-examples-hold", "http.internal.req-step"),
    (
        "http.internal.requests-parse-back",
        "http.internal.body-step",
    ),
    (
        "http.internal.requests-parse-back",
        "http.internal.req-framing",
    ),
    ("http.internal.requests-parse-back", "http.internal.req-run"),
    (
        "http.internal.requests-parse-back",
        "http.internal.req-step",
    ),
    (
        "http.internal.chunked-requests-parse-back",
        "http.internal.req-step",
    ),
    (
        "http.internal.any-matches-every-method",
        "http.internal.allow",
    ),
    (
        "http.internal.any-matches-every-method",
        "http.internal.best",
    ),
    (
        "http.internal.any-matches-every-method",
        "http.internal.route-key",
    ),
    (
        "http.internal.any-matches-every-method",
        "http.internal.path-segs",
    ),
    (
        "http.internal.any-matches-every-method",
        "http.internal.select",
    ),
    (
        "http.internal.exact-beats-empty-rest",
        "http.internal.allow",
    ),
    ("http.internal.exact-beats-empty-rest", "http.internal.best"),
    (
        "http.internal.exact-beats-empty-rest",
        "http.internal.route-key",
    ),
    (
        "http.internal.exact-beats-empty-rest",
        "http.internal.path-segs",
    ),
    (
        "http.internal.exact-beats-empty-rest",
        "http.internal.select",
    ),
    ("http.internal.handlers-mix", "http.internal.allow"),
    ("http.internal.handlers-mix", "http.internal.best"),
    ("http.internal.handlers-mix", "http.internal.route-key"),
    ("http.internal.handlers-mix", "http.internal.path-segs"),
    ("http.internal.handlers-mix", "http.internal.select"),
    (
        "http.internal.head-falls-back-to-get",
        "http.internal.allow",
    ),
    ("http.internal.head-falls-back-to-get", "http.internal.best"),
    (
        "http.internal.head-falls-back-to-get",
        "http.internal.route-key",
    ),
    (
        "http.internal.head-falls-back-to-get",
        "http.internal.path-segs",
    ),
    (
        "http.internal.head-falls-back-to-get",
        "http.internal.select",
    ),
    (
        "http.internal.leftmost-segment-decides",
        "http.internal.allow",
    ),
    (
        "http.internal.leftmost-segment-decides",
        "http.internal.best",
    ),
    (
        "http.internal.leftmost-segment-decides",
        "http.internal.route-key",
    ),
    (
        "http.internal.leftmost-segment-decides",
        "http.internal.path-segs",
    ),
    (
        "http.internal.leftmost-segment-decides",
        "http.internal.select",
    ),
    ("http.internal.literal-beats-param", "http.internal.allow"),
    ("http.internal.literal-beats-param", "http.internal.best"),
    (
        "http.internal.literal-beats-param",
        "http.internal.route-key",
    ),
    (
        "http.internal.literal-beats-param",
        "http.internal.path-segs",
    ),
    ("http.internal.literal-beats-param", "http.internal.select"),
    (
        "http.internal.methods-filter-before-precedence",
        "http.internal.allow",
    ),
    (
        "http.internal.methods-filter-before-precedence",
        "http.internal.best",
    ),
    (
        "http.internal.methods-filter-before-precedence",
        "http.internal.route-key",
    ),
    (
        "http.internal.methods-filter-before-precedence",
        "http.internal.path-segs",
    ),
    (
        "http.internal.methods-filter-before-precedence",
        "http.internal.select",
    ),
    (
        "http.internal.mount-keeps-global-precedence",
        "http.internal.allow",
    ),
    (
        "http.internal.mount-keeps-global-precedence",
        "http.internal.best",
    ),
    (
        "http.internal.mount-keeps-global-precedence",
        "http.internal.route-key",
    ),
    (
        "http.internal.mount-keeps-global-precedence",
        "http.internal.path-segs",
    ),
    (
        "http.internal.mount-keeps-global-precedence",
        "http.internal.select",
    ),
    ("http.internal.mount-keeps-global-precedence", "http.mount"),
    ("http.internal.mount-prefixes", "http.internal.allow"),
    ("http.internal.mount-prefixes", "http.internal.best"),
    ("http.internal.mount-prefixes", "http.internal.route-key"),
    ("http.internal.mount-prefixes", "http.internal.path-segs"),
    ("http.internal.mount-prefixes", "http.internal.select"),
    ("http.internal.mount-prefixes", "http.mount"),
    (
        "http.internal.mount-root-is-the-prefix",
        "http.internal.allow",
    ),
    (
        "http.internal.mount-root-is-the-prefix",
        "http.internal.best",
    ),
    (
        "http.internal.mount-root-is-the-prefix",
        "http.internal.route-key",
    ),
    (
        "http.internal.mount-root-is-the-prefix",
        "http.internal.path-segs",
    ),
    (
        "http.internal.mount-root-is-the-prefix",
        "http.internal.select",
    ),
    ("http.internal.mount-root-is-the-prefix", "http.mount"),
    ("http.internal.no-match-is-404", "http.internal.allow"),
    ("http.internal.no-match-is-404", "http.internal.best"),
    ("http.internal.no-match-is-404", "http.internal.route-key"),
    ("http.internal.no-match-is-404", "http.internal.path-segs"),
    ("http.internal.no-match-is-404", "http.internal.select"),
    (
        "http.internal.only-slash-paths-match",
        "http.internal.allow",
    ),
    ("http.internal.only-slash-paths-match", "http.internal.best"),
    (
        "http.internal.only-slash-paths-match",
        "http.internal.route-key",
    ),
    (
        "http.internal.only-slash-paths-match",
        "http.internal.path-segs",
    ),
    (
        "http.internal.only-slash-paths-match",
        "http.internal.select",
    ),
    ("http.internal.param-beats-rest", "http.internal.allow"),
    ("http.internal.param-beats-rest", "http.internal.best"),
    ("http.internal.param-beats-rest", "http.internal.route-key"),
    ("http.internal.param-beats-rest", "http.internal.path-segs"),
    ("http.internal.param-beats-rest", "http.internal.select"),
    (
        "http.internal.params-are-captured-and-decoded",
        "http.internal.allow",
    ),
    (
        "http.internal.params-are-captured-and-decoded",
        "http.internal.best",
    ),
    (
        "http.internal.params-are-captured-and-decoded",
        "http.internal.route-key",
    ),
    (
        "http.internal.params-are-captured-and-decoded",
        "http.internal.path-segs",
    ),
    (
        "http.internal.params-are-captured-and-decoded",
        "http.internal.select",
    ),
    (
        "http.internal.ties-go-to-declaration-order",
        "http.internal.allow",
    ),
    (
        "http.internal.ties-go-to-declaration-order",
        "http.internal.best",
    ),
    (
        "http.internal.ties-go-to-declaration-order",
        "http.internal.route-key",
    ),
    (
        "http.internal.ties-go-to-declaration-order",
        "http.internal.path-segs",
    ),
    (
        "http.internal.ties-go-to-declaration-order",
        "http.internal.select",
    ),
    ("http.internal.wrong-method-is-405", "http.internal.allow"),
    ("http.internal.wrong-method-is-405", "http.internal.best"),
    (
        "http.internal.wrong-method-is-405",
        "http.internal.route-key",
    ),
    (
        "http.internal.wrong-method-is-405",
        "http.internal.path-segs",
    ),
    ("http.internal.wrong-method-is-405", "http.internal.select"),
    ("http.internal.wrap-is-associative", "http.wrap"),
    ("http.internal.timeout-answers-504", "http.timeout-each"),
    (
        "http.internal.keep-alive-answers-each-request",
        "http.internal.serve-conn",
    ),
    (
        "http.internal.bad-requests-close-without-the-handler",
        "http.internal.serve-conn",
    ),
    ("http.internal.http-1-0-closes", "http.internal.serve-conn"),
    (
        "http.internal.pipelined-requests-in-order",
        "http.internal.serve-conn",
    ),
    (
        "http.internal.continue-comes-first",
        "http.internal.serve-conn",
    ),
    ("http.internal.timeouts-are-408", "http.internal.serve-conn"),
    ("http.internal.faults-are-500s", "http.internal.serve-conn"),
    (
        "http.internal.connection-examples",
        "http.internal.serve-conn",
    ),
    (
        "http.internal.keep-alive-answers-each-request",
        "http.internal.answer",
    ),
    ("http.internal.timeouts-are-408", "http.internal.answer"),
    ("http.internal.faults-are-500s", "http.internal.answer"),
    ("http.internal.connection-examples", "http.internal.answer"),
    (
        "http.internal.bad-requests-close-without-the-handler",
        "http.internal.request-loop",
    ),
    (
        "http.internal.continue-comes-first",
        "http.internal.request-loop",
    ),
    (
        "http.internal.timeouts-are-408",
        "http.internal.request-loop",
    ),
    (
        "http.internal.connection-examples",
        "http.internal.request-loop",
    ),
    ("http.internal.connection-examples", "http.internal.refuse"),
    (
        "http.internal.connection-examples",
        "http.internal.write-plan",
    ),
    (
        "http.internal.request-time-starts-at-the-first-byte",
        "http.internal.serve-conn",
    ),
    (
        "http.internal.request-time-starts-at-the-first-byte",
        "http.internal.answer",
    ),
    (
        "http.internal.request-time-starts-at-the-first-byte",
        "http.internal.request-loop",
    ),
    (
        "http.internal.write-failures-close",
        "http.internal.serve-conn",
    ),
    ("http.internal.write-failures-close", "http.internal.answer"),
    (
        "http.internal.write-failures-close",
        "http.internal.request-loop",
    ),
    (
        "http.internal.write-failures-close",
        "http.internal.write-plan",
    ),
    (
        "http.internal.stop-spares-requests-in-flight",
        "http.internal.serve-conn",
    ),
    (
        "http.internal.stop-spares-requests-in-flight",
        "http.internal.request-loop",
    ),
    (
        "http.internal.a-stop-during-the-handler-closes-after-it",
        "http.internal.answer",
    ),
    (
        "http.internal.chunked-responses-parse-back",
        "http.internal.send-pieces",
    ),
    (
        "http.internal.chunked-responses-parse-back",
        "http.internal.send-body",
    ),
    (
        "http.internal.a-fault-mid-stream-has-no-terminator",
        "http.internal.send-pieces",
    ),
    ("http.internal.stream-examples", "http.internal.send-pieces"),
    ("http.internal.stream-examples", "http.internal.send-body"),
    ("http.internal.stream-examples", "http.internal.write-plan"),
    (
        "http.internal.a-failed-write-stops-the-stream",
        "http.internal.send-pieces",
    ),
    (
        "http.internal.send-pieces-says-whole",
        "http.internal.send-pieces",
    ),
    (
        "http.internal.send-pieces-says-whole",
        "http.internal.send-body",
    ),
    ("http.internal.closing-lingers", "http.internal.serve-conn"),
    (
        "http.internal.closing-lingers",
        "http.internal.request-loop",
    ),
    (
        "http.internal.a-body-marks-busy-once",
        "http.internal.request-loop",
    ),
    (
        "http.internal.a-body-marks-busy-once",
        "http.internal.serve-conn",
    ),
    (
        "http.internal.http-test-is-well-formed",
        "http.internal.plan",
    ),
    (
        "http.internal.http-test-is-well-formed",
        "http.internal.answer",
    ),
    (
        "http.internal.any-response-is-well-formed",
        "http.internal.plan",
    ),
    (
        "http.internal.keep-alive-answers-each-request",
        "http.internal.send-body",
    ),
    ("http.internal.respond-matches-plain", "http.http-handler"),
    (
        "http.internal.respond-matches-plain",
        "http.internal.respond-feed",
    ),
    (
        "http.internal.respond-matches-plain",
        "http.internal.respond-header",
    ),
    (
        "http.internal.respond-matches-plain",
        "http.internal.respond-status",
    ),
    (
        "http.internal.respond-matches-plain",
        "http.internal.respond-body",
    ),
    (
        "http.internal.respond-finish-ends-the-body",
        "http.http-handler",
    ),
    (
        "http.internal.respond-finish-ends-the-body",
        "http.internal.respond-feed",
    ),
    ("http.internal.respond-examples", "http.http-handler"),
    (
        "http.internal.respond-examples",
        "http.internal.respond-feed",
    ),
    (
        "http.internal.respond-examples",
        "http.internal.respond-header",
    ),
    (
        "http.internal.respond-producer-examples",
        "http.http-handler",
    ),
    (
        "http.internal.respond-producer-examples",
        "http.internal.respond-feed",
    ),
    (
        "http.internal.respond-timeout-covers-the-head",
        "http.http-handler",
    ),
    (
        "http.internal.respond-timeout-covers-the-head",
        "http.internal.respond-feed",
    ),
    ("http.internal.url-examples", "http.internal.authority"),
    ("http.internal.url-examples", "http.internal.default-port"),
    ("http.internal.url-examples", "http.internal.has-scheme"),
    ("http.internal.url-examples", "http.internal.remove-dots"),
    ("http.internal.url-examples", "http.internal.host-port"),
    ("http.internal.url-examples", "http.internal.make-url"),
    ("http.internal.url-examples", "http.internal.normalized"),
    ("http.internal.url-examples", "http.internal.parse-absolute"),
    ("http.internal.url-examples", "http.internal.parts"),
    ("http.internal.url-examples", "http.internal.resolve-from"),
    ("http.internal.url-examples", "http.internal.scheme-name"),
    ("http.internal.url-examples", "http.internal.scheme-text?"),
    ("http.internal.url-examples", "http.internal.target"),
    ("http.internal.url-examples", "http.internal.url-of"),
    ("http.internal.urls-agree", "http.internal.authority"),
    ("http.internal.urls-agree", "http.internal.has-scheme"),
    ("http.internal.urls-agree", "http.internal.host-port"),
    ("http.internal.urls-agree", "http.internal.make-url"),
    ("http.internal.urls-agree", "http.internal.merge"),
    ("http.internal.urls-agree", "http.internal.normalized"),
    ("http.internal.urls-agree", "http.internal.parse-absolute"),
    ("http.internal.urls-agree", "http.internal.remove-dots"),
    ("http.internal.urls-agree", "http.internal.resolve-from"),
    ("http.internal.urls-agree", "http.internal.split-target"),
    ("http.internal.urls-agree", "http.internal.target"),
    ("int.pow-is-repeated-multiplication", "int.internal.pow-up"),
    ("json.bad-path-composes", "json.internal.bad-arr"),
    ("json.bad-path-composes", "json.internal.bad-obj"),
    ("json.parse-array-depth", "json.internal.elems"),
    ("json.parse-array-depth", "json.internal.members"),
    ("json.parse-array-depth", "json.internal.value"),
    ("json.parse-object-depth", "json.internal.elems"),
    ("json.parse-object-depth", "json.internal.members"),
    ("json.parse-object-depth", "json.internal.value"),
    ("json.parse-fixtures", "json.internal.elems"),
    ("json.parse-fixtures", "json.internal.end?"),
    ("json.parse-fixtures", "json.internal.escape"),
    ("json.parse-fixtures", "json.internal.exponent"),
    ("json.parse-fixtures", "json.internal.float-at"),
    ("json.parse-fixtures", "json.internal.number-rest"),
    ("json.parse-fixtures", "json.internal.hex4"),
    ("json.parse-fixtures", "json.internal.members"),
    ("json.parse-fixtures", "json.internal.negated"),
    ("json.parse-fixtures", "json.internal.number"),
    ("json.parse-fixtures", "json.internal.str-go"),
    ("json.parse-fixtures", "json.internal.value"),
    ("json.parse-fixtures", "json.internal.word"),
    ("json.parse-round-trips", "json.internal.elems"),
    ("json.parse-round-trips", "json.internal.end?"),
    ("json.parse-round-trips", "json.internal.escape"),
    ("json.parse-round-trips", "json.internal.exponent"),
    ("json.parse-round-trips", "json.internal.float-at"),
    ("json.parse-round-trips", "json.internal.number-rest"),
    ("json.parse-round-trips", "json.internal.hex4"),
    ("json.parse-round-trips", "json.internal.members"),
    ("json.parse-round-trips", "json.internal.negated"),
    ("json.parse-round-trips", "json.internal.number"),
    ("json.parse-round-trips", "json.internal.str-go"),
    ("json.parse-round-trips", "json.internal.value"),
    ("json.parse-round-trips", "json.internal.word"),
    ("json.pretty-is-model", "json.internal.pretty"),
    ("json.pretty-is-model", "json.internal.pretty-arr"),
    ("json.pretty-is-model", "json.internal.pretty-kv"),
    ("json.pretty-is-model", "json.internal.pretty-obj"),
    ("json.print-is-model", "json.internal.emit"),
    ("json.print-is-model", "json.internal.emit-arr"),
    ("json.print-is-model", "json.internal.emit-kv"),
    ("json.print-is-model", "json.internal.emit-obj"),
    ("json.quote-is-model", "json.internal.quote-go"),
    ("json.quote-is-model", "json.internal.quoted"),
    ("list.chunks-are-sized", "list.internal.chunks-go"),
    (
        "list.enumerate-is-zip-range",
        "list.internal.enumerate-from",
    ),
    ("list.group-by-is-runs", "list.internal.group-go"),
    ("list.group-by-keeps-first-key", "list.internal.group-go"),
    ("list.windows-is-model", "list.internal.windows-go"),
    ("map.internal.ops-stay-valid", "map.internal.balance"),
    ("map.internal.ops-stay-valid", "map.internal.glue"),
    ("map.internal.ops-stay-valid", "map.internal.heavy"),
    ("map.internal.ops-stay-valid", "map.internal.min-view"),
    ("map.internal.ops-stay-valid", "map.internal.node"),
    ("map.internal.ops-stay-valid", "map.internal.rotate-l"),
    ("map.internal.ops-stay-valid", "map.internal.rotate-r"),
    // map-to-list is (internal.to-list (Nil) m): the walk is mutated here (A10).
    ("map.internal.ops-stay-valid", "map.internal.to-list"),
    ("map.internal.walks-agree", "map.internal.keys"),
    ("map.internal.walks-agree", "map.internal.values"),
    ("map.map-update-keeps-stored-key", "map.map-update"),
    ("path.parts-examples", "path.internal.drop-empty"),
    ("path.parts-examples", "path.internal.rev-parts"),
    ("queue.agrees-with-a-list", "queue.internal.check"),
    ("queue.agrees-with-a-list", "queue.internal.halves"),
    ("string.join-is-model", "string.internal.concat"),
    ("string.join-is-model", "string.internal.pairs"),
    ("string.lines-is-model", "string.internal.lines-go"),
    ("string.split-is-model", "string.internal.split-go"),
    (
        "string.string-find-is-first-boundary",
        "string.internal.find-from",
    ),
    (
        "string.trims-drop-only-spaces",
        "string.internal.drop-spaces",
    ),
    ("task.first-of-shortest-wins", "task.internal.race-all"),
    ("task.par-map-keeps-input-order", "task.internal.drain"),
    ("task.worker-pool-runs-n-workers", "task.internal.start"),
];

/// Subjects, relative to `lib.std.`, where no mutant runs (nothing to mutate), with the reason
/// (plan A14). Any other subject with no mutant run fails the gate.
const NO_MUTANTS: &[(&str, &str)] = &[
    (
        "bytes.bytes-concat",
        "(internal.concat bs): nothing to mutate; the algorithm is internal.concat and \
         internal.pairs, mutated through concat-is-fold (LAW_TARGETS)",
    ),
    (
        "fs.walk-dir",
        "a match on (internal.walk dir (Nil)) that sorts the Ok side: no literal, condition or \
         operator, and every variable swap changes its type; the walk is internal.walk and \
         internal.entries, mutated through walk-lists-every-file and walk-reports-errors \
         (LAW_TARGETS)",
    ),
    (
        "hashmap.hm-clear",
        "a ref-set! of a fresh empty table: no literal, condition or operator, and its two \
         argument swaps change its type",
    ),
    (
        "hashmap.hm-from-list",
        "a fold of hm-put over the list into hm-new: no literal, condition or operator, and \
         every variable or argument swap changes its type; hm-put has a spec",
    ),
    (
        "hashmap.hm-new",
        "(internal.new-with internal.keys): nothing to mutate; the table is \
         internal.empty-table's, checked by the specs and laws that call internal.valid",
    ),
    (
        "hashmap.hm-size",
        "a match that returns the table's live count: no literal, condition or operator, and \
         its one variable swap changes its type; the count is checked by internal.valid",
    ),
    (
        "list.dedup",
        "the keys of (group-by (fn (x) x) xs): no literal, condition or operator, and every \
         variable or argument swap changes its type; the algorithm is internal.group-go, \
         mutated through group-by-is-runs and group-by-keeps-first-key (LAW_TARGETS)",
    ),
    (
        "list.sort-by",
        "decorate, merge-sort, undecorate: no literal, condition or operator, and every variable \
         or argument swap changes its type; the algorithm is internal.merge-sort, which has a spec",
    ),
    (
        "map.map-empty",
        "(MapLeaf): a nullary constructor, nothing to mutate",
    ),
    (
        "map.map-from-list",
        "a fold of map-put from (MapLeaf): no literal, condition or operator, and every \
         variable or argument swap changes its type; map-put has a spec",
    ),
    (
        "map.map-remove",
        "map-update with the constant (None): no literal, condition or operator, and every \
         variable or argument swap changes its type; map-update has a spec",
    ),
    (
        "map.map-to-list",
        "(internal.to-list (Nil) m): no literal, condition or operator, and every argument \
         swap changes its type; the walk is internal.to-list, mutated through ops-stay-valid \
         (LAW_TARGETS)",
    ),
    (
        "map.map-keys",
        "(internal.keys (Nil) m): no literal, condition or operator, and every argument swap \
         changes its type; the walk is internal.keys, mutated through walks-agree (LAW_TARGETS)",
    ),
    (
        "map.map-values",
        "(internal.values (Nil) m): no literal, condition or operator, and every argument \
         swap changes its type; the walk is internal.values, mutated through walks-agree \
         (LAW_TARGETS)",
    ),
    (
        "float.float-e",
        "a Float literal: adequacy has no mutants for one; its value prop pins it",
    ),
    (
        "float.float-epsilon",
        "a Float literal: adequacy has no mutants for one; its value prop pins it",
    ),
    (
        "float.float-pi",
        "a Float literal: adequacy has no mutants for one; its value prop pins it",
    ),
    (
        "fmt.fmt-pad-left",
        "(pad-left width #\\space s): adequacy has no mutant for a Char literal and every \
         argument swap changes a type; std.string's pad-left has its own spec",
    ),
    (
        "fmt.fmt-pad-right",
        "(pad-right width #\\space s): adequacy has no mutant for a Char literal and every \
         argument swap changes a type; std.string's pad-right has its own spec",
    ),
    (
        "hashtrie.ht-from-list",
        "a fold of ht-put from ht-empty: no literal, condition or operator, and every variable or \
         argument swap changes its type; ht-put's path (internal.trie-put, internal.put, …) is \
         mutated through the ht-agrees-* laws (LAW_TARGETS)",
    ),
    (
        "hashtrie.ht-get",
        "(internal.trie-get internal.keys k t): every swap changes a type; the lookup is \
         internal.trie-get, internal.get and internal.get-in, mutated through the ht-agrees-* laws \
         (LAW_TARGETS)",
    ),
    (
        "hashtrie.ht-put",
        "(internal.trie-put internal.keys k v t): every swap changes a type; the insert is \
         internal.trie-put, internal.put and its helpers, mutated through the ht-agrees-* and \
         ht-keeps-stored-keys laws (LAW_TARGETS)",
    ),
    (
        "hashtrie.ht-remove",
        "(internal.trie-remove internal.keys k t): every swap changes a type; the removal is \
         internal.trie-remove, internal.remove and its helpers, mutated through the ht-agrees-* \
         and ht-removal-is-canonical laws (LAW_TARGETS)",
    ),
    (
        "hashtrie.ht-size",
        "a match returning the stored size: no literal, condition or operator, and the only \
         variable swap changes its type",
    ),
    (
        "hashtrie.ht-to-sorted-list",
        "(sort-by internal.key-of (ht-to-list t)): no literal, condition or operator, and every \
         variable or argument swap changes its type; ht-to-list and list.sort-by have specs",
    ),
    (
        "heap.heap-from-list",
        "a fold of internal.inserted from heap-empty: no literal, condition or operator, and \
         every variable or argument swap changes its type; heap-insert has a spec",
    ),
    (
        "heap.heap-from-list-by",
        "a fold of internal.inserted from (heap-empty-by cmp): no literal, condition or \
         operator, and every variable or argument swap changes its type; heap-insert and \
         heap-empty-by have specs",
    ),
    (
        "heap.internal.rebuild",
        "(merge-all cmp (map single (elements t (Nil)))): no literal, condition or operator, \
         and every variable or argument swap changes its type; merge-all is mutated through \
         ops-stay-valid (LAW_TARGETS). elements and single have no spec of their own: \
         elements' mutants (swapping l and r, or the two recursive calls) only reorder the \
         list, which changes only the tie order of the rebuilt heap (heap.Heap caveat (4)), \
         and single is one constructor call whose only mutant is its rank literal",
    ),
    (
        "heap.heap-size",
        "reads the stored size: no literal, condition or operator, nothing to swap",
    ),
    (
        "http.internal.clean-value?",
        "(all internal.value-char? (chars v)): no literal, condition or operator, and no other \
         argument to swap in; value-char? and chars have specs",
    ),
    (
        "http.internal.finish",
        "(HttpResponse s r hs body) from meta's fields: no literal, condition or operator, and \
         every variable swap changes its type; it is a law target so that one added later is \
         mutated",
    ),
    (
        "http.internal.lower",
        "(from-chars (map to-lower (chars s))): no literal, condition or operator, and no other \
         argument to swap in; to-lower and chars have specs",
    ),
    (
        "http.internal.respond-body",
        "(SrvResponse c hs b) from a match that binds c and hs: no literal, condition or \
         operator, and no other field to swap in",
    ),
    (
        "http.internal.respond-status",
        "(SrvResponse c hs b) from a match that binds hs and b: no literal, condition or \
         operator, and no other Int to swap in",
    ),
    (
        "http.req-body",
        "takes the body field of a match that binds only it: no literal, condition or \
         operator, and no other Bytes to swap in",
    ),
    (
        "http.req-header",
        "(header-get name (req-headers req)): no literal, condition or operator, and every \
         argument swap changes its type; header-get and req-headers have specs",
    ),
    (
        "http.req-headers",
        "takes the headers field of a match that binds only it: no literal, condition or \
         operator, and no other list to swap in",
    ),
    (
        "http.req-method",
        "takes the method field of a match that binds only it: no literal, condition or \
         operator, and no other String to swap in",
    ),
    (
        "http.req-param",
        "(internal.first-named name (req-params req)): no literal, condition or operator, and \
         every argument swap changes its type; req-params has a spec and the examples pin the \
         exact, first-match lookup",
    ),
    (
        "http.req-params",
        "takes the params field of a match that binds only it: no literal, condition or \
         operator, and no other list to swap in",
    ),
    (
        "http.req-path",
        "takes the path field of a match that binds only it: no literal, condition or \
         operator, and no other String to swap in",
    ),
    (
        "http.req-peer",
        "takes the peer field of a match that binds only it: no literal, condition or \
         operator, and no other Pair to swap in",
    ),
    (
        "http.req-query",
        "takes the query-pairs field of a match that binds only it: no literal, condition or \
         operator, and no other list to swap in",
    ),
    (
        "http.req-query-get",
        "(internal.first-named name (req-query req)): no literal, condition or operator, and \
         every argument swap changes its type; req-query has a spec and the examples pin the \
         exact, first-match lookup",
    ),
    (
        "http.req-raw-query",
        "takes the raw query field of a match that binds only it: no literal, condition or \
         operator, and no other String to swap in",
    ),
    (
        "http.req-version",
        "takes the minor version field of a match that binds only it: no literal, condition or \
         operator, and no other Int to swap in",
    ),
    (
        "http.resp-headers",
        "takes the headers field of a match that binds only it: no literal, condition or \
         operator, and no other list to swap in",
    ),
    (
        "http.resp-status",
        "takes the status field of a match that binds only it: no literal, condition or \
         operator, and no other Int to swap in",
    ),
    (
        "http.wrap",
        "(fn (outer inner) (fn (h) (outer (inner h)))): no literal, condition or operator, and \
         swapping outer and inner changes the type (their rows differ); the wrap laws pin the \
         order",
    ),
    (
        "http.router-wrap",
        "(HttpRoute m segs (mw h)) for each route: no literal, condition or operator, and \
         every variable swap changes its type; its examples pin that each route's handler is \
         wrapped and the router's 404 is not",
    ),
    (
        "http.routes",
        "(HttpRouter rs): one constructor around the argument, nothing to mutate; the router \
         laws pin declaration order",
    ),
    (
        "http.status",
        "(SrvResponse code (Nil) (BodyFull #x\"\")): a nullary constructor and an empty \
         Bytes literal have no mutants, and no variable swap type-checks",
    ),
    (
        "http.http-test",
        "(internal.answer server-defaults (now-ms unit) (internal.ref-io out) (internal.st-app \
         app) req) over a Ref: an empty Bytes literal has no mutants, now-ms's unit has none, and \
         no variable swap type-checks; the core is internal.answer, mutated under the laws \
         (LAW_TARGETS)",
    ),
    (
        "http.http-test-raw",
        "(internal.serve-conn server-defaults (internal.ref-io out) (internal.st-app app) input) \
         over a Ref: an empty Bytes literal has no mutants and no variable swap type-checks; \
         the core is internal.serve-conn, mutated under the laws (LAW_TARGETS)",
    ),
    (
        "http.write-text",
        "(write (string->bytes s)): no literal, condition or operator, and no other argument to \
         swap in; string->bytes is a builtin and write is http-handler's, whose spec covers it",
    ),
    (
        "net.reader",
        "(NetReader s (ref #x\"\")): an empty Bytes literal has no mutants and no variable or \
         argument swap type-checks",
    ),
    (
        "net.reader-rest",
        "takes the buffer and stores #x\"\": an empty Bytes literal has no mutants and no \
         variable or argument swap type-checks",
    ),
    (
        "result.result-bind",
        "two arms, each using only its own binders: swapping arm bodies leaves a variable \
         unbound and no other operator applies; parametricity fixes the function (an Ok gives \
         no x, an Err gives no a, so Ok v must be (f v) and Err x must stay Err x)",
    ),
    (
        "result.result-map",
        "two arms, each using only its own binders: swapping arm bodies leaves a variable \
         unbound and no other operator applies; parametricity fixes the function (Ok v can \
         only become (Ok (f v)), Err x only (Err x))",
    ),
    (
        "result.result-map-err",
        "two arms, each using only its own binders: swapping arm bodies leaves a variable \
         unbound and no other operator applies; parametricity fixes the function (Ok v can \
         only stay (Ok v), Err x only become (Err (f x)))",
    ),
    (
        "random.random-from-seed",
        "(GenState seed): no literal, condition or operator, nothing to swap",
    ),
    (
        "set.set-add",
        "unwraps the set and calls map-put on its map: no literal, condition or operator, and every variable or argument swap changes its type; map-put has a spec",
    ),
    (
        "set.set-empty",
        "(SetOf map-empty): no literal, condition or operator, nothing to swap",
    ),
    (
        "set.set-from-list",
        "a fold of (fn (acc x) (set-add x acc)) from set-empty: no literal, condition or operator, and every variable or argument swap changes its type; set-add has a spec",
    ),
    (
        "set.set-has",
        "unwraps the set and calls map-has on its map: no literal, condition or operator, and every variable or argument swap changes its type; map-has has a spec",
    ),
    (
        "set.set-remove",
        "unwraps the set and calls map-remove on its map: no literal, condition or operator, and every variable or argument swap changes its type; map-remove has a spec",
    ),
    (
        "set.set-size",
        "unwraps the set and calls map-size on its map: no literal, condition or operator, and every variable or argument swap changes its type; map-size has a spec",
    ),
    (
        "set.set-to-list",
        "unwraps the set and calls map-keys on its map: no literal, condition or operator, and every variable or argument swap changes its type; map-keys has a spec",
    ),
    (
        "regex.match-end",
        "reads one field of the MatchOf (the others are bound as `_`): no literal, condition or \
         operator, and no other variable to swap in",
    ),
    (
        "regex.match-start",
        "reads one field of the MatchOf (the others are bound as `_`): no literal, condition or \
         operator, and no other variable to swap in",
    ),
    (
        "regex.regex-source",
        "reads one field of the RegexOf (the others are bound as `_`): no literal, condition or \
         operator, and no other variable to swap in",
    ),
    (
        "regex.internal.normalize",
        "(merge-ranges (sort rs)): no literal, condition or operator, and no other argument to \
         swap in; merge-ranges has a spec",
    ),
    (
        "regex.internal.expand",
        "joins each piece's text: the arms read different fields, so swapping arm bodies leaves a \
         variable unbound; the only literal is \"\" (no lit.string mutant); every argument swap \
         changes a type",
    ),
    (
        "string.from-int",
        "(show n): no literal, condition or operator, and no other argument to swap in",
    ),
    (
        "string.join",
        "(internal.concat sep parts): no literal, condition or operator, and every variable or \
         argument swap changes its type; the work is internal.concat and internal.pairs, \
         mutated through join-is-model (LAW_TARGETS); pairs has its own spec too",
    ),
    (
        "string.trim-end",
        "(from-chars (reverse (internal.drop-spaces (reverse (chars s))))): no literal, condition \
         or operator, and no other argument to swap in; the walk is internal.drop-spaces, \
         mutated through trims-drop-only-spaces (LAW_TARGETS)",
    ),
    (
        "string.trim-start",
        "(from-chars (internal.drop-spaces (chars s))): no literal, condition or operator, and no \
         other argument to swap in; the walk is internal.drop-spaces, mutated through \
         trims-drop-only-spaces (LAW_TARGETS)",
    ),
    (
        "task.first-of",
        "(internal.race-all ts): nothing to mutate; the algorithm is internal.race-all, \
         mutated through first-of-shortest-wins (LAW_TARGETS)",
    ),
];

/// Std properties allowed a `check.vacuous` warning, relative to `lib.std.`, with the reason
/// (N5a A4). Any other std property with one fails `every_property_passes`.
const VACUOUS_OK: &[(&str, &str)] = &[
    (
        "net.reader/no-stream-without-io",
        "a Stream cannot be generated or made without io, so the spec's one prop is a \
         placeholder example; reader is tested against real sockets (tests/std_net.rs)",
    ),
    (
        "net.reader-rest/no-reader-without-io",
        "no Reader can be made in a property (it holds a Stream), so the spec's one prop is a \
         placeholder example; reader-rest is tested against real sockets (tests/std_net.rs)",
    ),
];

fn dir(sub: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(sub)
}

/// Runs `f` on a thread with the worker's stack: checking needs deep recursion.
fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(alang_mcp::worker::STACK)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap_or_else(|p| std::panic::resume_unwind(p))
}

/// `== NAME` blocks of a `.notes` file (plan A2), names relative to `std.`.
fn parse_notes(file: &Path, text: &str) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("== ") {
            out.push((name.trim().to_string(), String::new()));
        } else if let Some((_, body)) = out.last_mut() {
            body.push_str(line);
            body.push('\n');
        } else if !line.trim().is_empty() {
            panic!("{}: text before the first `== NAME` line", file.display());
        }
    }
    for (_, body) in &mut out {
        *body = body.trim().to_string();
    }
    out
}

/// The bundle `std-src/` builds: every module defined into an empty image (under `std.`), its
/// notes added, packed as `std` with the version in `std/lib.toml`.
fn build_bundle() -> Bundle {
    build_std().1
}

/// `build_bundle`, with the codebase it was built in (names under `std.`).
fn build_std() -> (Codebase, Bundle) {
    let src = dir("std-src");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&src)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    files.sort();
    for p in &files {
        let ext = p.extension().and_then(|e| e.to_str());
        assert!(
            matches!(ext, Some("al" | "notes")),
            "{}: std-src holds only `.al` and `.notes` files",
            p.display()
        );
    }
    let read = |p: &Path| std::fs::read_to_string(p).unwrap();
    let modules: Vec<String> = files
        .iter()
        .filter(|p| p.extension().is_some_and(|e| e == "al"))
        .map(|p| read(p))
        .collect();
    let mut cb = Codebase::open_in_memory().unwrap();
    let refs: Vec<&str> = modules.iter().map(String::as_str).collect();
    cb.define_batches(&refs)
        .unwrap_or_else(|ds| panic!("std-src does not define: {ds:#?}"));
    for p in files
        .iter()
        .filter(|p| p.extension().is_some_and(|e| e == "notes"))
    {
        for (name, text) in parse_notes(p, &read(p)) {
            cb.note_add(&format!("std.{name}"), &text)
                .unwrap_or_else(|d| panic!("{}: note on `{name}`: {d:?}", p.display()));
        }
    }
    let manifest = Manifest::parse(&read(&dir("std/lib.toml"))).unwrap();
    let mut b = cb
        .pack("std", Some("std"), Some(&manifest.version))
        .unwrap_or_else(|ds| panic!("std does not pack: {ds:#?}"));
    for set in &mut b.notes {
        for n in &mut set.notes {
            n.created = CREATED.into();
        }
    }
    (cb, b)
}

/// A fresh image with the embedded std installed, as `Worker::open` makes one.
fn image() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    c
}

/// Evaluates `expr` in `c` under `cfg` and returns the value's text (the shape of
/// `std_net.rs`'s `value`; N5a A26). Panics unless the outcome is a value.
fn eval_in(c: &Codebase, expr: &str, cfg: &Config) -> String {
    match alang_interp::eval(c, expr, cfg)
        .unwrap_or_else(|ds| panic!("{expr}: {ds:#?}"))
        .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{expr}: {o:?}"),
    }
}

/// `eval_in` under the default eval budget, in a fresh std image with `defs` defined (none if
/// empty), on the worker's stack (N5a A26).
fn eval_std(defs: &str, expr: &str) -> String {
    let (defs, expr) = (defs.to_string(), expr.to_string());
    big_stack(move || {
        let mut c = image();
        if !defs.is_empty() {
            c.define(&defs)
                .unwrap_or_else(|ds| panic!("{defs}: {ds:#?}"));
        }
        eval_in(&c, &expr, &Config::default())
    })
}

fn rel(name: &str) -> &str {
    name.strip_prefix("lib.std.").unwrap_or(name)
}

/// Whether type text `t` has effect label `label` (labels are lowercase words in rows).
fn has_label(t: &str, label: &str) -> bool {
    t.split(|c: char| !(c.is_alphanumeric() || c == '-'))
        .any(|w| w == label)
}

/// Exported terms: under `lib.std.`, with no `internal` segment.
fn exported_terms(c: &Codebase) -> Vec<Item> {
    c.ls("lib.std.")
        .unwrap()
        .into_iter()
        .filter(|i| i.kind == Kind::Term && !i.name.split('.').any(|s| s == "internal"))
        .collect()
}

/// The definitions under `lib.std.` that have a spec (spec rows are named `target/prop`, so
/// the targets come from the properties).
fn spec_targets(c: &Codebase) -> BTreeSet<String> {
    c.props()
        .unwrap()
        .into_iter()
        .filter(|p| p.kind == Kind::Spec)
        .filter_map(|p| p.target)
        .filter(|t| t.starts_with("lib.std."))
        .collect()
}

/// The handlers under `lib.std.` with a `conforms` row: their effect's laws, run under them,
/// are their spec.
fn conformance_handlers(c: &Codebase) -> BTreeSet<String> {
    c.conformances()
        .unwrap()
        .into_iter()
        .map(|(_, d)| d.handler)
        .filter(|h| h.starts_with("lib.std."))
        .collect()
}

fn is_shell(c: &Codebase, name: &str) -> bool {
    c.notes(name)
        .unwrap()
        .iter()
        .any(|n| n.text.starts_with("io-shell"))
}

#[test]
fn bundle_matches_sources() {
    let built = big_stack(build_bundle);
    if std::env::var("ALANG_STD_REGEN").as_deref() == Ok("1") {
        alang_mcp::tree::write_bundle(&built, &dir("std")).unwrap();
        eprintln!("regenerated std/; rebuild and re-run without ALANG_STD_REGEN");
        return;
    }
    let embedded = std_bundle();
    assert!(
        built == embedded,
        "std/ is stale: run ALANG_STD_REGEN=1 cargo test -p alang-mcp --test std \
         bundle_matches_sources\n{}",
        bundle_diff(&built, &embedded)
    );
}

/// Public std defs that stay unannotated, each with why its type cannot be written on it.
const UNANNOTATED: &[(&str, &str)] = &[];

/// Whether `source` (one def, as a bundle or `std-src` holds it) is written with a type.
fn has_annotation(source: &str) -> bool {
    let b = alang_syntax::parse_batch(source).unwrap_or_else(|ds| panic!("{source}: {ds:?}"));
    b.forms.iter().any(
        |f| matches!(f, alang_syntax::Form::Top(alang_syntax::TopLevel::Def(d)) if d.ann.is_some()),
    )
}

#[test]
fn every_public_std_def_is_annotated() {
    let missing: Vec<String> = std_bundle()
        .sources
        .iter()
        .filter(|s| s.kind == Kind::Term && !s.name.split('.').any(|seg| seg == "internal"))
        .filter(|s| !UNANNOTATED.iter().any(|(n, _)| *n == s.name))
        .filter(|s| !has_annotation(&s.source))
        .map(|s| s.name.clone())
        .collect();
    assert!(
        missing.is_empty(),
        "run ALANG_STD_ANNOTATE=1 cargo test -p alang-mcp --test std annotate_std_sources -- \
         --ignored, then regenerate std/: {missing:?}"
    );
}

/// `t` with `div` on the rows of its result spine: the definition's own type under an
/// `(assume-total …)`, which takes `div` off only the type others see (plan A11; `par-map`).
/// `div` goes where the checker prints it, after `io`, `st` and `exn`.
fn with_div(t: alang_syntax::Type) -> alang_syntax::Type {
    use alang_syntax::{EffLabel, Type};
    match t {
        Type::Forall(vs, b) => Type::Forall(vs, Box::new(with_div(*b))),
        Type::Fun(args, r) => Type::Fun(
            args,
            Box::new(match *r {
                Type::Eff(mut row, t) => {
                    if !row.labels.iter().any(|l| l.name() == "div") {
                        let at = row
                            .labels
                            .iter()
                            .rposition(|l| matches!(l.name(), "io" | "st" | "exn"))
                            .map_or(0, |i| i + 1);
                        row.labels.insert(at, EffLabel::Builtin("div".into()));
                    }
                    Type::Eff(row, Box::new(with_div(*t)))
                }
                other => with_div(other),
            }),
        ),
        other => other,
    }
}

/// The type to annotate `name` with (Q-2 (a)): its spec's type, else its stored scheme. Both
/// with full names, as stored forms are. An assumed-total definition keeps its `div`
/// (`with_div`): an annotation without it does not check.
fn annotation_for(cb: &Codebase, name: &str) -> (alang_syntax::Type, bool) {
    let (ty, from_spec) = spec_or_scheme(cb, name);
    match cb.stored_source(Kind::Assumption, name).unwrap() {
        Some(_) => (with_div(ty), from_spec),
        None => (ty, from_spec),
    }
}

/// `name`'s spec type, else its scheme as others see it; whether it came from the spec.
fn spec_or_scheme(cb: &Codebase, name: &str) -> (alang_syntax::Type, bool) {
    let (reqs, props) = cb.spec_rows(name).unwrap();
    if let Some(row) = props.first().or(reqs.first()) {
        let src = cb.stored_source(Kind::Spec, &row.name).unwrap().unwrap();
        let forms = alang_syntax::parse_forms(&src).unwrap_or_else(|ds| panic!("{src}: {ds:?}"));
        match forms.into_iter().next() {
            Some(alang_syntax::Form::Spec(s)) => return (s.ty, true),
            other => panic!("`{}`'s source is not a spec: {other:?}", row.name),
        }
    }
    let item = cb
        .ls(name)
        .unwrap()
        .into_iter()
        .find(|i| i.name == name && i.kind == Kind::Term)
        .unwrap();
    let ty = alang_syntax::parse_type(&item.type_text)
        .unwrap_or_else(|d| panic!("`{name}` : {}: {d:?}", item.type_text));
    (ty, false)
}

/// The type text in `annotated` (an `annotated_source` result): the def form's fourth element.
fn annotation_text(annotated: &str) -> String {
    let forms = alang_syntax::read_all(annotated).unwrap();
    for f in forms {
        if let alang_syntax::Sexpr::List(xs) = &f
            && matches!(xs.first(), Some(alang_syntax::Sexpr::Symbol(s)) if s == "def")
        {
            assert!(
                matches!(xs.get(2), Some(alang_syntax::Sexpr::Symbol(s)) if s == ":"),
                "no annotation in {annotated}"
            );
            return xs[3].to_string();
        }
    }
    panic!("no def in {annotated}");
}

/// Inserts ` : TYPE` after the first `(def SHORT` (at a line start, whole token) in `src` that
/// has no annotation yet. Whether it did.
fn insert_annotation(src: &mut String, short: &str, ty: &str) -> bool {
    let pat = format!("(def {short}");
    let mut from = 0;
    while let Some(i) = src[from..].find(&pat) {
        let at = from + i;
        let end = at + pat.len();
        from = end;
        let line_start = at == 0 || src.as_bytes()[at - 1] == b'\n';
        let next = src[end..].chars().next();
        if !line_start || !next.is_some_and(char::is_whitespace) {
            continue;
        }
        if src[end..].trim_start().starts_with(": ") {
            return false;
        }
        src.insert_str(end, &format!(" : {ty}"));
        return true;
    }
    false
}

/// Writes each public std def's type into `std-src/` (C6 spec §6), skipping those already
/// annotated or listed in UNANNOTATED. Regenerate `std/` afterwards (ALANG_STD_REGEN=1).
/// `ALANG_STD_ANNOTATE_INTERNAL=http.internal.step,…` (names relative to `lib.std.`) also
/// annotates those internals: an unannotated adequacy target whose mutant changes its inferred
/// type strands its annotated callers in todo (adequacy.stuck_in_todo).
#[test]
#[ignore]
fn annotate_std_sources() {
    if std::env::var("ALANG_STD_ANNOTATE").as_deref() != Ok("1") {
        eprintln!("set ALANG_STD_ANNOTATE=1 to annotate std-src/");
        return;
    }
    let (cb, _) = big_stack(build_std);
    let src = dir("std-src");
    // (namespace, path, text) of every module.
    let mut modules: Vec<(String, PathBuf, String)> = std::fs::read_dir(&src)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "al"))
        .map(|p| {
            let text = std::fs::read_to_string(&p).unwrap();
            let ns = text
                .lines()
                .find_map(|l| l.strip_prefix("(namespace "))
                .and_then(|l| l.strip_suffix(')'))
                .unwrap_or_else(|| panic!("{}: no (namespace …)", p.display()))
                .to_string();
            (ns, p, text)
        })
        .collect();
    let mut annotated = 0;
    let mut from_scheme = Vec::new();
    let mut with_div_defs = Vec::new();
    let internal: Vec<String> = std::env::var("ALANG_STD_ANNOTATE_INTERNAL")
        .map(|v| v.split(',').map(|n| format!("std.{n}")).collect())
        .unwrap_or_default();
    for item in cb.ls("std.").unwrap() {
        let name = &item.name;
        if item.kind != Kind::Term
            || (name.split('.').any(|s| s == "internal") && !internal.contains(name))
            || UNANNOTATED.iter().any(|(n, _)| format!("std.{n}") == *name)
        {
            continue;
        }
        let stored = cb.stored_source(Kind::Term, name).unwrap().unwrap();
        if has_annotation(&stored) {
            continue;
        }
        let (ty, from_spec) = annotation_for(&cb, name);
        if cb.stored_source(Kind::Assumption, name).unwrap().is_some() {
            with_div_defs.push(name.clone());
        }
        let text = annotation_text(&cb.annotated_source(name, &ty).unwrap());
        let (ns, path, module) = modules
            .iter_mut()
            .filter(|(ns, _, _)| name.starts_with(&format!("{ns}.")))
            .max_by_key(|(ns, _, _)| ns.len())
            .unwrap_or_else(|| panic!("`{name}`: no module"));
        let short = &name[ns.len() + 1..];
        assert!(
            insert_annotation(module, short, &text),
            "`{name}`: no unannotated `(def {short}` in {}",
            path.display()
        );
        if !from_spec {
            from_scheme.push(name.clone());
        }
        annotated += 1;
    }
    for (_, path, text) in &modules {
        std::fs::write(path, text).unwrap();
    }
    eprintln!(
        "annotated {annotated} defs; from the stored scheme (no spec): {from_scheme:?}; \
         assumed total, with div: {with_div_defs:?}"
    );
}

/// What differs between the bundle `std-src/` builds and the embedded one: the names whose
/// sources or note sets differ (or exist on one side only), and both manifests.
fn bundle_diff(built: &Bundle, embedded: &Bundle) -> String {
    fn differing<T: PartialEq>(a: &[T], b: &[T], key: impl Fn(&T) -> String) -> Vec<String> {
        let keys: BTreeSet<String> = a.iter().chain(b).map(&key).collect();
        keys.into_iter()
            .filter(|k| {
                let in_a = a.iter().find(|x| key(x) == *k);
                let in_b = b.iter().find(|x| key(x) == *k);
                in_a != in_b
            })
            .collect()
    }
    let src_key = |s: &alang_store::Source| format!("{} {}", s.kind.as_str(), s.name);
    let note_key = |n: &alang_store::NoteSet| format!("{} {}", n.kind.as_str(), n.name);
    format!(
        "sources differing: {:?}\nnote sets differing: {:?}\nmanifest built:    {:?}\n\
         manifest embedded: {:?}\ndeps equal: {}",
        differing(&built.sources, &embedded.sources, src_key),
        differing(&built.notes, &embedded.notes, note_key),
        built.manifest,
        embedded.manifest,
        built.deps == embedded.deps,
    )
}

#[test]
fn the_version_is_the_manifests() {
    let c = image();
    let v = std_bundle().manifest.version;
    let src = c
        .stored_source(Kind::Term, "lib.std.version")
        .unwrap()
        .unwrap();
    assert_eq!(src, format!("(def lib.std.version : String \"{v}\")"));
}

/// L1 makes Map and Set opaque, which changes std's API (A11).
#[test]
fn the_version_is_the_manifest_version() {
    assert_eq!(std_bundle().manifest.version, "0.13.1");
}

/// Map and Set are opaque, generated through their from-list and compared through their
/// to-list (L1 spec §7); so is std.random's Gen, generated through random-from-seed and compared
/// through its state, std.queue's Queue, through queue-from-list and queue-to-list, and
/// std.heap's Heap, through heap-from-list and heap-to-sorted (N5a A18), and std.hashtrie's
/// HashTrie, through ht-from-list and ht-to-sorted-list (N5b B19).
#[test]
fn std_opaque_types_are_opaque() {
    let env = image().env().unwrap();
    for (t, f, g) in [
        (
            "lib.std.map.Map",
            "lib.std.map.map-from-list",
            "lib.std.map.map-to-list",
        ),
        (
            "lib.std.set.Set",
            "lib.std.set.set-from-list",
            "lib.std.set.set-to-list",
        ),
        (
            "lib.std.random.Gen",
            "lib.std.random.random-from-seed",
            "lib.std.random.internal.state",
        ),
        (
            "lib.std.queue.Queue",
            "lib.std.queue.queue-from-list",
            "lib.std.queue.queue-to-list",
        ),
        (
            "lib.std.heap.Heap",
            "lib.std.heap.heap-from-list",
            "lib.std.heap.heap-to-sorted",
        ),
        (
            "lib.std.hashtrie.HashTrie",
            "lib.std.hashtrie.ht-from-list",
            "lib.std.hashtrie.ht-to-sorted-list",
        ),
    ] {
        let d = env.data(t).unwrap_or_else(|| panic!("no {t}"));
        assert!(d.opaque, "{t}");
        assert_eq!(
            ViaRole::Generate.function_for(d, t).as_deref(),
            Some(f),
            "{t}"
        );
        assert_eq!(
            ViaRole::Canonical.function_for(d, t).as_deref(),
            Some(g),
            "{t}"
        );
    }
    // std.regex's Regex is opaque with a canonical view and no generate-via (compiling can fail).
    let d = env.data("lib.std.regex.Regex").expect("no Regex");
    assert!(d.opaque);
    assert_eq!(
        ViaRole::Generate.function_for(d, "lib.std.regex.Regex"),
        None
    );
    assert_eq!(
        ViaRole::Canonical
            .function_for(d, "lib.std.regex.Regex")
            .as_deref(),
        Some("lib.std.regex.regex-source")
    );
    // std.heap's tree and order, std.http's Server, std.regex's Match, std.hashmap's types and
    // std.hashtrie's node and key types are opaque with no via options: no property takes one (a
    // HashMap holds functions, N5b Q1).
    for t in [
        "lib.std.hashmap.HashMap",
        "lib.std.hashmap.HashSlot",
        "lib.std.hashmap.HashTable",
        "lib.std.hashmap.Keys",
        "lib.std.hashtrie.TrieKeys",
        "lib.std.hashtrie.TrieNode",
        "lib.std.heap.HeapTree",
        "lib.std.heap.HeapOrder",
        "lib.std.http.Server",
        "lib.std.regex.Match",
    ] {
        let d = env.data(t).unwrap_or_else(|| panic!("no {t}"));
        assert!(d.opaque, "{t}");
        assert_eq!(ViaRole::Generate.function_for(d, t), None, "{t}");
        assert_eq!(ViaRole::Canonical.function_for(d, t), None, "{t}");
    }
}

/// Review finding S7: maps (and sets) with the same bindings built in different orders are
/// equal, compare as 0, hash alike and show alike.
#[test]
fn the_s7_examples_are_equal() {
    let c = image();
    let run = |e: &str| eval_in(&c, e, &Config::default());
    let l = |xs: &[&str]| {
        xs.iter()
            .rev()
            .fold("(lib.std.list.Nil)".to_string(), |acc, x| {
                format!("(lib.std.list.Cons {x} {acc})")
            })
    };
    for (from, a, b, shown) in [
        (
            "lib.std.map.map-from-list",
            l(&["(Pair 0 0)", "(Pair 1 1)"]),
            l(&["(Pair 1 1)", "(Pair 0 0)"]),
            "(map-from-list (Cons (Pair 0 0) (Cons (Pair 1 1) (Nil))))",
        ),
        (
            "lib.std.set.set-from-list",
            l(&["0", "1"]),
            l(&["1", "0"]),
            "(set-from-list (Cons 0 (Cons 1 (Nil))))",
        ),
    ] {
        let (a, b) = (format!("({from} {a})"), format!("({from} {b})"));
        assert_eq!(run(&format!("(eq {a} {b})")), "true", "{from}");
        assert_eq!(run(&format!("(compare {a} {b})")), "0", "{from}");
        assert_eq!(
            run(&format!("(eq (hash {a}) (hash {b}))")),
            "true",
            "{from}"
        );
        assert_eq!(run(&format!("(show {a})")), format!("{shown:?}"), "{from}");
        assert_eq!(run(&format!("(show {b})")), format!("{shown:?}"), "{from}");
    }
}

/// S7 for queues (N5a A18): queues with the same elements built differently are equal, compare
/// as 0, hash alike and show alike. The first pair is the plan's (both end up as front (1), back
/// (2)); in the second, the pushes leave front (1) and back (3 2) while queue-from-list splits
/// into front (1 2) and back (3), so the stored lists differ.
#[test]
fn the_queue_s7_examples_are_equal() {
    let c = image();
    let run = |e: &str| {
        eval_in(
            &c,
            &format!("(use std.list) (use std.queue) {e}"),
            &Config::default(),
        )
    };
    for (a, b, shown) in [
        (
            "(push-front 1 (queue-from-list (Cons 2 (Nil))))",
            "(push-back 2 (queue-from-list (Cons 1 (Nil))))",
            "(queue-from-list (Cons 1 (Cons 2 (Nil))))",
        ),
        (
            "(push-back 3 (push-back 2 (queue-from-list (Cons 1 (Nil)))))",
            "(queue-from-list (Cons 1 (Cons 2 (Cons 3 (Nil)))))",
            "(queue-from-list (Cons 1 (Cons 2 (Cons 3 (Nil)))))",
        ),
    ] {
        assert_eq!(run(&format!("(eq {a} {b})")), "true", "{a}");
        assert_eq!(run(&format!("(compare {a} {b})")), "0", "{a}");
        assert_eq!(run(&format!("(eq (hash {a}) (hash {b}))")), "true", "{a}");
        assert_eq!(run(&format!("(show {a})")), format!("{shown:?}"), "{a}");
        assert_eq!(run(&format!("(show {b})")), format!("{shown:?}"), "{b}");
    }
}

/// S7 for heaps (N5a A18): heaps of the same multiset built in different insertion orders (and
/// by a merge, or after a pop) are equal, compare as 0, hash alike and show alike.
#[test]
fn the_heap_s7_examples_are_equal() {
    let c = image();
    let run = |e: &str| {
        eval_in(
            &c,
            &format!("(use std.list) (use std.heap) {e}"),
            &Config::default(),
        )
    };
    let shown = "(heap-from-list (Cons 1 (Cons 1 (Cons 2 (Cons 3 (Nil))))))";
    let a = "(heap-from-list (Cons 3 (Cons 1 (Cons 2 (Cons 1 (Nil))))))";
    for b in [
        "(heap-from-list (Cons 1 (Cons 2 (Cons 1 (Cons 3 (Nil))))))",
        "(heap-insert 1 (heap-insert 3 (heap-from-list (Cons 2 (Cons 1 (Nil))))))",
        "(heap-merge (heap-from-list (Cons 2 (Cons 1 (Nil)))) (heap-from-list (Cons 3 (Cons 1 (Nil)))))",
        "(match (heap-pop-min (heap-from-list (Cons 0 (Cons 3 (Cons 1 (Cons 2 (Cons 1 (Nil)))))))) \
           ((Some (Pair _ h)) h) ((None) heap-empty))",
    ] {
        assert_eq!(run(&format!("(eq {a} {b})")), "true", "{b}");
        assert_eq!(run(&format!("(compare {a} {b})")), "0", "{b}");
        assert_eq!(run(&format!("(eq (hash {a}) (hash {b}))")), "true", "{b}");
        assert_eq!(run(&format!("(show {a})")), format!("{shown:?}"), "{a}");
        assert_eq!(run(&format!("(show {b})")), format!("{shown:?}"), "{b}");
    }
}

/// S7 for hash tries (N5b B19): tries with the same bindings built in different orders, by a
/// put and a remove, or by a union, are equal, compare as 0, hash alike and show alike; a trie
/// shows as `(ht-from-list …)` of its bindings sorted by key.
#[test]
fn the_hashtrie_s7_examples_are_equal() {
    let c = image();
    let run = |e: &str| {
        eval_in(
            &c,
            &format!("(use std.list) (use std.hashtrie) {e}"),
            &Config::default(),
        )
    };
    let shown = "(ht-from-list (Cons (Pair 1 10) (Cons (Pair 2 20) (Cons (Pair 3 30) (Nil)))))";
    let a = "(ht-from-list (Cons (Pair 3 30) (Cons (Pair 1 10) (Cons (Pair 2 20) (Nil)))))";
    assert_eq!(run(&format!("(show {a})")), format!("{shown:?}"));
    for b in [
        "(ht-put 1 10 (ht-put 3 30 (ht-put 2 20 ht-empty)))",
        "(ht-remove 4 (ht-put 2 20 (ht-put 4 40 (ht-put 1 10 (ht-put 3 30 ht-empty)))))",
        "(ht-put 2 20 (ht-from-list (Cons (Pair 1 10) (Cons (Pair 2 0) (Cons (Pair 3 30) (Nil))))))",
        "(ht-union (ht-from-list (Cons (Pair 2 20) (Cons (Pair 3 0) (Nil)))) \
           (ht-from-list (Cons (Pair 3 30) (Cons (Pair 1 10) (Nil)))))",
    ] {
        assert_eq!(run(&format!("(eq {a} {b})")), "true", "{b}");
        assert_eq!(run(&format!("(compare {a} {b})")), "0", "{b}");
        assert_eq!(run(&format!("(eq (hash {a}) (hash {b}))")), "true", "{b}");
        assert_eq!(run(&format!("(show {b})")), format!("{shown:?}"), "{b}");
    }
    // Different bindings are not equal: a value differs, or a key is missing.
    for b in [
        "(ht-put 2 21 (ht-from-list (Cons (Pair 1 10) (Cons (Pair 3 30) (Nil)))))",
        "(ht-remove 2 (ht-from-list (Cons (Pair 1 10) (Cons (Pair 2 20) (Cons (Pair 3 30) (Nil))))))",
    ] {
        assert_eq!(run(&format!("(eq {a} {b})")), "false", "{b}");
        assert_ne!(run(&format!("(compare {a} {b})")), "0", "{b}");
    }
    assert_eq!(
        run("(show (ht-put 2 20 (ht-put 1 10 ht-empty)))"),
        "\"(ht-from-list (Cons (Pair 1 10) (Cons (Pair 2 20) (Nil))))\""
    );
}

/// The four caveats of a heap with its own order (N5a A28, A29), as the `heap.Heap` note states
/// them: (1) a `-by` heap shows as `(heap-from-list …)` of its pop sequence, and pasting that
/// back gives a compare-ordered heap; (2) a max-heap and a min-heap of the same elements are not
/// `eq` unless the pop sequence is a palindrome; (3) empty heaps are `eq` whatever their order;
/// (4) elements that tie under the order pop in an order that depends on how the heap was
/// built, so equal multisets can differ.
#[test]
fn a_heap_with_its_own_order_shows_and_compares_by_its_pop_sequence() {
    let c = image();
    let run = |e: &str| {
        eval_in(
            &c,
            &format!("(use std.list) (use std.heap) {e}"),
            &Config::default(),
        )
    };
    let max = "(fn (a b) (compare b a))";
    // (1) The max-heap shows its pop sequence, largest first. (A28's wording compares it with
    // the show of (heap-from-list (reverse (sort xs))), but that heap is compare-ordered and
    // shows (sort xs); what the max-heap shows is that list's text inside (heap-from-list …).)
    let xs = "(Cons 2 (Cons 3 (Cons 1 (Cons 2 (Nil)))))";
    let by = format!("(heap-from-list-by {max} {xs})");
    let shown = "(heap-from-list (Cons 3 (Cons 2 (Cons 2 (Cons 1 (Nil))))))";
    assert_eq!(run(&format!("(show {by})")), format!("{shown:?}"));
    assert_eq!(
        run(&format!("(show {by})")),
        run(&format!(
            "(string-append \"(heap-from-list \" (string-append (show (reverse (sort {xs}))) \")\"))"
        ))
    );
    // Pasting the shown source back gives a compare-ordered heap: same elements, ascending,
    // and not equal to the max-heap.
    assert_eq!(
        run(&format!("(eq (heap-to-sorted {shown}) (sort {xs}))")),
        "true"
    );
    assert_eq!(run(&format!("(heap-peek-min {shown})")), "(Some 1)");
    assert_eq!(run(&format!("(eq {shown} {by})")), "false");
    // (2) Max- and min-heap of (1 2): pop sequences (2 1) and (1 2), not equal. Of (1 1): both
    // pop (1 1), a palindrome, so equal.
    for (ys, want) in [
        ("(Cons 1 (Cons 2 (Nil)))", "false"),
        ("(Cons 1 (Cons 1 (Nil)))", "true"),
    ] {
        assert_eq!(
            run(&format!(
                "(eq (heap-from-list-by {max} {ys}) (heap-from-list {ys}))"
            )),
            want,
            "{ys}"
        );
        let same_hash = run(&format!(
            "(eq (hash (heap-from-list-by {max} {ys})) (hash (heap-from-list {ys})))"
        ));
        if want == "true" {
            assert_eq!(same_hash, "true", "{ys}");
        }
    }
    // (4) Ordered by a key (x mod 8), 10 and 2 compare 0, so their order depends on how each
    // heap was built: the two heaps hold the same elements but are not equal, hash apart and
    // show apart. Which of the two pops first is unspecified, so only the difference is pinned.
    let key = "(fn (a b) (compare (bit-and a 7) (bit-and b 7)))";
    let (k1, k2) = (
        format!("(heap-from-list-by {key} (Cons 10 (Cons 2 (Nil))))"),
        format!("(heap-from-list-by {key} (Cons 2 (Cons 10 (Nil))))"),
    );
    assert_eq!(run(&format!("(eq {k1} {k2})")), "false");
    assert_eq!(run(&format!("(eq (hash {k1}) (hash {k2}))")), "false");
    assert_ne!(run(&format!("(show {k1})")), run(&format!("(show {k2})")));
    // (3) Empty heaps are equal whatever their order.
    assert_eq!(
        run(&format!("(eq heap-empty (heap-empty-by {max}))")),
        "true"
    );
    assert_eq!(
        run(&format!("(compare heap-empty (heap-empty-by {max}))")),
        "0"
    );
}

#[test]
fn every_property_passes() {
    big_stack(|| {
        let mut c = image();
        // The round-trip laws (A8) of std's types with both options too.
        let infos: Vec<_> = c
            .props()
            .unwrap()
            .into_iter()
            .chain(c.via_laws().unwrap())
            .filter(|p| p.name.starts_with("lib.std."))
            .collect();
        assert!(!infos.is_empty(), "std has no properties");
        let props: Vec<String> = infos.iter().map(|p| p.name.clone()).collect();
        for law in [
            "lib.std.map.Map/round-trip",
            "lib.std.set.Set/round-trip",
            "lib.std.random.Gen/round-trip",
            "lib.std.queue.Queue/round-trip",
            "lib.std.heap.Heap/round-trip",
            "lib.std.hashtrie.HashTrie/round-trip",
        ] {
            assert!(props.iter().any(|p| p == law), "no `{law}`: {props:?}");
        }
        // `Scope::All` leaves library properties out, so each owner is named: a spec by its
        // definition, a law by itself.
        let owners: BTreeSet<String> = infos
            .into_iter()
            .map(|p| p.target.unwrap_or(p.name))
            .collect();
        let mut cfg = CheckConfig {
            time: Duration::from_secs(1800),
            ..CheckConfig::default()
        };
        cfg.trial.timeout = Duration::from_secs(20);
        let mut rs = Vec::new();
        for o in owners {
            rs.extend(check(&mut c, &Scope::Named(o), &cfg).unwrap());
        }
        let bad: Vec<String> = rs
            .iter()
            .filter(|r| r.status != Status::Passed)
            .map(|r| {
                format!(
                    "{}: {:?} {:?} {:?}",
                    r.property, r.status, r.counterexample, r.fault
                )
            })
            .collect();
        assert!(bad.is_empty(), "{bad:#?}");
        let vacuous: Vec<String> = rs
            .iter()
            .flat_map(|r| {
                r.warnings
                    .iter()
                    .filter(|w| w.code == "check.vacuous")
                    .map(move |w| format!("{}: {}", r.property, w.message))
            })
            .collect();
        let listed = |p: &str, m: &str| m.starts_with(&format!("lib.std.{p}:"));
        let mut failures: Vec<String> = vacuous
            .iter()
            .filter(|m| !VACUOUS_OK.iter().any(|(p, _)| listed(p, m)))
            .cloned()
            .collect();
        for (p, _) in VACUOUS_OK {
            if !vacuous.iter().any(|m| listed(p, m)) {
                failures.push(format!(
                    "stale VACUOUS_OK entry: {p} (no check.vacuous warning, or no such property)"
                ));
            }
        }
        assert!(failures.is_empty(), "{failures:#?}");
        let ran: BTreeSet<&str> = rs.iter().map(|r| r.property.as_str()).collect();
        for p in &props {
            assert!(ran.contains(p.as_str()), "`{p}` was not checked");
        }
    });
}

#[test]
fn exported_pure_terms_have_specs() {
    let c = image();
    let mut specced = spec_targets(&c);
    specced.extend(conformance_handlers(&c));
    assert!(
        specced.contains("lib.std.fs.with-memory-fs"),
        "with-memory-fs has no conformance: {specced:?}"
    );
    let mut missing = Vec::new();
    for t in exported_terms(&c) {
        if is_shell(&c, &t.name) {
            assert!(
                has_label(&t.type_text, "io"),
                "io-shell `{}` does no io",
                t.name
            );
            continue;
        }
        assert!(
            !has_label(&t.type_text, "io"),
            "`{}` does io but has no io-shell note",
            t.name
        );
        if !specced.contains(&t.name) {
            missing.push(t.name.clone());
        }
    }
    assert!(
        missing.is_empty(),
        "no spec (or a spec without properties): {missing:#?}"
    );
}

/// The variables a type's leading `forall` binds (type and row variables alike); 0 without one.
fn forall_arity(t: &str) -> usize {
    match t.strip_prefix("(forall (") {
        Some(rest) => rest[..rest.find(')').expect("a closed forall list")]
            .split_whitespace()
            .count(),
        None => 0,
    }
}

/// The type in a spec's source: the balanced form after `(spec NAME : `.
fn spec_type(src: &str) -> &str {
    let at = src.find("(spec ").expect("a spec form");
    let rest = &src[at..];
    let start = rest.find(" : ").expect("a spec type") + 3;
    let rest = &rest[start..];
    let mut depth = 0usize;
    for (i, ch) in rest.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return &rest[..=i];
                }
            }
            c if c.is_whitespace() && depth == 0 => return &rest[..i],
            _ => {}
        }
    }
    rest
}

/// A definition more general than its spec (say an unannotated `(show n)` named from-int, which
/// infers `(forall (a) (-> a String))` under a spec at Int) passes the spec but exports the
/// wrong type: every specced definition binds no more variables than its spec does.
#[test]
fn definitions_are_no_more_general_than_their_specs() {
    let c = image();
    let mut bad = Vec::new();
    for t in spec_targets(&c) {
        let src = c.spec_source(&t).unwrap().unwrap();
        let want = spec_type(&src);
        let item = c
            .ls(&t)
            .unwrap()
            .into_iter()
            .find(|i| i.name == t && i.kind == Kind::Term)
            .unwrap_or_else(|| panic!("`{t}` has a spec but is not a term"));
        if forall_arity(&item.type_text) > forall_arity(want) {
            bad.push(format!("{t} : {}, spec {want}", item.type_text));
        }
    }
    assert!(bad.is_empty(), "more general than the spec: {bad:#?}");
    assert_eq!(forall_arity("(forall (a) (-> a String))"), 1);
    assert_eq!(forall_arity("(-> Int (! [] String))"), 0);
    assert_eq!(
        spec_type("(namespace x)\n(spec f : (-> Int (! [] String)) (prop p (fn () true)))"),
        "(-> Int (! [] String))"
    );
    assert_eq!(
        spec_type("(spec version : String (prop p (fn () true)))"),
        "String"
    );
}

#[test]
fn assumptions_and_div_are_inventoried() {
    let c = image();
    let got: BTreeSet<String> = c
        .assumptions()
        .unwrap()
        .into_iter()
        .filter(|a| a.name.starts_with("lib.std."))
        .map(|a| {
            assert!(!a.stale, "`{}` is stale", a.name);
            assert!(
                c.notes(&a.name)
                    .unwrap()
                    .iter()
                    .any(|n| n.text.starts_with("total:")),
                "`{}` has no `total:` note",
                a.name
            );
            rel(&a.name).to_string()
        })
        .collect();
    let want: BTreeSet<String> = ASSUMPTIONS.iter().map(|s| s.to_string()).collect();
    assert_eq!(got, want, "update ASSUMPTIONS (plan A15)");
    let mut divergent = BTreeSet::new();
    for t in exported_terms(&c) {
        if has_label(&t.type_text, "div") {
            assert!(
                DIVERGENT.iter().any(|(n, _)| *n == rel(&t.name)),
                "`{}` : {} may diverge; make it total, assume it, or list it in DIVERGENT",
                t.name,
                t.type_text
            );
            divergent.insert(rel(&t.name).to_string());
        }
    }
    let stale: Vec<&str> = DIVERGENT
        .iter()
        .map(|(n, _)| *n)
        .filter(|n| !divergent.contains(*n))
        .collect();
    assert!(
        stale.is_empty(),
        "stale DIVERGENT entries (not an exported term, or no `div` in its type): {stale:?}"
    );
}

/// Every exported std function that can reach a `panic` (in its own definition or in a std
/// definition it depends on), with its `requires` rows or why it has none (N5b B11, Q2). A row
/// must exist when the entry names one. Only a `(panic …)` call written in a def's source is
/// detected. By design (not checked by this gate) std is otherwise total: a function that could
/// fault on bad input returns an Option or a Result instead. Running out of a resource (steps,
/// memory: a huge width given to std.string's pad-left) is not a `panic` and is not listed.
const FAULTING: &[(&str, &str)] = &[
    (
        "fmt.fmt-template!",
        "the hole count is a condition on the template's text, which a requires row cannot read (rows are pure, and every builtin that reads a string has exn); fmt-template is the checked form",
    ),
    (
        "http.cors",
        "an origin with a control byte panics in with-header: a condition on text",
    ),
    (
        "http.http-handler",
        "the body's set-status or set-header after its first write panics: an order of the body's \
         effects, not a condition on its input; set-header's token and control-byte checks are \
         conditions on text",
    ),
    (
        "http.make-request",
        "the target's syntax is a condition on text",
    ),
    (
        "http.mount",
        "the prefix's syntax, alone and joined to each route's pattern, is a condition on text",
    ),
    (
        "http.redirect",
        "requires redirect-status (the location's control bytes are text: not a row)",
    ),
    ("http.route", "the pattern's syntax is a condition on text"),
    (
        "http.route-any",
        "the pattern's syntax is a condition on text",
    ),
    (
        "http.route-delete",
        "the pattern's syntax is a condition on text",
    ),
    (
        "http.route-get",
        "the pattern's syntax is a condition on text",
    ),
    (
        "http.route-head",
        "the pattern's syntax is a condition on text",
    ),
    (
        "http.route-options",
        "the pattern's syntax is a condition on text",
    ),
    (
        "http.route-patch",
        "the pattern's syntax is a condition on text",
    ),
    (
        "http.route-post",
        "the pattern's syntax is a condition on text",
    ),
    (
        "http.route-put",
        "the pattern's syntax is a condition on text",
    ),
    (
        "http.router-handler",
        "a 405's Allow header joins the routes' methods, and a method with a control byte panics in with-header: a condition on text",
    ),
    (
        "http.server-run",
        "raises again a fault from its accept task (not a condition on its input); an io shell",
    ),
    (
        "http.with-header",
        "token and control-byte checks are conditions on text",
    ),
];

#[test]
fn faulting_std_functions_are_inventoried() {
    let c = image();
    let terms: std::collections::BTreeMap<(String, u32), String> = c
        .ls("lib.std.")
        .unwrap()
        .into_iter()
        .filter(|i| i.kind == Kind::Term)
        .map(|i| ((i.hash.to_string(), i.idx), i.name))
        .collect();
    // The definition's own source (not its spec's): a `(def …)` form.
    let source = |n: &str| c.stored_source(Kind::Term, n).unwrap().unwrap();
    let redirect = source("lib.std.http.redirect");
    assert!(
        redirect.starts_with("(def ") && !redirect.contains("(spec "),
        "{redirect}"
    );
    let panics: BTreeSet<&String> = terms
        .values()
        .filter(|n| source(n).contains("(panic "))
        .collect();
    // Whether `name` reaches a std definition that panics, through the std terms it refers to.
    let reaches = |name: &str| -> bool {
        let mut seen = BTreeSet::new();
        let mut todo = vec![name.to_string()];
        while let Some(n) = todo.pop() {
            if !seen.insert(n.clone()) {
                continue;
            }
            if panics.contains(&n) {
                return true;
            }
            let m = c.current_member(Kind::Term, &n).unwrap().unwrap();
            for d in c.member_refs(m).unwrap() {
                if let Some(t) = terms.get(&(d.hash.to_string(), d.idx)) {
                    todo.push(t.clone());
                }
            }
        }
        false
    };
    let got: BTreeSet<String> = exported_terms(&c)
        .into_iter()
        .map(|t| t.name)
        .filter(|n| reaches(n))
        .map(|n| rel(&n).to_string())
        .collect();
    let want: BTreeSet<String> = FAULTING.iter().map(|(n, _)| n.to_string()).collect();
    assert_eq!(
        got, want,
        "update FAULTING (N5b B11): each entry names its requires row or why it has none"
    );
    for (n, why) in FAULTING {
        let rows = c.requires(&format!("lib.std.{n}")).unwrap();
        match why.strip_prefix("requires ") {
            Some(row) => {
                let row = row.split_whitespace().next().unwrap();
                assert!(
                    rows.iter().any(|r| r.name.ends_with(&format!("/{row}"))),
                    "{n}: no requires row {row}: {rows:?}"
                );
            }
            None => assert!(rows.is_empty(), "{n} has requires rows; name one: {rows:?}"),
        }
    }
}

/// Whether a property's type, `(-> A B … Bool)` or `(-> A B … (! [ROW] Bool))`, takes Floats
/// only (at least one).
fn floats_only(t: &str) -> bool {
    let Some(rest) = t.strip_prefix("(-> ") else {
        return false;
    };
    let args = match rest.split_once(" (! ") {
        Some((args, _)) => Some(args),
        None => rest.rsplit_once(' ').map(|(args, _)| args),
    };
    args.is_some_and(|args| !args.contains('(') && args.split(' ').all(|a| a == "Float"))
}

/// The SURVIVORS entry for round-to's `(<. |y| 2^52)` → `(<=. …)` in the negative-digits arm:
/// for every m >= 1, each double x with x / 10^m = ±2^52 (as `/.` and `powf` round) gets back
/// x from the mutant's (round y) * 10^m, and there is at most one such x per sign.
#[test]
fn the_round_to_boundary_survivor_is_equivalent() {
    let whole = 4503599627370496.0_f64; // 2^52, std.float's internal.whole-from
    let mut checked = 0;
    for m in 1..=400 {
        let k = 10.0_f64.powf(f64::from(m));
        let x0 = whole * k;
        if !x0.is_finite() {
            // From here on no finite x has the quotient: x / k <= MAX / k < 2^52.
            assert!(m >= 293, "m = {m}");
            assert!(f64::MAX / k < whole, "m = {m}");
            continue;
        }
        for sign in [1.0, -1.0] {
            let mut x = sign * x0;
            for _ in 0..40 {
                x = x.next_down();
            }
            let mut hits = 0;
            for _ in 0..80 {
                let y = x / k;
                if y.abs() == whole {
                    hits += 1;
                    assert_eq!(y.round() * k, x, "m = {m}, x = {x:e}");
                }
                x = x.next_up();
            }
            assert!(hits <= 1, "m = {m}: {hits} doubles");
            checked += 1;
        }
    }
    assert_eq!(checked, 2 * 292);
}

#[test]
fn small_domains_are_exhaustive() {
    big_stack(|| {
        let mut c = image();
        let mut targets: BTreeSet<String> = BTreeSet::new();
        // Each property's type, to tell the ones over Floats alone.
        let types: std::collections::BTreeMap<String, String> = c
            .ls("lib.std.")
            .unwrap()
            .into_iter()
            .map(|i| (i.name, i.type_text))
            .collect();
        for m in ["char", "int", "float", "bytes"] {
            let prefix = format!("lib.std.{m}.");
            let of: Vec<String> = spec_targets(&c)
                .into_iter()
                .filter(|n| n.starts_with(&prefix))
                .collect();
            // Not vacuous: once the module is authored, it has specs to enumerate.
            if dir("std-src").join(format!("{m}.al")).exists() {
                assert!(
                    !of.is_empty(),
                    "std-src/{m}.al exists but `{prefix}` has no spec"
                );
            }
            targets.extend(of);
        }
        // Budget-independent (F2): each property deepens to size 2 and stops; the call's time and
        // each trial's timeout are safety nets that a loaded machine doesn't reach.
        let cfg = CheckConfig {
            exhaustive: true,
            max_bound: Some(2),
            time: Duration::from_secs(300),
            trial: Config {
                timeout: Duration::from_secs(30),
                ..CheckConfig::default().trial
            },
            ..CheckConfig::default()
        };
        for t in targets {
            for r in check(&mut c, &Scope::Named(t.clone()), &cfg).unwrap() {
                assert_eq!(r.status, Status::Passed, "{}", r.property);
                match r.evidence {
                    Some(Evidence::Example) => {}
                    // Float is never complete (only enumerate.rs' 7 edge floats), and they are
                    // all size 0: a property over Floats alone has every combination of them at
                    // bound 0, its whole scope. One with an Int as well goes on growing.
                    Some(Evidence::Exhaustive { bound, complete }) => assert!(
                        complete
                            || bound >= 2
                            || types.get(&r.property).is_some_and(|t| floats_only(t)),
                        "{}: bound {bound}",
                        r.property
                    ),
                    e => panic!("{}: evidence {e:?}", r.property),
                }
            }
        }
    });
}

/// The modules exempt from `adequacy_has_no_unlisted_survivors`'s `stuck_in_todo == 0` bar,
/// which holds every other module to it. These modules have pre-existing stuck mutants on main
/// (map 192, path 1, task 3) that predate the bar. Fixing them (annotating the subjects' types so
/// their mutants check) is a logged follow-up, tracked in the project TODO and out of N7a's scope;
/// drop a module from this list once its stuck mutants are fixed.
const STUCK_IN_TODO_EXEMPT: &[&str] = &["lib.std.map.", "lib.std.path.", "lib.std.task."];

#[test]
#[ignore = "slow: cargo test --release -p alang-mcp --test std -- --ignored"]
fn adequacy_has_no_unlisted_survivors() {
    big_stack(|| {
        let mut c = image();
        c.unmount("lib.std").unwrap(); // adequacy mutates through update (N2 D10)
        let only: Vec<String> = std::env::var("ALANG_STD_ONLY")
            .unwrap_or_else(|_| "lib.std.".into())
            .split(',')
            .map(|p| p.trim().to_string())
            .filter(|p| !p.is_empty())
            .collect();
        let picked = |n: &str| only.iter().any(|p| n.starts_with(p.as_str()));
        let specced = spec_targets(&c);
        let mut runs: Vec<(String, Option<String>)> = specced
            .iter()
            .filter(|n| picked(n))
            .map(|n| (n.clone(), None))
            .collect();
        for (law, target) in LAW_TARGETS {
            let law = format!("lib.std.{law}");
            let target = format!("lib.std.{target}");
            if picked(&law) || picked(&target) {
                // A specced target is scored by its spec too: without that run, mutants only
                // the spec kills would show up as survivors of the law.
                if specced.contains(&target)
                    && !runs.iter().any(|(n, t)| *n == target && t.is_none())
                {
                    runs.push((target.clone(), None));
                }
                runs.push((law, Some(target)));
            }
        }
        assert!(
            !runs.is_empty(),
            "no spec or law target under `{}`",
            only.join(",")
        );
        let cfg = AdequacyConfig {
            max_mutants: 100_000,
            time: Duration::from_secs(1200),
            ..AdequacyConfig::default()
        };
        let mut used = BTreeSet::new();
        let mut no_mutants = BTreeSet::new();
        let mut failures = Vec::new();
        // Per subject: the mutants some run left alive, as (path, diff) -> (run names,
        // operator), and the mutants some run killed. Runs can drop different mutants unscored
        // (that depends on their properties), so absent from one run's survivors is not
        // killed: a mutant survives when some run left it alive and none killed it.
        type Key = (String, String);
        #[derive(Default)]
        struct Scored {
            survived: std::collections::BTreeMap<Key, (Vec<String>, String)>,
            killed: BTreeSet<Key>,
        }
        let mut by_subject: std::collections::BTreeMap<String, Scored> = Default::default();
        for (name, target) in runs {
            let a = adequacy(&mut c, &name, target.as_deref(), &cfg)
                .unwrap_or_else(|d| panic!("{name}: {d:?}"));
            eprintln!(
                "adequacy {name} -> {}: {}/{} killed, {} survived, {} stuck in todo",
                rel(&a.subject),
                a.killed,
                a.run,
                a.survived.len(),
                a.stuck_in_todo
            );
            if a.unrun > 0 || a.capped > 0 {
                failures.push(format!("{name}: {} unrun, {} capped", a.unrun, a.capped));
            }
            // No mutant may leave a definition the properties reach in todo (A23, A35), except in
            // the modules STUCK_IN_TODO_EXEMPT names.
            let exempt = |n: &str| STUCK_IN_TODO_EXEMPT.iter().any(|m| n.starts_with(m));
            if a.stuck_in_todo > 0 && !exempt(&a.subject) && !target.as_deref().is_some_and(exempt)
            {
                failures.push(format!(
                    "{name}: {} mutants stuck in todo (adequacy.stuck_in_todo): annotate the \
                     subject's type so its mutants check (ALANG_STD_ANNOTATE=1 \
                     ALANG_STD_ANNOTATE_INTERNAL={} cargo test -p alang-mcp --test std \
                     annotate_std_sources -- --ignored, then regenerate std/)",
                    a.stuck_in_todo,
                    rel(&a.subject)
                ));
            }
            if a.run == 0 {
                if NO_MUTANTS.iter().any(|(s, _)| *s == rel(&a.subject)) {
                    no_mutants.insert(rel(&a.subject).to_string());
                } else {
                    failures.push(format!(
                        "{name}: no mutant ran ({:?}); list it in NO_MUTANTS if that is right",
                        a.warning
                    ));
                }
            }
            let entry = by_subject.entry(rel(&a.subject).to_string()).or_default();
            entry.killed.extend(
                a.killed_mutants
                    .iter()
                    .map(|k| (k.path.clone(), k.diff.clone())),
            );
            for s in &a.survived {
                entry
                    .survived
                    .entry((s.path.clone(), s.diff.clone()))
                    .or_insert_with(|| (Vec::new(), s.operator.clone()))
                    .0
                    .push(name.clone());
            }
        }
        for (subject, scored) in &by_subject {
            for ((path, diff), (names, op)) in &scored.survived {
                if scored.killed.contains(&(path.clone(), diff.clone())) {
                    continue;
                }
                match SURVIVORS
                    .iter()
                    .position(|(subj, p, d, _)| subj == subject && p == path && d == diff)
                {
                    Some(i) => {
                        used.insert(i);
                    }
                    None => failures.push(format!(
                        "{}: survived {op} at {path}\n{diff}",
                        names.join(", ")
                    )),
                }
            }
        }
        if only == ["lib.std."] {
            for (i, (subj, path, _, _)) in SURVIVORS.iter().enumerate() {
                if !used.contains(&i) {
                    failures.push(format!("stale SURVIVORS entry: {subj} at {path}"));
                }
            }
            for (subj, _) in NO_MUTANTS {
                if !no_mutants.contains(*subj) {
                    failures.push(format!(
                        "stale NO_MUTANTS entry: {subj} (mutants ran, or no such spec)"
                    ));
                }
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    });
}

/// A temporary directory, removed when dropped, even when the test panics.
fn scratch(tag: &str) -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix(&format!("alang-std-{tag}-"))
        .tempdir()
        .unwrap()
}

/// The std.fs shells against a real directory under `with-real-fs`, through the MCP worker as an
/// agent calls them (their specs run them under `with-memory-fs`). Eval wraps an expression that
/// leaves only std's Fs unhandled in `with-real-fs` itself (V8 Task 11), so all but the first
/// call are bare.
#[test]
fn fs_shells_work() {
    let tmp = scratch("fs_shells_work");
    let dir = tmp.path();
    std::fs::create_dir_all(dir.join("tree/b/c")).unwrap();
    std::fs::create_dir_all(dir.join("tree/empty")).unwrap();
    for f in ["tree/z.txt", "tree/a.txt", "tree/b/y", "tree/b/c/x"] {
        std::fs::write(dir.join(f), "").unwrap();
    }
    // A dangling symlink is listed as a non-directory.
    std::os::unix::fs::symlink("nowhere", dir.join("tree/b/dangling")).unwrap();
    let w = Worker::open(dir.join("code.db")).unwrap();
    let eval = |expr: String| -> Value {
        let input = json!({"expr": format!("(use std.fs) {expr}")});
        w.call_blocking(move |st| tools::dispatch(st, "eval", input))
            .unwrap_or_else(|ds| panic!("eval: {ds:#?}"))
    };
    let d = dir.to_str().unwrap().to_string();
    // Paths are pasted into alang string literals unescaped.
    assert!(!d.contains(['\\', '"']), "temp dir needs escaping: {d}");
    let f = format!("{d}/lines.txt");
    let r = eval(format!(
        "(with-real-fs (fn () \
           (match (write-lines (Cons \"one\" (Cons \"two\" (Nil))) \"{f}\") \
             ((Ok _) (match (append-lines (Cons \"three\" (Nil)) \"{f}\") \
               ((Ok _) (read-lines \"{f}\")) ((Err e) (Err e)))) \
             ((Err e) (Err e)))))"
    ));
    assert_eq!(
        r["value"], "(Ok (Cons \"one\" (Cons \"two\" (Cons \"three\" (Nil)))))",
        "{r}"
    );
    assert_eq!(std::fs::read_to_string(&f).unwrap(), "one\ntwo\nthree\n");
    let r = eval(format!("(read-lines \"{f}\")"));
    assert_eq!(
        r["value"], "(Ok (Cons \"one\" (Cons \"two\" (Cons \"three\" (Nil)))))",
        "{r}"
    );
    // typeof shows the type eval runs: the wrapped expression's.
    let input = json!({"expr": format!("(use std.fs) (read-lines \"{f}\")")});
    let t = w
        .call_blocking(move |st| tools::dispatch(st, "typeof", input))
        .unwrap_or_else(|ds| panic!("typeof: {ds:#?}"));
    assert_eq!(
        t["type"], "(Result (lib.std.list.List String) IoError)",
        "{t}"
    );
    // A fault in a wrapped expression is located at the expression's own paths.
    let input = json!({"expr": format!("(use std.fs) (let ((r (read-lines \"{f}\"))) (/ 1 0))")});
    let ds = w
        .call_blocking(move |st| tools::dispatch(st, "eval", input))
        .unwrap_err();
    assert_eq!(ds[0].code, "eval.div_by_zero", "{ds:#?}");
    assert_eq!(
        ds[0].path.as_ref().map(|p| p.to_string()).as_deref(),
        Some("expr/let-body"),
        "{ds:#?}"
    );
    let hint = ds[0].hint.as_deref().unwrap_or_default();
    assert!(!hint.contains("no source map"), "{hint}");
    // Fs with another unhandled effect is refused, naming both.
    let input = json!({"source": "(effect Ask (ask : (-> Int)))"});
    w.call_blocking(move |st| tools::dispatch(st, "define", input))
        .unwrap_or_else(|ds| panic!("define: {ds:#?}"));
    let input = json!({"expr": format!("(use std.fs) (let ((n (ask))) (read-lines \"{f}\"))")});
    let ds = w
        .call_blocking(move |st| tools::dispatch(st, "eval", input))
        .unwrap_err();
    assert_eq!(ds[0].code, "type.unhandled_effect", "{ds:#?}");
    assert!(
        ds[0].message.contains("Ask") && ds[0].message.contains("Fs"),
        "{ds:#?}"
    );
    let hint = ds[0].hint.as_deref().unwrap();
    assert!(
        hint.contains("Fs alone is handled here by with-real-fs"),
        "{hint}"
    );
    // debug_start runs the expression as written, so it says to write with-real-fs.
    let input = json!({"expr": format!("(use std.fs) (read-lines \"{f}\")")});
    let ds = w
        .call_blocking(move |st| tools::dispatch(st, "debug_start", input))
        .unwrap_err();
    assert_eq!(ds[0].code, "type.unhandled_effect", "{ds:#?}");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some("debug_start does not add with-real-fs: write (with-real-fs (fn () EXPR))"),
        "{ds:#?}"
    );
    // With another effect left too, the others still need handling.
    let input = json!({"expr": format!("(use std.fs) (let ((n (ask))) (read-lines \"{f}\"))")});
    let ds = w
        .call_blocking(move |st| tools::dispatch(st, "debug_start", input))
        .unwrap_err();
    assert_eq!(ds[0].code, "type.unhandled_effect", "{ds:#?}");
    let hint = ds[0].hint.as_deref().unwrap_or_default();
    assert!(
        hint.contains("with-real-fs") && hint.contains("handle the others with (handle …)"),
        "{hint}"
    );
    let r = eval(format!("(read-file-string \"{f}\")"));
    assert_eq!(r["value"], "(Ok \"one\\ntwo\\nthree\\n\")", "{r}");
    let r = eval(format!("(read-file-string \"{d}/missing\")"));
    assert_eq!(
        r["value"],
        format!("(Err \"{d}/missing: not found\")"),
        "{r}"
    );
    let r = eval(format!("(read-lines \"{d}/tree\")"));
    assert_eq!(r["value"], "(Err (IsDirectory))", "{r}");
    let r = eval(format!("(walk-dir \"{d}/tree/\")"));
    let want: Vec<String> = ["a.txt", "b/c/x", "b/dangling", "b/y", "z.txt"]
        .iter()
        .map(|p| format!("(Cons \"{d}/tree/{p}\" "))
        .collect();
    assert_eq!(
        r["value"],
        format!("(Ok {}(Nil)))))))", want.concat()),
        "{r}"
    );
    let r = eval(format!("(walk-dir \"{d}/tree/empty\")"));
    assert_eq!(r["value"], "(Ok (Nil))", "{r}");
    let r = eval(format!("(walk-dir \"{d}/missing\")"));
    assert_eq!(
        r["value"],
        format!("(Err (Pair \"{d}/missing\" (NotFound)))"),
        "{r}"
    );
    let r = eval(format!("(walk-dir \"{d}/tree/a.txt\")"));
    let v = r["value"].as_str().unwrap();
    assert!(
        v.starts_with(&format!("(Err (Pair \"{d}/tree/a.txt\" (Other ")),
        "{r}"
    );
    drop(w);
}

/// An unknown name std has is hinted at the std name and the `use` that reaches it, through
/// every MCP tool that checks code (plan Task 9); written as the hint says, it works.
#[test]
fn unknown_std_names_are_hinted() {
    let tmp = scratch("unknown_std_names_are_hinted");
    let w = Worker::open(tmp.path().join("code.db")).unwrap();
    let call = |tool: &'static str, input: Value| {
        w.call_blocking(move |st| tools::dispatch(st, tool, input))
    };
    let hint = |tool: &'static str, input: Value| -> String {
        let ds = call(tool, input).expect_err(tool);
        assert_eq!(ds[0].code, "resolve.unknown_var", "{ds:#?}");
        ds[0].hint.clone().unwrap_or_default()
    };
    let want = "std has `lib.std.string.split`: add `(use std.string)` and write `split`";
    let bad = "(def g (fn (s) (string-split \",\" s)))";
    assert_eq!(hint("define", json!({"source": bad})), want);
    assert_eq!(
        hint("typeof", json!({"expr": "(string-split \",\" \"a,b\")"})),
        want
    );
    assert_eq!(
        hint("eval", json!({"expr": "(string-split \",\" \"a,b\")"})),
        want
    );
    call(
        "define",
        json!({"source": "(use std.string) (def g (fn (s) (split \",\" s)))"}),
    )
    .unwrap_or_else(|ds| panic!("define: {ds:#?}"));
    assert_eq!(hint("update", json!({"name": "g", "source": bad})), want);
    let r =
        call("eval", json!({"expr": "(g \"a,b\")"})).unwrap_or_else(|ds| panic!("eval: {ds:#?}"));
    assert_eq!(r["value"], "(Cons \"a\" (Cons \"b\" (Nil)))", "{r}");
    // A law's and a spec property's bodies.
    let law = "(law l (eq (string-split \"a\" \",\") (Nil)))";
    assert_eq!(hint("define", json!({"source": law})), want);
    let spec = "(spec g : (-> String (List String)) \
                (prop p (fn () (eq (g \"a\") (string-split \"a\" \",\")))))";
    assert_eq!(hint("define", json!({"source": spec})), want);
    // A debug session's expression, and a probe in one.
    let expr = "(string-split \",\" \"a,b\")";
    assert_eq!(hint("debug_start", json!({"expr": expr})), want);
    let r = call("debug_start", json!({"expr": "(g \"a,b\")"}))
        .unwrap_or_else(|ds| panic!("debug_start: {ds:#?}"));
    let id = r["session"].as_u64().unwrap();
    let probe = json!({"session": id, "frame": 0, "expr": expr});
    assert_eq!(hint("debug_eval", probe), want);
    // An exact match is the whole hint: no near misses from the real std after it.
    assert_eq!(
        hint("eval", json!({"expr": "(map.get 1 (map-empty))"})),
        "std has `lib.std.map.map-get`: add `(use std.map)` and write `map-get`"
    );
    drop(w);
}

/// S1: every exported std function with two or more parameters, with its argument-order category
/// and parameter names, as the reviewed inventory settled them. A def added or reordered without
/// a row here fails: decide its order first (the rule in INSTRUCTIONS).
const ORDER: &[(&str, &str, &str)] = &[
    ("array.array-map", "already compliant", "f a"),
    ("array.array-fold", "already compliant", "f init a"),
    ("array.array-fill", "subject-last", "x a"),
    ("bytes.bytes-index-of", "subject-last", "needle b"),
    ("bytes.bytes-starts-with", "subject-last", "prefix b"),
    ("bytes.bytes-split-at", "subject-last", "i b"),
    ("bytes.bytes-eq-ct", "exempt", "a b"),
    ("float.approx-eq", "already compliant", "rel abs x y"),
    ("float.float-clamp", "subject-last", "lo hi x"),
    ("float.lerp", "already compliant", "a b t"),
    ("float.float-min", "exempt", "x y"),
    ("float.float-max", "exempt", "x y"),
    ("float.round-to", "already compliant", "digits x"),
    ("fmt.fmt-int-pad", "subject-last", "width n"),
    ("fmt.fmt-float-fixed", "already compliant", "digits x"),
    ("fmt.fmt-float-sci", "already compliant", "digits x"),
    ("fmt.fmt-percent", "already compliant", "digits x"),
    ("fmt.fmt-pad-left", "subject-last", "width s"),
    ("fmt.fmt-pad-right", "subject-last", "width s"),
    ("fmt.fmt-template", "subject-last", "tmpl args"),
    ("fmt.fmt-template!", "subject-last", "tmpl args"),
    ("fs.io-error-message", "already compliant", "p e"),
    ("fs.write-lines", "subject-last", "xs p"),
    ("fs.append-lines", "subject-last", "xs p"),
    ("hashmap.hm-put", "subject-last", "k v m"),
    ("hashmap.hm-get", "subject-last", "k m"),
    ("hashmap.hm-has", "subject-last", "k m"),
    ("hashmap.hm-remove", "subject-last", "k m"),
    ("hashmap.hm-update", "subject-last", "f k m"),
    ("hashmap.hm-fold", "already compliant", "f acc m"),
    ("hashtrie.ht-put", "subject-last", "k v t"),
    ("hashtrie.ht-get", "subject-last", "k t"),
    ("hashtrie.ht-has", "subject-last", "k t"),
    ("hashtrie.ht-remove", "subject-last", "k t"),
    ("hashtrie.ht-fold", "already compliant", "f acc t"),
    ("hashtrie.ht-map", "already compliant", "f t"),
    ("hashtrie.ht-union", "exempt", "a b"),
    ("heap.heap-insert", "subject-last", "x h"),
    ("heap.heap-merge", "exempt", "h1 h2"),
    ("heap.heap-from-list-by", "already compliant", "cmp xs"),
    (
        "http.client-with",
        "no subject",
        "extra-ca redirects body per-host",
    ),
    ("http.get", "subject-last", "s cl"),
    ("http.header-get", "subject-last", "name hs"),
    ("http.parse-request", "subject-last", "chunk p"),
    ("http.parse-response", "subject-last", "chunk p"),
    ("http.post", "subject-last", "s ct body cl"),
    ("http.request", "subject-last", "req cl"),
    ("http.request-parser", "no subject", "max-head max-body"),
    ("http.text", "no subject", "code s"),
    ("http.html", "no subject", "code s"),
    ("http.bytes", "no subject", "code ctype b"),
    ("http.stream", "no subject", "code ctype producer"),
    ("http.json", "no subject", "code j"),
    ("http.redirect", "no subject", "code location"),
    ("http.with-header", "subject-last", "k v resp"),
    (
        "http.make-request",
        "no subject",
        "method target headers body",
    ),
    ("http.req-header", "subject-last", "name req"),
    ("http.req-param", "subject-last", "name req"),
    ("http.req-query-get", "subject-last", "name req"),
    ("http.route", "no subject", "method pattern h"),
    ("http.route-get", "no subject", "pattern h"),
    ("http.route-post", "no subject", "pattern h"),
    ("http.route-put", "no subject", "pattern h"),
    ("http.route-patch", "no subject", "pattern h"),
    ("http.route-delete", "no subject", "pattern h"),
    ("http.route-head", "no subject", "pattern h"),
    ("http.route-options", "no subject", "pattern h"),
    ("http.route-any", "no subject", "pattern h"),
    ("http.mount", "subject-last", "prefix sub parent"),
    ("http.router-wrap", "subject-last", "mw r"),
    ("http.wrap", "exempt", "outer inner"),
    ("http.timeout-each", "subject-last", "ms h"),
    ("http.limit-body", "subject-last", "n h"),
    ("http.cors", "subject-last", "origin h"),
    (
        "http.server-opts",
        "no subject",
        "max-head max-body request-timeout idle-timeout max-connections",
    ),
    ("http.http-serve", "subject-last", "opts app l"),
    ("http.server-stop", "subject-last", "grace srv"),
    ("http.http-test", "subject-last", "req app"),
    ("http.http-test-raw", "subject-last", "input app"),
    ("http.response-parser", "no subject", "method mx"),
    ("http.url-resolve", "already compliant", "base ref"),
    ("int.min", "exempt", "a b"),
    ("int.max", "exempt", "a b"),
    ("int.clamp", "subject-last", "lo hi x"),
    ("int.pow", "exempt", "b n"),
    ("int.gcd", "exempt", "a b"),
    ("json.json-get", "subject-last", "key j"),
    ("json.json-at", "subject-last", "i j"),
    ("json.json-pretty", "already compliant", "indent j"),
    ("list.append", "exempt", "xs ys"),
    ("list.map", "already compliant", "f xs"),
    ("list.filter", "already compliant", "p xs"),
    ("list.fold", "already compliant", "f acc xs"),
    ("list.fold-right", "already compliant", "f z xs"),
    ("list.nth", "subject-last", "i xs"),
    ("list.take", "subject-last", "n xs"),
    ("list.drop", "subject-last", "n xs"),
    ("list.zip", "exempt", "xs ys"),
    ("list.range", "no subject", "lo hi"),
    ("list.any", "already compliant", "p xs"),
    ("list.all", "already compliant", "p xs"),
    ("list.find", "already compliant", "p xs"),
    ("list.concat-map", "already compliant", "f xs"),
    ("list.partition", "already compliant", "p xs"),
    ("list.sort-by", "already compliant", "key xs"),
    ("list.zip-with", "exempt", "f xs ys"),
    ("list.group-by", "already compliant", "key xs"),
    ("list.intersperse", "subject-last", "sep xs"),
    ("list.chunks", "subject-last", "n xs"),
    ("list.windows", "subject-last", "n xs"),
    ("list.scan", "already compliant", "f acc xs"),
    ("map.map-get", "subject-last", "k m"),
    ("map.map-has", "subject-last", "k m"),
    ("map.map-update", "subject-last", "f k m"),
    ("map.map-put", "subject-last", "k v m"),
    ("map.map-remove", "subject-last", "k m"),
    ("map.map-fold", "already compliant", "f acc m"),
    ("net.take-exact", "subject-last", "n b"),
    ("net.split-until", "subject-last", "d b"),
    ("net.reader-line-max", "subject-last", "m r"),
    ("net.reader-until", "subject-last", "d r"),
    ("net.reader-until-max", "subject-last", "d m r"),
    ("net.reader-exact", "subject-last", "n r"),
    ("net.stream-read", "subject-last", "n s"),
    ("net.stream-write", "subject-last", "b s"),
    ("net.write-string", "subject-last", "text s"),
    ("net.connect-within", "no subject", "ms host port"),
    (
        "net.tls-connect-within",
        "no subject",
        "ms extra-ca host port",
    ),
    ("net.serve", "subject-last", "handler l"),
    ("option.option-map", "already compliant", "f o"),
    ("option.option-bind", "already compliant", "f o"),
    ("option.option-or", "exempt", "o p"),
    ("option.unwrap-or", "subject-last", "d o"),
    ("path.path-join", "exempt", "a b"),
    ("queue.push-front", "subject-last", "x q"),
    ("queue.push-back", "subject-last", "x q"),
    ("random.random-int", "subject-last", "lo hi g"),
    ("random.random-shuffle", "subject-last", "xs g"),
    ("random.random-choose", "subject-last", "xs g"),
    ("regex.regex-match", "subject-last", "re s"),
    ("regex.regex-find", "subject-last", "re s"),
    ("regex.regex-find-all", "subject-last", "re s"),
    ("regex.regex-replace", "subject-last", "re rep s"),
    ("regex.regex-split", "subject-last", "re s"),
    ("regex.match-group", "subject-last", "i m"),
    ("regex.match-named", "subject-last", "name m"),
    ("result.result-map", "already compliant", "f r"),
    ("result.result-map-err", "already compliant", "f r"),
    ("result.result-bind", "already compliant", "f r"),
    ("result.result-or", "exempt", "r s"),
    ("set.set-add", "subject-last", "x s"),
    ("set.set-remove", "subject-last", "x s"),
    ("set.set-has", "subject-last", "x s"),
    ("set.set-union", "exempt", "a b"),
    ("set.set-inter", "exempt", "a b"),
    ("set.set-diff", "exempt", "a b"),
    ("string.join", "subject-last", "sep parts"),
    ("string.split", "subject-last", "sep s"),
    ("string.replace", "subject-last", "old new s"),
    ("string.starts-with", "subject-last", "prefix s"),
    ("string.ends-with", "subject-last", "suffix s"),
    ("string.string-find", "subject-last", "needle s"),
    ("string.repeat", "subject-last", "n s"),
    ("string.pad-left", "subject-last", "width c s"),
    ("string.contains", "subject-last", "needle s"),
    ("string.pad-right", "subject-last", "width c s"),
    ("task.worker-pool", "already compliant", "n f in out"),
    ("task.par-map", "already compliant", "n f xs"),
    (
        "task.with-timeout",
        "already compliant",
        "ms fallback thunk",
    ),
];

/// `(def NAME (fn (PARAMS) …))` or `(def NAME : T (fn (PARAMS) …))` in a std-src file: PARAMS.
/// The search stays inside the def's own top-level form, so a def that is not a function (such
/// as `set-empty`) doesn't pick up the next form's lambda.
fn def_params(src: &str, name: &str) -> Option<String> {
    let at = src.find(&format!("(def {name} "))?;
    let rest = &src[at..];
    let rest = &rest[..rest[1..].find("\n(").map_or(rest.len(), |i| i + 1)];
    let fn_at = rest.find("(fn (")? + "(fn (".len();
    let end = rest[fn_at..].find(')')?;
    Some(
        rest[fn_at..fn_at + end]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
    )
}

#[test]
fn std_argument_order_matches_s1() {
    let mut problems = Vec::new();
    let mut srcs = String::new();
    for e in std::fs::read_dir(dir("std-src")).unwrap() {
        let p = e.unwrap().path();
        if p.extension().is_some_and(|x| x == "al") {
            srcs.push_str(&std::fs::read_to_string(&p).unwrap());
        }
    }
    let c = image();
    let mut matched = vec![false; ORDER.len()];
    for t in exported_terms(&c) {
        let short = rel(&t.name);
        let leaf = short.rsplit('.').next().unwrap();
        let row = ORDER.iter().position(|(n, _, _)| *n == short);
        if let Some(i) = row {
            matched[i] = true;
        }
        let Some(ps) = def_params(&srcs, leaf) else {
            // No `(fn (` in its own form: a value, unless the table has a row for it.
            if row.is_some() {
                problems.push(format!(
                    "{short}: has a row, but cannot read its parameters"
                ));
            }
            continue;
        };
        if ps.split_whitespace().count() < 2 {
            continue;
        }
        match row.map(|i| ORDER[i]) {
            None => problems.push(format!("{short} ({ps}): no row; decide its order")),
            Some((_, _, want)) if want != ps => {
                problems.push(format!("{short}: takes ({ps}), the S1 table says ({want})"))
            }
            Some(_) => {}
        }
    }
    for ((n, _, _), m) in ORDER.iter().zip(&matched) {
        if !m {
            problems.push(format!(
                "{n}: a row for a std function that does not exist or is not exported"
            ));
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// An image made with std 0.4.0 (S1's, the std of the image format before L1's) upgrades to the
/// embedded std, whose Map is opaque since 0.5.0 (L1 A12; plan Task 13). The fixture stands in
/// for 0.4.0: its version and a transparent `std.map.Map` with the constructors 0.5.0 keeps (if
/// hashing changes, repack it; `alang-cli`'s migrate tests say how). Propagation applies the
/// opaque rule (Task 5): user code that takes a Map apart or builds one outside `std.map` goes to todo with
/// `resolve.opaque_ctor`, and code that only calls std.map moves.
#[test]
fn an_image_with_std_0_4_0_upgrades_to_the_opaque_map() {
    let tmp = scratch("an_image_with_std_0_4_0_upgrades");
    let path = tmp.path().join("code.db");
    let p = path.clone();
    big_stack(move || {
        let old = alang_mcp::tree::read_bundle(&dir("tests/fixtures/std-0.4.0")).unwrap();
        assert_eq!(old.manifest.version, "0.4.0");
        let mut c = Codebase::open(&p).unwrap();
        c.install(&old, None, BUILTIN).unwrap();
        c.define(include_str!("fixtures/std-0.4.0-users.al"))
            .unwrap();
        // A dry run changes nothing.
        let dry = c.upgrade("lib.std", &std_bundle(), BUILTIN, true).unwrap();
        assert_eq!(c.libs().unwrap()[0].version, "0.4.0");
        assert!(c.todo().unwrap().is_empty());
        let u = c.upgrade("lib.std", &std_bundle(), BUILTIN, false).unwrap();
        assert_eq!(u, dry);
        assert_eq!(c.libs().unwrap()[0].version, "0.13.1");
        assert!(
            u.changed.iter().any(|ch| ch.name == "lib.std.map.Map"),
            "{:?}",
            u.changed
        );
        let mut todo: Vec<&str> = u.todo.iter().map(|t| t.name.as_str()).collect();
        todo.sort();
        assert_eq!(todo, ["blank", "size"], "{u:?}");
        assert!(u.moved.iter().any(|m| m.name == "count"), "{:?}", u.moved);
        let rows = c.todo().unwrap();
        assert_eq!(rows.len(), 2, "{rows:?}");
        for t in &rows {
            assert!(
                t.reason.starts_with("lib.upgraded: resolve.opaque_ctor:")
                    && t.reason.contains("lib.std.map.Map"),
                "{}: {}",
                t.name,
                t.reason
            );
        }
        // The moved code is usable on the new Map.
        c.define(
            "(use std.list)\n(def three (count (lib.std.map.map-from-list \
             (Cons (Pair 1 1) (Cons (Pair 2 2) (Cons (Pair 3 3) (Nil)))))))",
        )
        .unwrap();
    });
    // And it runs.
    let w = Worker::open(path).unwrap();
    let v = w
        .call_blocking(|st| tools::dispatch(st, "eval", json!({"expr": "three"})))
        .unwrap_or_else(|ds| panic!("eval: {ds:#?}"));
    assert_eq!(v["value"], "3");
    drop(w);
}

/// An image made with std 0.6.0 upgrades to the embedded std (N6 plan Task 10). The fixture stands
/// in for 0.6.0: its version, the http-only `std.http.Url`, a one-error `HttpError`, a `url-parse`
/// with 0.6.0's type, `std.http.internal.key`, which N6 replaced with `internal.origin`, 0.6.0's
/// `std.string.join` (with `std.list.List`), and 0.6.0's `std.net.write-string`, which took a Conn
/// (repack it as the 0.4.0 one says if hashing changes, after `lib remove lib.std --force` on the
/// fresh image). The upgrade binds `url-parse` to the new member, adds std.net's stream functions,
/// and counts the internal name it drops as removed; what used `url-parse` or `string.join`
/// (rewritten in N5a) moves, and what passed a Conn to `write-string`, which takes a Stream since
/// 0.7.0, goes to todo.
#[test]
fn an_image_with_std_0_6_0_upgrades_to_tls_streams() {
    let tmp = scratch("an_image_with_std_0_6_0_upgrades");
    let path = tmp.path().join("code.db");
    big_stack(move || {
        let old = alang_mcp::tree::read_bundle(&dir("tests/fixtures/std-0.6.0")).unwrap();
        assert_eq!(old.manifest.version, "0.6.0");
        let mut c = Codebase::open(&path).unwrap();
        c.install(&old, None, BUILTIN).unwrap();
        c.define("(def parse-it (fn (s) (lib.std.http.url-parse s)))")
            .unwrap();
        c.define("(def greet (fn (c) (lib.std.net.write-string \"hi\" (the Conn c))))")
            .unwrap();
        c.define("(def j (fn (xs) (lib.std.string.join \",\" xs)))")
            .unwrap();
        let dry = c.upgrade("lib.std", &std_bundle(), BUILTIN, true).unwrap();
        assert_eq!(c.libs().unwrap()[0].version, "0.6.0");
        let u = c.upgrade("lib.std", &std_bundle(), BUILTIN, false).unwrap();
        assert_eq!(u, dry);
        assert_eq!(c.libs().unwrap()[0].version, "0.13.1");
        let changed: BTreeSet<&str> = u.changed.iter().map(|ch| ch.name.as_str()).collect();
        for name in [
            "lib.std.http.url-parse",
            "lib.std.http.Url",
            "lib.std.net.write-string",
        ] {
            assert!(changed.contains(name), "{name}: {:?}", u.changed);
        }
        for name in [
            "lib.std.net.stream-read",
            "lib.std.net.stream-write",
            "lib.std.net.tls-connect-within",
        ] {
            assert!(
                u.added.iter().any(|(_, n)| n == name),
                "{name}: {:?}",
                u.added
            );
        }
        let removed: Vec<&str> = u.removed.iter().map(|(_, n)| n.as_str()).collect();
        assert_eq!(removed, ["lib.std.http.internal.key"], "{:?}", u.removed);
        // N5a rewrote join (a balanced join); a caller moves to it.
        for name in ["parse-it", "j"] {
            assert!(
                u.moved.iter().any(|m| m.name == name),
                "{name}: {:?}",
                u.moved
            );
        }
        let todo: Vec<&str> = u.todo.iter().map(|t| t.name.as_str()).collect();
        assert_eq!(todo, ["greet"], "{:?}", u.todo);
    });
}

/// An image made with a std from before 0.10.0, whose std.fs did io, upgrades to std.fs over Fs
/// (V8 plan Task 10). The old std is built here: 0.9.0's `write-lines`, with the `unlines` it
/// calls and std.list's List. A caller's row moves from `[io exn]` to `[Fs]` (nothing goes to todo), and it runs under
/// `with-real-fs`. A `main` that calls it leaves only Fs unhandled, which build handles, so it is
/// not warned about.
#[test]
fn an_image_with_std_0_9_0_upgrades_to_fs_over_an_effect() {
    let tmp = scratch("an_image_with_std_0_9_0_upgrades");
    let dir = tmp.path().to_path_buf();
    big_stack(move || {
        let mut old_std = Codebase::open_in_memory().unwrap();
        old_std
            .define_batches(&[
                "(namespace std.list)\n(data (List a) (Nil) (Cons a (List a)))",
                "(namespace std.string)\n(use std.list)\n(def unlines : (-> (List String) (! [] String)) (fn (xs) \
                 (match xs ((Nil) \"\") ((Cons x r) (string-append x (string-append \"\\n\" (unlines r)))))))",
                "(namespace std.fs)\n(use std.list)\n(use std.string)\n(def write-lines : (-> (List String) String \
                 (! [io exn] (Result Unit IoError))) (fn (xs p) (write-file (unlines xs) p)))",
                "(namespace std)\n(def version : String \"0.9.0\")",
            ])
            .unwrap();
        let old = old_std.pack("std", Some("std"), Some("0.9.0")).unwrap();
        let mut c = Codebase::open_in_memory().unwrap();
        c.install(&old, None, BUILTIN).unwrap();
        c.define("(def save (fn (xs p) (lib.std.fs.write-lines xs p)))")
            .unwrap();
        let before = c.ls("save").unwrap();
        assert!(has_label(&before[0].type_text, "io"), "{before:?}");
        let dry = c.upgrade("lib.std", &std_bundle(), BUILTIN, true).unwrap();
        let u = c.upgrade("lib.std", &std_bundle(), BUILTIN, false).unwrap();
        assert_eq!(u, dry);
        assert_eq!(c.libs().unwrap()[0].version, "0.13.1");
        assert!(
            u.changed
                .iter()
                .any(|ch| ch.name == "lib.std.fs.write-lines"),
            "{:?}",
            u.changed
        );
        assert!(u.moved.iter().any(|m| m.name == "save"), "{:?}", u.moved);
        assert!(u.todo.is_empty(), "{:?}", u.todo);
        let after = c.ls("save").unwrap();
        let t = &after[0].type_text;
        assert!(has_label(t, "Fs") && !has_label(t, "io"), "{t}");
        // A main that calls it performs only Fs, which build and eval handle with with-real-fs
        // (V8 Task 11), so it is not warned about.
        let d = c
            .define("(use std.list) (def main (fn () (save (Cons \"a\" (Nil)) \"out\")))")
            .unwrap();
        assert!(d.warnings.is_empty(), "{:?}", d.warnings);
        // Under with-real-fs it writes the file.
        let out = dir.join("out.txt");
        let out = out.to_str().unwrap();
        assert!(!out.contains(['\\', '"']), "temp dir needs escaping: {out}");
        let v = eval_in(
            &c,
            &format!(
                "(use std.list) (lib.std.fs.with-real-fs (fn () (save (Cons \"a\" (Cons \"b\" (Nil))) \"{out}\")))"
            ),
            &Config::default(),
        );
        assert_eq!(v, "(Ok unit)");
        assert_eq!(std::fs::read_to_string(out).unwrap(), "a\nb\n");
    });
}

/// An image made with std 0.1.0 upgrades to the embedded std (N3 spec; plan Task 10): its
/// dependents move to the new members, and the new modules are usable afterwards.
#[test]
fn an_image_with_std_0_1_0_upgrades_to_the_embedded_std() {
    let tmp = scratch("an_image_with_std_0_1_0_upgrades");
    let path = tmp.path().join("code.db");
    let p = path.clone();
    big_stack(move || {
        let old = alang_mcp::tree::read_bundle(&dir("tests/fixtures/std-0.1.0")).unwrap();
        assert_eq!(old.manifest.version, "0.1.0");
        let mut c = Codebase::open(&p).unwrap();
        c.install(&old, None, BUILTIN).unwrap();
        c.define("(def banner (string-append \"v\" lib.std.version))")
            .unwrap();
        // A dry run changes nothing.
        let dry = c.upgrade("lib.std", &std_bundle(), BUILTIN, true).unwrap();
        assert_eq!(c.libs().unwrap()[0].version, "0.1.0");
        let u = c.upgrade("lib.std", &std_bundle(), BUILTIN, false).unwrap();
        assert_eq!(u, dry);
        // The counts as a real run reports them (std 0.3.0 adds std.net and std.http; 0.5.0 adds
        // std.map's internal walks to-list, keys and values, and the walks-agree law; N6 adds
        // std.net's Stream, stream-read, stream-write, stream-close and tls-connect-within, and
        // std.http's internal scheme (with its spec), the Scheme type, scheme-name, scheme-text?,
        // parts, url-of, default-port, origin (with its spec), rfc-3986 and dial, less
        // internal.key. N5a's list extras add 51: 17 terms, 28 spec props and 6 laws; its string
        // extras and balanced join 37: 10 terms, 24 spec props, 2 laws and 1 assumption; std.float
        // 73: 15 terms and 58 spec props; std.bytes 85: 29 terms, 52 spec props, 1 law and 3
        // assumptions; std.random 71: 2 types, 21 terms, 44 spec props, 2 laws and 2 assumptions;
        // std.queue 74: 2 types, 23 terms, 46 spec props and 3 laws; std.heap 85: 3 types, 31
        // terms, 48 spec props, 1 law and 2 assumptions; std.json's types, accessors and printing
        // 116: 2 types, 45 terms, 64 spec props, 4 laws and 1 assumption; its parsing 70: 35 terms,
        // 24 spec props, 4 laws and 7 assumptions. N7a adds 16 to std.http: the BodyStep type,
        // body-step, te-framing, ows-at and trim-bytes, their spec properties (ows-at's examples,
        // trim-bytes' examples and model: a spec adds one row per property), fields' examples,
        // ows-start and ows-end with their assumptions and an examples property each, and
        // ows-sample; then 72 for the request parser and response head printer (http-server.al: the
        // ServerRequest, ReqPhase, ReqParser and ReqStep types, 39 terms, 25 spec properties, 3
        // laws and req-run's assumption); then 71 for the server's request and response types,
        // builders and accessors (the Body and ServerResponse types, 32 terms, 36 spec properties
        // and the stream-pieces law); then 90 for the router, files and internal.with-authority
        // (the Seg, Route, Router and Choice types, 37 terms, 33 spec properties, stream's pieces
        // among them, and 16 laws); then 45 for middleware (23 terms, 16 spec properties and 6
        // laws); then 71 for the connection core and the server (the Read, Io, ServerOpts, Send,
        // Plan, ConnState and Server types, 44 terms, 9 spec properties and 11 laws); then 4 for
        // files' root check (internal.rel-under and its 3 spec properties); then 21 for streaming,
        // the lingering close and the accept backoff (10 terms: send-pieces, hex-size,
        // stream-shutdown, drain, linger-ms, linger-bytes, backoff, client-reads, one-request and
        // streamer; 5 spec properties: hex-size's 3 and backoff's 2; and 6 laws); then 6 for
        // server-stop (server-stop, abort-line, its 2 spec properties, and the laws
        // send-pieces-says-whole and a-stop-during-the-handler-closes-after-it); then 17 for
        // http-test (9 terms: http-test, http-test-raw, with-st, st-app, ref-io, client-reads-full,
        // sample-status, sample-server-response and headers-kept, less the retired run-mem; 4 spec
        // properties; and 5 laws); then 9 for the JSON builders (json, json-body and the test-only
        // internal.json-500 and internal.post-of; 5 spec properties); then 34 for std.fs over the
        // Fs effect (V8: the effect, its 3 laws, with-memory-fs's 3 conformance rows, 13 terms:
        // with-real-fs, with-memory-fs and 11 internals, the shells' 11 spec properties, and the
        // laws memory-fs-examples, walk-lists-every-file and walk-reports-errors); less 1 in std
        // 0.11.0, array-to-list's assumption (it has div). Then 41 for N5b's std.fmt integers (the
        // FmtError type, 13 terms and 27 spec properties: specs on magnitude, drop-zeros, radix and
        // signed besides the six exports); then 56 for its floats (19 terms and 37 spec properties:
        // specs on cut, strip, decimal, incr, scale, places, pad-digits, text, fixed-text and
        // sci-text besides the three exports); then 25 for its templates (6 terms, 18 spec
        // properties: specs on at? and scan besides the two exports, and scan's assumption);
        // then 150 for std.regex's parser (the RegexError, Ast and St types, 63 terms, 76 spec
        // properties: specs on the scanning, class, parser and printer internals, and 8
        // assumptions); then 111 for its compiler and Pike VM (the Inst, Tree, Regex, Match and
        // Run types, 44 terms, 54 spec properties: specs on the emitter, tree, visited-set and VM
        // internals besides the eight exports, and 8 assumptions); then 50 for find-all, replace,
        // split and the reference model (the Piece type, 23 terms, 19 spec properties, 3 laws and 4
        // assumptions); then 68 for std.hashmap (the Keys, HashSlot, HashTable and HashMap types,
        // 36 terms, 23 spec properties: specs on find and reserve besides the twelve exports, and 5
        // laws; no assumption); then 83 for std.hashtrie (the TrieKeys, TrieNode and HashTrie types, 56
        // terms, 19 spec properties on the twelve exports, and 5 laws; no assumption); then 4 for
        // redirect's requires row (the row, internal.redirect-status? and its 2 spec properties);
        // then 15 for N7b's Respond effect (the effect, the internal.RespondStep type, 9 terms and
        // 4 spec properties); then 7 for its laws; then 10 for P4's std.array index loops (6
        // internal terms: copy-from, snapshot, to-list-from, map-from, fold-from and fill-from;
        // fill-from's assumption; and 3 laws: empty-arrays, array-map-and-fold-read-a-snapshot
        // and array-map-and-fold-call-f-once-per-element).
        assert_eq!(
            (
                u.changed.len(),
                u.added.len(),
                u.removed.len(),
                u.moved.len(),
                u.todo.len()
            ),
            (1, 2625, 0, 1, 0),
            "{u:?}"
        );
        assert_eq!(c.libs().unwrap()[0].version, "0.13.1");
        assert!(u.removed.is_empty(), "{:?}", u.removed);
        assert!(
            u.changed.iter().any(|ch| ch.name == "lib.std.version"),
            "{:?}",
            u.changed
        );
        assert!(
            u.added.iter().any(|(_, n)| n == "lib.std.list.map"),
            "{:?}",
            u.added
        );
        for name in [
            "lib.std.net.addr-parse",
            "lib.std.net.tls-connect-within",
            "lib.std.net.serve",
            "lib.std.http.get",
            "lib.std.http.parse-response",
            "lib.std.json.json-parse",
            "lib.std.random.random-int",
            "lib.std.queue.push-back",
            "lib.std.heap.heap-insert",
            "lib.std.float.float-abs",
            "lib.std.bytes.to-base64",
            "lib.std.fmt.fmt-template",
            "lib.std.regex.regex-find",
            "lib.std.hashmap.hm-put",
            "lib.std.hashtrie.ht-put",
        ] {
            assert!(
                u.added.iter().any(|(_, n)| n == name),
                "{name}: {:?}",
                u.added
            );
        }
        assert!(u.moved.iter().any(|m| m.name == "banner"), "{:?}", u.moved);
        assert!(u.todo.is_empty(), "{:?}", u.todo);
        // Then the new std is usable.
        c.define("(use std.list) (def three (length (Cons 1 (Cons 2 (Cons 3 (Nil))))))")
            .unwrap();
    });
    // An existing image is opened as it is: no second std install.
    let w = Worker::open(path).unwrap();
    let eval = |expr: &str| -> Value {
        let input = json!({"expr": expr});
        w.call_blocking(move |st| tools::dispatch(st, "eval", input))
            .unwrap_or_else(|ds| panic!("eval: {ds:#?}"))
    };
    assert_eq!(eval("banner")["value"], "\"v0.13.1\"");
    assert_eq!(eval("three")["value"], "3");
    // Exactly one library, the embedded std: same version and the same content state.
    let libs = w
        .call_blocking(|st| tools::dispatch(st, "libs", json!({})))
        .unwrap_or_else(|ds| panic!("libs: {ds:#?}"));
    let b = std_bundle();
    assert_eq!(
        libs["libs"],
        json!([{
            "mount": "lib.std",
            "name": "std",
            "version": "0.13.1",
            "state": b.manifest.state.to_string(),
            "source": BUILTIN,
        }]),
        "{libs:#}"
    );
    assert_eq!(b.manifest.version, "0.13.1");
    drop(w);
}

/// `join` concatenates pairwise (N5a A7): joining 3,000 parts of 10,000 chars copies each byte
/// about log2(3000) times, where the old right fold copied the growing tail once per part (about
/// 45 GB here, past the default 5 s timeout). And it stays within the default step budget for
/// 150,000 one-char parts, as the old fold did.
#[test]
fn join_is_not_quadratic() {
    let long = "(use std.list) (use std.string) \
        (let ((s (repeat 10000 \"a\"))) (string-length (join \",\" (map (fn (_) s) (range 0 3000)))))";
    let many = "(use std.list) (use std.string) \
        (string-length (join \"\" (map (fn (_) \"a\") (range 0 150000))))";
    let t_long = big_stack(move || {
        let c = image();
        let start = std::time::Instant::now();
        assert_eq!(eval_in(&c, long, &Config::default()), "30002999");
        start.elapsed()
    });
    eprintln!("join: 3,000 parts of 10,000 chars in {t_long:?} (eval only)");
    // The step budget, not the time, is what binds here.
    assert_eq!(eval_std("", many), "150000");
}

/// Spec §3.2's bucket test over 10,000 draws (N5a A10): too many steps for a property trial
/// (a random-int call costs about 140 eval steps and a draw in a fold loop about 180, so about
/// 5,500 draws fit a trial's 1M steps; this test takes about 2.5M), so it runs under the default
/// eval budget. The counts are pinned, and match the plan's Python reference: any change to the
/// generator shows here.
#[test]
fn std_random_buckets_over_10k_draws() {
    // std.random's own tally is internal (N1 §6), so the test has its own.
    let defs = "(namespace t) (use std.random) (use std.list)\n\
         (def count (fn (g k) (fold (fn (acc _) (match acc ((Pair cs h) (match (random-int 0 3 h) ((Pair x h2)\n\
           (Pair (map (fn (p) (match p ((Pair i c) (if (eq i x) (Pair i (+ c 1)) p)))) cs) h2))))))\n\
           (Pair (map (fn (i) (Pair i 0)) (range 0 4)) g) (range 0 k))))";
    let expr = "(match (t.count (random-from-seed 42) 10000) ((Pair cs _) (map (fn (p) (match p ((Pair _ c) c))) cs)))";
    let t = big_stack(move || {
        let mut c = image();
        c.define(defs)
            .unwrap_or_else(|ds| panic!("{defs}: {ds:#?}"));
        let start = std::time::Instant::now();
        let v = eval_in(&c, expr, &Config::default());
        (v, start.elapsed())
    });
    eprintln!("random: 10,000 bucketed draws in {:?} (eval only)", t.1);
    assert_eq!(t.0, "(Cons 2481 (Cons 2527 (Cons 2494 (Cons 2498 (Nil)))))");
}

/// std.bytes' encoders are not step-heavy (N5a Task 5): 64 KiB goes through to-hex then
/// from-hex, and through to-base64 then from-base64, each round trip in one eval under the
/// default eval budget (about 8.6M and 7.8M steps). The plan's first shape (map and fold over
/// range, an Option accumulator, hex digits decoded by comparison chains) took about 14.7M steps
/// for hex and 10.9M for base64. Output built by prepending (a fold-right of string-append or
/// bytes-append) is not caught here: the interpreter's appends are cheap enough at this size.
#[test]
fn bytes_encodings_handle_64_kib() {
    let table: String = (0..=255u8).map(|b| format!("{b:02x}")).collect();
    for (enc, dec) in [("to-hex", "from-hex"), ("to-base64", "from-base64")] {
        let expr = format!(
            "(use std.list) (use std.bytes) \
             (let ((b (bytes-concat (map (fn (_) #x\"{table}\") (range 0 256))))) \
               (if (eq (bytes-length b) 65536) (eq ({dec} ({enc} b)) (Some b)) false))"
        );
        let t = big_stack(move || {
            let c = image();
            let start = std::time::Instant::now();
            assert_eq!(eval_in(&c, &expr, &Config::default()), "true", "{expr}");
            start.elapsed()
        });
        eprintln!("bytes: 64 KiB through {enc} then {dec} in {t:?} (eval only)");
    }
}

/// The workloads of `queue_operations_are_amortised_constant`, and what each evaluates to. The
/// first checks that the pops come out in push order; the second that the last 1,000 pushes are
/// what is left, newest at the front; the third that every peek sees the right element.
const QUEUE_WORKLOADS: [(&str, &str, &str); 3] = [
    (
        "40,000 push-back then 40,000 pop-front",
        "(use std.list) (use std.queue) \
         (let ((q (fold (fn (q x) (push-back x q)) queue-empty (range 0 40000)))) \
           (match (fold (fn (acc _) (match acc ((Pair next p) (match (pop-front p) \
                    ((None) acc) \
                    ((Some (Pair x p2)) (Pair (if (eq x next) (+ next 1) next) p2)))))) \
                  (Pair 0 q) (range 0 40000)) \
             ((Pair next p) (Pair next (queue-size p)))))",
        "(Pair 40000 0)",
    ),
    (
        "50,000 alternating push-front and pop-back on 1,000 elements",
        "(use std.list) (use std.queue) \
         (let ((q (fold (fn (q i) (if (eq (% i 2) 0) (push-front (+ 1000 (/ i 2)) q) \
                                    (match (pop-back q) ((None) q) ((Some (Pair _ p)) p)))) \
                        (queue-from-list (range 0 1000)) (range 0 50000)))) \
           (eq (queue-to-list q) (reverse (range 25000 26000))))",
        "true",
    ),
    (
        "2,000 peek-front and 2,000 peek-back at the balance boundary (1023 against 3070)",
        "(use std.list) (use std.queue) \
         (let ((b (fold (fn (q x) (push-back x q)) (queue-from-list (range 0 2046)) (range 2046 4093))) \
               (f (fold (fn (q x) (push-front x q)) (queue-from-list (range 0 2046)) (range 2046 4093)))) \
           (+ (fold (fn (n _) (if (eq (peek-front b) (Some 0)) (+ n 1) n)) 0 (range 0 2000)) \
              (fold (fn (n _) (if (eq (peek-back f) (Some 2045)) (+ n 1) n)) 0 (range 0 2000))))",
        "4000",
    ),
];

/// std.queue is O(1) amortised (N5a Task 7), each workload in one eval under the default eval
/// budget:
/// - 40,000 pushes at the back, then as many pops at the front. About 216 steps per element
///   (8.64M): about 29 steps an element for each `fold` over `range`, and about 80 for each queue
///   operation with its callback, rebalances included. 100,000 would take about 21.6M, mostly
///   the fold/range overhead, so the size is 40,000.
/// - 50,000 alternating pushes at the front and pops at the back of a 1,000-element queue (about
///   5.8M). Each rebalance leaves about 500 a side and the next comes when the back is down to
///   about 250, so one about every 500 operations.
/// - 2,000 peeks at each end of a queue on the balance boundary (1023 against 3070, and the
///   mirror), where a pop rebalances. Peeks never rebalance; peeks through pops did, every time,
///   and ran out of the budget.
///
/// A deque that rebalanced on every operation, or a list with appends at its end, needs O(n)
/// steps an operation and runs out of the budget.
#[test]
fn queue_operations_are_amortised_constant() {
    for (what, expr, want) in QUEUE_WORKLOADS {
        let t = big_stack(move || {
            let c = image();
            let start = std::time::Instant::now();
            assert_eq!(eval_in(&c, expr, &Config::default()), want, "{what}");
            start.elapsed()
        });
        eprintln!("queue: {what} in {t:?} (eval only)");
    }
}

/// The workloads of `heap_operations_are_logarithmic`, and what each evaluates to. The inserted
/// elements are a permutation of 0..n (x * 7919 mod n), so the pops must come out as 0, 1, 2, …;
/// the second counts the peeks that see 0 and sums the sizes; the third sums the merged sizes.
const HEAP_WORKLOADS: [(&str, &str, &str); 4] = [
    (
        "4,000 inserts then 4,000 pops",
        "(use std.list) (use std.heap) \
         (let ((h (fold (fn (h x) (heap-insert (% (* x 7919) 4000) h)) heap-empty (range 0 4000)))) \
           (match (fold (fn (acc _) (match acc ((Pair next g) (match (heap-pop-min g) \
                    ((None) acc) \
                    ((Some (Pair x g2)) (Pair (if (eq x next) (+ next 1) next) g2)))))) \
                  (Pair 0 h) (range 0 4000)) \
             ((Pair next g) (Pair next (heap-size g)))))",
        "(Pair 4000 0)",
    ),
    (
        "20,000 peeks and sizes on a 2,000-element heap",
        "(use std.list) (use std.heap) \
         (let ((h (heap-from-list (map (fn (x) (% (* x 7919) 2000)) (range 0 2000))))) \
           (fold (fn (k _) (if (eq (heap-peek-min h) (Some 0)) (+ k (heap-size h)) k)) 0 (range 0 20000)))",
        "40000000",
    ),
    (
        "1,000 merges of two 2,000-element heaps",
        "(use std.list) (use std.heap) \
         (let ((h (heap-from-list (map (fn (x) (% (* x 7919) 2000)) (range 0 2000)))) \
               (g (heap-from-list (map (fn (x) (% (* x 7907) 2000)) (range 0 2000))))) \
           (fold (fn (k _) (+ k (heap-size (heap-merge h g)))) 0 (range 0 1000)))",
        "4000000",
    ),
    (
        "3 merges of an 8,000-element heap into one-element heaps of another order",
        "(use std.list) (use std.heap) \
         (let ((g (heap-from-list (map (fn (x) (- 8000 x)) (range 0 8000))))) \
           (fold (fn (k i) (match (heap-pop-min (heap-merge (heap-from-list-by (fn (a b) (compare a b)) (Cons i (Nil))) g)) \
                             ((Some (Pair x h)) (+ k (+ x (heap-size h)))) ((None) k))) \
                 0 (range 0 3)))",
        "24002",
    ),
];

/// std.heap's operations are O(log n), and its peek and size O(1) (N5a Task 8), each workload
/// in one eval under the default eval budget (10M steps):
/// - 4,000 inserts then 4,000 pops: about 5.1M steps, about 1,280 an element for an insert and
///   a pop together (each merge level costs about 80 steps, and the fold/range overhead about 29
///   a fold). 8,000 would take about 10.3M, past the budget.
/// - 20,000 peeks and sizes on a 2,000-element heap: about 2.4M, of which building the heap is
///   about 0.95M (about 470 an insert), so about 71 steps an iteration. A peek through
///   heap-pop-min (about 760 steps a pop here) takes about 17.5M and runs out of the budget.
/// - 1,000 merges of two 2,000-element heaps: about 3.3M, of which building the heaps is about
///   2.1M, so about 1,160 steps a merge.
/// - 3 merges of an 8,000-element compare-ordered heap into one-element heaps ordered by a
///   given comparison (N5a A29), each rebuilding the 8,000 elements: about 5.1M, of which
///   building the heap (descending inserts, a cheap left chain) is about 1.2M, so about 1.3M
///   (about 164 steps an element) a merge. Inserting the elements one at a time instead (each
///   goes down the right spine, as the heap's pre-order is ascending) takes about 8.4M a merge.
///
/// A merge down the left spines (unbounded in a leftist heap), a peek or size through pops, a
/// merge that re-inserts one heap's elements, or a rebuild by inserts runs out of the budget.
#[test]
fn heap_operations_are_logarithmic() {
    for (what, expr, want) in HEAP_WORKLOADS {
        let t = big_stack(move || {
            let c = image();
            let start = std::time::Instant::now();
            assert_eq!(eval_in(&c, expr, &Config::default()), want, "{what}");
            start.elapsed()
        });
        eprintln!("heap: {what} in {t:?} (eval only)");
    }
}

/// A HashMap holds its key functions, so eq/compare/hash/show at it are refused when the code is
/// checked (N5b Q1 (a)): two maps with the same bindings can sit in different slots, and a layout
/// comparison would call them different. `hm-to-sorted-list` is the comparable view.
#[test]
fn hashmaps_are_not_compared_or_shown() {
    let mut c = image();
    for src in [
        "(use std.hashmap) (def bad-eq (fn (a b) (eq (the (HashMap Int Int) a) b)))",
        "(use std.hashmap) (def bad-show (fn (a) (show (the (HashMap Int Int) a))))",
        "(use std.hashmap) (def bad-compare (fn (a b) (compare (the (HashMap Int Int) a) b)))",
        "(use std.hashmap) (def bad-hash (fn (a) (hash (the (HashMap Int Int) a))))",
    ] {
        let ds = c.define(src).unwrap_err();
        assert!(
            ds.iter().any(|d| d.code == "type.not_first_order"),
            "{src}: {ds:#?}"
        );
    }
    c.define(
        "(use std.hashmap) (def same (fn (a b) (eq (hm-to-sorted-list (the (HashMap Int Int) a)) \
         (hm-to-sorted-list b))))",
    )
    .unwrap_or_else(|ds| panic!("{ds:#?}"));
}

/// std.hashmap is O(1) amortised (N5b Task 7): 10,000 puts, a removal of every even key and
/// 10,000 gets in one eval under the default budget (10M steps). About 5.8M steps: about 315 a
/// put (rebuilds and the fold over range included) and about 175 a removal or a get. 20,000 of
/// each would take about 11.5M, past the budget, so the size is 10,000. A table that never
/// grew fills up, and one that rebuilt on every put needs O(n) steps a put; either runs out.
/// The sum is 2 × (1 + 3 + … + 9,999) = 2 × 5,000² = 50,000,000.
#[test]
fn hashmap_operations_are_amortised_constant() {
    let expr = "(use std.list) (use std.hashmap) \
        (let ((m (hm-new))) (do \
          (fold (fn (u i) (hm-put i (* i 2) m)) unit (range 0 10000)) \
          (fold (fn (u i) (hm-remove (* 2 i) m)) unit (range 0 5000)) \
          (fold (fn (acc i) (match (hm-get i m) ((Some v) (+ acc v)) ((None) acc))) 0 (range 0 10000))))";
    assert_eq!(eval_std("", expr), "50000000");
}

/// A document for `json_printing_is_linear`: 2,000 objects of 7 values each (14,000 values),
/// each with a 61-byte string holding escapes and non-ASCII chars.
const JSON_DOC: &str = "(JArr (map (fn (i) (JObj (Cons (Pair \"id\" (JInt i)) \
    (Cons (Pair \"name\" (JStr \"item \\\"quoted\\\" with a longer plain run of text\\n\\tand é😀 too\")) \
    (Cons (Pair \"tags\" (JArr (Cons (JBool true) (Cons (JNull) (Cons (JFloat 1.5) (Nil)))))) (Nil)))))) \
    (range 0 2000)))";

/// std.json prints in steps linear in the output (N5a Task 9), under the default eval budget
/// (10M steps):
/// - `JSON_DOC` prints compactly (219 kB) in about 5.6M steps, and with an indent of 2 in about
///   6.6M. The size leaves about 1.8x headroom on purpose: 2,500 objects take about 7.0M. The
///   quoting scans runs of plain bytes and cuts one substring at each escape, and the pieces
///   are joined once (the balanced `join`). A quote that cut a piece per char took about 15.2M
///   steps for 2,500 objects and runs out of the budget here.
/// - 60,000 large ints (1.2 MB) print in about 7.9M steps (about 93 an element to print, the
///   rest building the list). A string-append fold over the pieces (copying the output so far
///   once per piece) takes about the same steps but quadratic time: 1.6 s for 40,000 and about
///   3.7 s for 60,000, where the balanced join takes about 0.3-0.6 s. The step budget can't tell
///   them apart, so this row bounds the eval thread's CPU time (`thread_cpu_time`) at 2.0 s
///   instead (about 3.3x the linear figure, 1.85x below the quadratic one). CPU time, not wall
///   time: a loaded machine stretches wall time a lot (a 3 s wall timeout failed at load 66),
///   while the CPU the eval itself spends is much less sensitive, though slower cores (a loaded
///   scheduler moving the thread to an efficiency core), SMT contention or throttling can raise
///   it somewhat. The wall timeout is a generous 60 s so load can't trip it.
///
/// Eval results don't report a step count, so the test can't compare 1,000 against 2,000
/// objects; the budget (and for the ints, the CPU bound) is the check.
#[test]
fn json_printing_is_linear() {
    let doc = |f: &str| {
        format!(
            "(use std.list) (use std.json) \
             (match ({f} {JSON_DOC}) ((Ok t) (string-length t)) ((Err _) -1))"
        )
    };
    let ints = "(use std.list) (use std.json) \
        (match (json-print (JArr (map (fn (i) (JInt (- 4611686018427387903 i))) (range 0 60000)))) \
          ((Ok t) (string-length t)) ((Err _) -1))"
        .to_string();
    let patient = Config {
        timeout: Duration::from_secs(60),
        ..Config::default()
    };
    // Headroom for slower cores and contention, which inflate CPU time somewhat.
    let max_cpu = Duration::from_millis(2000);
    for (what, expr, cfg, want, cpu_bound) in [
        (
            "JSON_DOC through json-print",
            doc("json-print"),
            Config::default(),
            "218891",
            None,
        ),
        (
            "JSON_DOC through json-pretty 2",
            doc("json-pretty 2"),
            Config::default(),
            "318892",
            None,
        ),
        (
            "60,000 large ints through json-print",
            ints,
            patient,
            "1200001",
            Some(max_cpu),
        ),
    ] {
        let (t, cpu) = big_stack(move || {
            let c = image();
            let start = std::time::Instant::now();
            let cpu_start = thread_cpu_time();
            assert_eq!(eval_in(&c, &expr, &cfg), want, "{what}");
            let cpu = cpu_start.zip(thread_cpu_time()).map(|(a, b)| b - a);
            (start.elapsed(), cpu)
        });
        eprintln!("json: {what} in {t:?} wall, {cpu:?} CPU (eval only)");
        match (cpu_bound, cpu) {
            (Some(bound), Some(cpu)) => assert!(
                cpu < bound,
                "{what}: {cpu:?} of CPU, over {bound:?}: printing is no longer linear in time \
                 (the balanced join takes about 0.3-0.6 s, a string-append fold about 3.7 s)"
            ),
            (Some(bound), None) => eprintln!(
                "json: {what}: no thread CPU clock here, so the {bound:?} CPU bound was skipped"
            ),
            (None, _) => {}
        }
    }
}

/// CPU time the calling thread has spent (`CLOCK_THREAD_CPUTIME_ID`): much less sensitive to
/// load than wall time, though slower cores or contention can raise it somewhat. `None` where
/// the clock isn't wired up or the call fails.
#[cfg(all(
    any(target_os = "macos", target_os = "linux"),
    target_pointer_width = "64"
))]
fn thread_cpu_time() -> Option<Duration> {
    // `struct timespec` on 64-bit macOS and Linux; declared here rather than taking a libc
    // dependency for one call.
    #[repr(C)]
    struct Timespec {
        tv_sec: i64,
        tv_nsec: i64,
    }
    unsafe extern "C" {
        fn clock_gettime(clock: i32, tp: *mut Timespec) -> i32;
    }
    #[cfg(target_os = "macos")]
    const CLOCK_THREAD_CPUTIME_ID: i32 = 16;
    #[cfg(target_os = "linux")]
    const CLOCK_THREAD_CPUTIME_ID: i32 = 3;
    let mut ts = Timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `ts` is a valid, writable `timespec` for the call's duration.
    let rc = unsafe { clock_gettime(CLOCK_THREAD_CPUTIME_ID, &mut ts) };
    (rc == 0).then(|| Duration::new(ts.tv_sec as u64, ts.tv_nsec as u32))
}

#[cfg(not(all(
    any(target_os = "macos", target_os = "linux"),
    target_pointer_width = "64"
)))]
fn thread_cpu_time() -> Option<Duration> {
    None
}

/// A JSON array of `n` objects `{"id":i,"name":"item i é","tags":["a","b\n"],"v":i.5}` (9 values
/// each), the documents `json_handles_100_kb_documents` parses.
fn json_objects(n: usize) -> String {
    let items: Vec<String> = (0..n)
        .map(|i| format!(r#"{{"id":{i},"name":"item {i} é","tags":["a","b\n"],"v":{i}.5}}"#))
        .collect();
    format!("[{}]", items.join(","))
}

/// `text` as an alang string literal: `\` and `"` escaped, every other char as it is (alang
/// strings may hold raw newlines and controls).
fn alang_string(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

/// fmt-template is linear in steps (N5b Task 3), under the default eval budget (10M steps): a
/// 104 kB template (2,001 runs of 50 plain bytes between 2,000 holes, built here and passed as a
/// literal) fills in about 2.5M steps, about 2.45M of them in fmt-template itself (building the
/// arguments takes about 0.07M), so about 24 steps a template byte. The scanner reads the
/// template's bytes (`string->bytes`, then `bytes-get`) and cuts one substring per hole or
/// escape, never one per byte. The wall timeout is a generous 60 s so load can't trip it.
#[test]
fn fmt_template_handles_100_kb() {
    let tmpl = vec!["a".repeat(50); 2001].join("{}");
    assert_eq!(tmpl.len(), 104_050);
    let expr = format!(
        "(use std.list) (use std.fmt) \
         (match (fmt-template {} (map (fn (i) (show i)) (range 0 2000))) \
           ((Ok s) (string-length s)) ((Err _) -1))",
        alang_string(&tmpl)
    );
    let patient = Config {
        timeout: Duration::from_secs(60),
        ..Config::default()
    };
    assert_eq!(
        big_stack(move || eval_in(&image(), &expr, &patient)),
        "106940"
    );
}

/// The strings of a shown `(Cons "a" (Cons "b" … (Nil)))`, unescaped (`\"`, `\\`, `\n`, `\t`,
/// `\r`).
fn parse_string_list(shown: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut chars = shown.chars();
    while let Some(c) = chars.next() {
        if c != '"' {
            continue;
        }
        let mut s = String::new();
        loop {
            match chars.next().expect("unterminated string") {
                '"' => break,
                '\\' => match chars.next().expect("dangling escape") {
                    'n' => s.push('\n'),
                    't' => s.push('\t'),
                    'r' => s.push('\r'),
                    e => s.push(e),
                },
                c => s.push(c),
            }
        }
        out.push(s);
    }
    out
}

/// show's shortest digits of |f| and the exponent of the first: 1234.5 is ("12345", 3). show
/// and Rust's `{:e}` print the same shortest digits (show is `{:?}`, alang_syntax::format_float).
fn shortest(f: f64) -> (String, i32) {
    let s = format!("{:e}", f.abs());
    let (m, e) = s.split_once('e').unwrap();
    (
        m.chars().filter(|c| c.is_ascii_digit()).collect(),
        e.parse().unwrap(),
    )
}

/// How many of show's digits of `f` precede the cut after `d` places (fixed) or `d` digits after
/// the first significant one (sci); negative when the cut is left of the first digit.
fn kept(f: f64, d: i32, sci: bool) -> i32 {
    let (_, e) = shortest(f);
    if sci { d + 1 } else { e + 1 + d }
}

/// Whether show's shortest digits of `f`, cut as `kept` says, leave exactly "5": an exact
/// decimal tie.
fn tie_at(f: f64, d: i32, sci: bool) -> bool {
    let (digits, _) = shortest(f);
    let keep = kept(f, d, sci);
    keep >= 0 && keep < digits.len() as i32 && &digits[keep as usize..] == "5"
}

/// `ds` (decimal digits, most significant first) plus one; a carry out of the top adds a digit.
fn increment(ds: &mut Vec<u8>) {
    for d in ds.iter_mut().rev() {
        if *d == 9 {
            *d = 0;
        } else {
            *d += 1;
            return;
        }
    }
    ds.insert(0, 1);
}

/// What std.fmt prints for a finite, non-zero `f` under N5b Q3 (a) (the plan's Appendix A):
/// show's shortest digits cut as `kept` says, rounded half away from zero (the first dropped
/// digit 5 or more rounds up), and padded with zeros past the last one.
fn shown_rounded(f: f64, d: usize, sci: bool) -> String {
    let (digits, mut e) = shortest(f);
    let mut ds: Vec<u8> = digits.bytes().map(|b| b - b'0').collect();
    let keep = kept(f, d as i32, sci);
    if keep < 0 {
        ds.clear();
    } else if (keep as usize) < ds.len() {
        let up = ds[keep as usize] >= 5;
        ds.truncate(keep as usize);
        if up {
            increment(&mut ds);
        }
    } else {
        ds.resize(keep as usize, 0);
    }
    let sign = if f < 0.0 { "-" } else { "" };
    if sci {
        // A carry out of the top (9.995 → 10.00) moves the exponent up one.
        if ds.len() > d + 1 {
            ds.pop();
            e += 1;
        }
        let m: String = ds.iter().map(|d| char::from(b'0' + d)).collect();
        let frac = if d > 0 {
            format!(".{}", &m[1..])
        } else {
            String::new()
        };
        format!("{sign}{}{frac}e{e}", &m[..1])
    } else {
        // ds is the value times 10^d: at least d + 1 digits, the last d after the point.
        while ds.len() < d + 1 {
            ds.insert(0, 0);
        }
        let n: String = ds.iter().map(|d| char::from(b'0' + d)).collect();
        let (int, frac) = n.split_at(n.len() - d);
        if d > 0 {
            format!("{sign}{int}.{frac}")
        } else {
            format!("{sign}{int}")
        }
    }
}

/// fmt-float-fixed and fmt-float-sci print show's shortest digits rounded half away from zero
/// (N5b Q3 (a); `shown_rounded`), and agree with Rust's `{:.N}` and `{:.Ne}` (which round the
/// exact binary value, half to even) wherever the cut falls inside show's digits, except where
/// those digits have an exact tie at the cut: 2.675 at 2 places is 2.68 here, 2.67 in Rust. Past
/// show's digits std.fmt pads them with zeros where Rust prints the binary value's further
/// digits (-8.451138195280555e18 at 0 places: std.fmt's -8451138195280555000, Rust's
/// -8451138195280555008).
#[test]
fn fmt_floats_match_rust_except_at_shortest_ties() {
    // Deterministic doubles: a 64-bit LCG's bit patterns that are finite, plus decimal-looking ones.
    let mut x: u64 = 0x2545_f491_4f6c_dd1d;
    let mut xs: Vec<f64> = Vec::new();
    while xs.len() < 400 {
        x = x
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let f = f64::from_bits(x);
        if f.is_finite() && f.abs() < 1e25 && f.abs() > 1e-25 {
            xs.push(f);
        }
    }
    // 1e15 + 0.25 (exact) lies halfway between two 17-digit decimals: show (and Rust's `{:?}`)
    // print …0.3, so std.fmt's one place is …0.3 where Rust's is …0.2 (past show's digits).
    // 9.995 ties at 2 places and carries (10.00, and 1.00e1 in sci).
    xs.extend([
        2.675,
        2.5,
        -2.5,
        0.125,
        1.005,
        99.995,
        9.995,
        0.1,
        1e21,
        123456.789,
        1e15 + 0.25,
    ]);
    let digits = [0usize, 1, 2, 3, 6];
    // One list of the values: a Cons per call would nest past the reader's depth limit (1,024).
    let lit = |acc: String, f: &f64| format!("(Cons {} {acc})", alang_syntax::format_float(*f));
    let expr = format!(
        "(use std.list) (use std.fmt) (concat-map (fn (x) (concat-map (fn (d) \
         (Cons (fmt-float-fixed d x) (Cons (fmt-float-sci d x) (Nil)))) {})) {})",
        digits
            .iter()
            .rev()
            .fold("(Nil)".to_string(), |acc, d| format!("(Cons {d} {acc})")),
        xs.iter().rev().fold("(Nil)".to_string(), lit)
    );
    let got = big_stack(move || {
        let cfg = Config {
            max_steps: 200_000_000,
            timeout: Duration::from_secs(120),
            ..Config::default()
        };
        eval_in(&image(), &expr, &cfg)
    });
    let ours: Vec<String> = parse_string_list(&got);
    assert_eq!(
        ours.len(),
        xs.len() * digits.len() * 2,
        "one fixed and one sci string per value and digit count: {got}"
    );
    let (mut ties, mut padded) = (Vec::new(), 0);
    let mut i = 0;
    for &f in &xs {
        for &d in &digits {
            for (sci, ours) in [(false, &ours[i]), (true, &ours[i + 1])] {
                let what = format!("{} {d} of {f:?}", if sci { "sci" } else { "fixed" });
                assert_eq!(*ours, shown_rounded(f, d, sci), "{what}");
                let rust = if sci {
                    format!("{f:.d$e}")
                } else {
                    format!("{f:.d$}")
                };
                if *ours == rust {
                    continue;
                }
                let what = format!("{what}: ours {ours}, Rust {rust}");
                if kept(f, d as i32, sci) >= shortest(f).0.len() as i32 {
                    padded += 1;
                } else {
                    assert!(tie_at(f, d as i32, sci), "{what}");
                    ties.push(what);
                }
            }
            i += 2;
        }
    }
    eprintln!(
        "fmt floats: {} ties at show's digits, {padded} differences past them:\n  {}",
        ties.len(),
        ties.join("\n  ")
    );
    // The decimal-looking ties, by name (each differs from Rust's).
    for tie in [
        "fixed 2 of 2.675: ours 2.68, Rust 2.67",
        "sci 2 of 2.675: ours 2.68e0, Rust 2.67e0",
        "fixed 0 of 2.5: ours 3, Rust 2",
        "sci 0 of 2.5: ours 3e0, Rust 2e0",
        "fixed 0 of -2.5: ours -3, Rust -2",
        "sci 0 of -2.5: ours -3e0, Rust -2e0",
        "fixed 2 of 0.125: ours 0.13, Rust 0.12",
        "sci 1 of 0.125: ours 1.3e-1, Rust 1.2e-1",
        "fixed 2 of 1.005: ours 1.01, Rust 1.00",
        "sci 2 of 1.005: ours 1.01e0, Rust 1.00e0",
        "fixed 2 of 9.995: ours 10.00, Rust 9.99",
        "sci 2 of 9.995: ours 1.00e1, Rust 9.99e0",
    ] {
        assert!(ties.iter().any(|t| t == tie), "{tie} not among {ties:#?}");
    }
}

/// Eval steps a byte that regex matching may take in `regex_matching_is_linear`: 1.5 times the
/// worst of the three patterns measured on 1,000 a's ((a|a)*b about 2,070 steps a byte, (a*)*b
/// about 1,850, (?:a+)+b about 1,140; compiling and building the input included).
const PER_BYTE: usize = 3_100;
/// The same for `regex-find-all` of `x*` on n a's (an empty match at every byte, so a search
/// from every position): about 1,330 steps a byte, times 1.5.
const FIND_ALL_PER_BYTE: usize = 2_000;
/// The same for `regex-replace` of `a` by `<$0>` on n a's (a match at every byte): about 1,870
/// steps a byte, times 1.5.
const REPLACE_PER_BYTE: usize = 2_800;

/// Regex matching is linear in the input (N5b spec §3.1): `(a|a)*b`, `(a*)*b` and `(?:a+)+b` on n
/// a's with no b stay within the same steps a byte at n = 1,000 and n = 8,000. A backtracking
/// matcher takes exponential time on these; a quadratic one exceeds the budget at 8,000. So do
/// find-all and replace with a match at every position (each search resumes where the last
/// stopped).
#[test]
fn regex_matching_is_linear() {
    let mut cases: Vec<(String, usize, String)> = Vec::new();
    for n in [1_000usize, 8_000] {
        for pattern in ["(a|a)*b", "(a*)*b", "(?:a+)+b"] {
            cases.push((
                format!(
                    "(match (regex-compile \"{pattern}\") ((Ok re) (regex-match re (repeat {n} \"a\"))) ((Err _) true))"
                ),
                PER_BYTE * n,
                "false".into(),
            ));
        }
        cases.push((
            format!(
                "(match (regex-compile \"x*\") ((Ok re) (length (regex-find-all re (repeat {n} \"a\")))) ((Err _) -1))"
            ),
            FIND_ALL_PER_BYTE * n,
            (n + 1).to_string(),
        ));
        cases.push((
            format!(
                "(match (regex-compile \"a\") ((Ok re) (string-length (regex-replace re \"<$0>\" (repeat {n} \"a\")))) ((Err _) -1))"
            ),
            REPLACE_PER_BYTE * n,
            (3 * n).to_string(),
        ));
    }
    for (body, budget, want) in cases {
        let expr = format!("(use std.regex) (use std.string) (use std.list) {body}");
        let cfg = Config {
            max_steps: budget as u64,
            timeout: Duration::from_secs(120),
            ..Config::default()
        };
        let shown = expr.clone();
        let got = big_stack(move || eval_in(&image(), &expr, &cfg));
        assert_eq!(got, want, "{shown} within {budget} steps");
    }
}

/// Every regex offset is a byte offset (N5b B15): spans count the bytes of multibyte scalars, and
/// find-all, split and replace cut the subject at them.
#[test]
fn regex_offsets_are_bytes() {
    let got = eval_std(
        "",
        "(use std.regex) (use std.list) \
         (match (regex-compile \"b\") ((Ok re) (match (regex-find re \"ééb\") \
           ((Some m) (Pair (match-start m) (match-end m))) ((None) (Pair -1 -1)))) ((Err _) (Pair -2 -2)))",
    );
    assert_eq!(got, "(Pair 4 5)");
    let got = eval_std(
        "",
        "(use std.regex) (use std.list) \
         (match (regex-compile \"é\") ((Ok re) (Pair (regex-split re \"aéb\") \
           (Pair (map match-start (regex-find-all re \"éaé\")) (regex-replace re \"[$0]\" \"aéb\")))) \
           ((Err _) (Pair (Nil) (Pair (Nil) \"\"))))",
    );
    assert_eq!(
        got,
        "(Pair (Cons \"a\" (Cons \"b\" (Nil))) (Pair (Cons 0 (Cons 3 (Nil))) \"a[é]b\"))"
    );
}

/// std.json parses in steps linear in the text (N5a Task 10), under the default eval budget (10M
/// steps):
/// - 1,800 objects (112 kB, 9 values each) parse in about 5.1M steps, about 2,850 an object, so
///   about 3,400 of them (214 kB) fit the budget; 900 of them (55 kB) parse and print back in
///   about 4.1M.
/// - 300 strings of 1,000 plain chars (300 kB) parse in about 4.8M steps, about 16 a byte. The
///   parser reads the text's bytes (`string->bytes`, then `bytes-get`) and cuts one substring per
///   plain run. Reading chars with `string-char-at` (the plan's prototype) took about 13.9M steps
///   here, and cutting a substring per char about 14.8M: both run out of the budget.
#[test]
fn json_handles_100_kb_documents() {
    let objects = json_objects(1800);
    let half = json_objects(900);
    assert_eq!((objects.len(), half.len()), (111_871, 54_571));
    let para: String = "The quick brown fox jumps over the lazy dog, and then naps. "
        .repeat(17)
        .chars()
        .take(1000)
        .collect();
    let strings = format!("[{}]", vec![format!("\"{para}\""); 300].join(","));
    let count = |doc: &str| {
        format!(
            "(use std.list) (use std.json) \
             (match (json-parse {}) ((Ok (JArr xs)) (length xs)) (_ -1))",
            alang_string(doc)
        )
    };
    let reprint = format!(
        "(use std.json) (match (json-parse {}) \
           ((Ok j) (match (json-print j) ((Ok t) (string-length t)) ((Err _) -2))) ((Err _) -1))",
        alang_string(&half)
    );
    for (what, expr, want) in [
        (
            "1,800 objects (112 kB) through json-parse",
            count(&objects),
            "1800",
        ),
        (
            "900 objects (55 kB) through json-parse and json-print",
            reprint,
            "54571",
        ),
        (
            "300 strings of 1,000 chars (300 kB) through json-parse",
            count(&strings),
            "300",
        ),
    ] {
        let t = big_stack(move || {
            let c = image();
            let start = std::time::Instant::now();
            assert_eq!(eval_in(&c, &expr, &Config::default()), want, "{what}");
            start.elapsed()
        });
        eprintln!("json: {what} in {t:?} (eval only)");
    }
}
