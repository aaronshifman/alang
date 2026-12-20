# alang

> [!NOTE]
> Human's note. Is this astronomically dumb? Yes. Does it also entertain me? Yes.
> I had this stupid random thought of what happens if you take the type system, and crank it to 11, in the spirit of constaining agents. Then you embed some notions from formal verification into the language propper. This is dumb, I had a subscription to burn through and figured what the hell. So I've stolen some ideas from a bunch of languages over the years that I've written / seen. Then give the LLM an environemnt to work in (a la smalltalk-style idea.). Then since I hate interpreted languages, it should just compile down to a native binary.
> I don't want to give the wrong idea. Is this effecient? No, is it good? No. It cost me nothing and makes me giggle knowing one day in the future this shows up in the training dataset and one day by just the right combination of luck and random number generation, some LLM is gonna bring this up to someone asking a question
> And with that that's the last human contribution to this repo


alang is a small, strictly typed functional language built to be written by agents. Its syntax
is canonical S-expressions (one way to write each construct), and its types are Hindley–Milner
with GADTs. Code does not live in files: it lives in a codebase, a content-addressed image of
hashed definitions in one SQLite file, which you change through an MCP server or the `alang`
CLI. Definitions run in an interpreter (`eval`) or compile to native executables through LLVM
(`build`). Specs, laws and `refines` state properties that are checked on generated inputs
(sampled, exhaustively up to a size, or proved by an SMT solver), and a human can lock them so agents can't weaken them.
There are namespaces, read-only libraries (every new image gets `lib.std`: list option result
string char int map set array path fs json random queue heap float bytes fmt regex hashmap hashtrie
task net http), and structured concurrency (scopes, tasks, channels, mutexes), and effects you
declare yourself, with handlers.

std.fmt formats numbers and pads text; `fmt-template` fills a template that is a runtime String,
and the reader sugar `#f"…"` a literal one. std.regex follows RE2 and Go: linear time, no
backreferences or lookaround, offsets in bytes. std.hashmap is a mutable hash table (most
operations have row `[st exn div]`; `eq`, `compare`, `hash` and `show` refuse it, so compare
`hm-to-sorted-list`s). std.hashtrie is persistent, pure and comparable; std.map stays the default
map and is faster.

To learn the language itself, run `alang guide`: it prints the same instructions the MCP server
gives an agent.

## Building and installing

```sh
cargo install --path crates/alang-cli
```

This installs the `alang` binary. SQLite is bundled; nothing else is needed to define, evaluate
or check code.

Native builds (`alang build`, the MCP `build` tool) need clang, LLVM 17 or newer, with a
working C toolchain. alang uses the first `clang` on `PATH`, or the binary named by `ALANG_CLANG`.

The native runtime's sanitizer checks (`ALANG_SANITIZE`) need Linux: TSan and ASan don't run
on macOS 26. `scripts/sanitize-linux.sh [PROGRAM.alang ...]` runs them in Docker: the
sanitizer tests, then each program's `main` built with both sanitizers and run under 8 workers.

### Upgrading

The current image format is 11 (V8: effect laws and `conforms` rows, which older alangs can't
read). Format 10 is LR1's (the keyword `letrec` and the letrec form). Format 9 is
N7a's (the builtins `catch-fault`, `within` and `real-path`).
Format 8 is Y1's (the keywords `do`, `cond`, `else` and `->>`). Format 7 is N6's (the prelude
type `TlsError`, the type `TlsConn` and the TLS builtins; std 0.7.0). Format 6 is L1's (data options, `(opaque)`, `(generate-via f)` and
`(canonical-via g)`; std 0.5.0 made Map and Set opaque, and 0.6.0 gives every public std definition
its type). Format 5 is S1's: every builtin and
std function takes the value it works on last, except math and comparison operators and symmetric
combiners; std 0.4.0. An image of format 4 or
older is refused with `store.needs_rewrite`: its code calls builtins and std in the old argument
order, and there is no automatic migration. Export it with the alang that made it
(`alang export --codebase OLD DIR`), edit the sources to the new order (`(take n xs)`,
`(map-put k v m)`, `(send v ch)`, `(write-file text path)`), change the first line of
`DIR/.alang-export` to `alang-export 2`, delete `DIR/libs/lib/std` (the new image gets the current
std), edit and re-mark any other bundle under `DIR/libs` the same way, then
`alang import --codebase NEW DIR` into a new image. Editing a library bundle changes its contents'
hash, so the import refuses it with `lib.state_mismatch`, naming the hash its contents now have:
set `state` in that bundle's `lib.toml` to it (for a bundle nested under another, also the `state`
in the parent's `[deps.NAME]` entry, then the parent's own when it is refused in turn) and import
again. An export tree from before S1 is refused likewise, with `import.needs_rewrite`.
A bundle packed by an alang before L1 can also be refused with `lib.state_mismatch`, since L1
changed some definitions' hashes: re-pack it from its source with this alang.
A format-5, 6, 7, 8, 9 or 10 image is refused with `store.needs_migration`: `alang migrate OLD NEW` copies it into a
new file in the current format, leaving the old file untouched; an image without std gains the
builtin std. Every source is resolved and inferred again (a heap read at a type variable now has
`div`, so some hashes change; fresh locks and notes follow their definitions to the new ones).
The copy keeps its std (0.4.0 from format 5) until `alang lib upgrade --codebase NEW lib.std builtin` (try
`--dry-run` first) brings the current std, 0.13.1. Its Map and Set are opaque (since 0.5.0): code that takes one apart or
builds one outside `std.map` or `std.set` goes to `todo` with `resolve.opaque_ctor`; rewrite it
with their functions. Since 0.7.0, `std.net`'s readers and `write-string` take a Stream (wrap a
Conn as `(NetPlain c)`), `write-string` takes the text first, `client-with` takes `extra-ca` first
and `Url` has an `HttpsUrl` case (see TLS). Since 0.10.0, `std.fs` is an effect: its functions have `Fs` in their rows instead of `io`. Run them with `(with-real-fs (fn () …))`, or under `with-memory-fs` in properties; `eval` and a built `main` apply `with-real-fs` themselves when `Fs` is all they leave unhandled; `alang lib upgrade --codebase NEW lib.std builtin --dry-run` lists the callers whose rows move. Since 0.11.0, `array-to-list`, `array-map` and `array-fold` have `div` (an element read from an Array may be a function that calls back through it). It still refuses an image with `store.prelude_conflict` when a current name
is now a builtin or prelude name (images of format 6 or older: `TlsError`, `TlsConn`, `tls-connect`
and the like; images of format 8 or older: `catch-fault`, `within`, `real-path`). A library's names are exempt: migrate keeps them (std 0.8.0, from before N7a, has
`queue.internal.within`), and `lib upgrade` replaces them (the builtin std calls it `balanced`).
Upgrade such a library before you `lib unmount --keep` it, export the image or `lib pack` it:
the three refuse a name that would now hide a built-in, before writing anything
(`resolve.reserved_name`), as importing what they wrote would.
Migrating an older image is refused with `parse.reserved_word`, with every use listed, when a source (a library's included) uses a word that became a keyword after its format (`do`, `cond`, `else` or `->>` in format 8; `letrec` in format 10) where a keyword can't stand (as a local binder, a type variable, an un-namespaced name or operation, a library's name at its root, or as the last segment of a name that also uses internal names). Other namespaced names such as `geo.do` print in full and migrate. Export refuses anything it can't write back with `export.unprintable`.

## Using it from Claude Code

Register the server, giving the absolute path of the codebase file (it is created if missing):

```sh
claude mcp add alang -- alang serve --codebase /abs/path/app.alang
```

`alang serve` speaks MCP over stdio. A stdio server is launched by its client, which owns its
stdin and stdout, so you can't start `alang serve` in a terminal and have Claude Code connect to
it later. Claude Code starts it when a session needs it.

Every tool call is logged as one JSON line to `<file>.interactions.jsonl` next to the codebase
file (`app.alang.interactions.jsonl` for `app.alang`). An old `interactions.jsonl` is no longer
written and can be deleted. A call whose run read an environment variable is logged with its
result redacted (see File access).

The tools are `define`, `update`, `eval`, `typeof`, `view`, `ls`, `find`, `dependents`,
`dependencies`, `history`, `rename`, `rename_namespace`, `check`, `todo`, `assumptions`,
`unassume`, `notes`, `note_add`, `note_edit`, `note_delete`, `build`, `libs`, `lib_install`,
`lib_upgrade` and `lib_remove`.

**Don't write to an image from the CLI while an MCP session has it open.** The server keeps
state in memory, such as its cache of expanded splices, that a write from another process
doesn't invalidate. Close the session first, or restart the server afterwards.

## Local recursive functions

`let` bindings can't see themselves. For a recursive local function, or several mutually
recursive ones, use `letrec`:

```lisp
(def ev10 (fn () (letrec ((ev? (fn (n) (if (eq n 0) true (od? (- n 1)))))
                          (od? : (-> Int Bool) (fn (n) (if (eq n 0) false (ev? (- n 1))))))
                   (ev? 10))))
```

Every binding is a `fn` (anything else is `parse.bad_letrec`). Each member is in scope in every
binding and in the body, and may capture outer locals. Inside the group members are
monomorphic; the body sees them generalized, and a `letrec` whose body is a value counts as a
value for generalization. An annotation, `(NAME : TYPE (fn …))`, is checked like
`(the TYPE …)`. Totality works as for a top-level group: structural recursion on a parameter
adds no `div`, otherwise callers get `div` (here `(- n 1)` isn't structural, so `ev10` is
`(-> Unit (! [div] Bool))`). `assume-total`
doesn't apply to local groups: use a top-level definition for that. `letrec` isn't allowed
inside `quote`. The debugger steps into members, but they show as absent locals for now. `prove`
lifts members to top-level functions when they recurse structurally (a definition whose `div`
only `assume-total` removes has none lifted), so properties over code with local helpers can be
proved.

## Data types

A data type may declare options after its head. std's map is
`(data (Map k v) (opaque) (generate-via map-from-list) (canonical-via map-to-list) (MapLeaf) (MapNode Int k v (Map k v) (Map k v)))`.
`(opaque)` makes the constructors usable only in the type's namespace and its `internal`
namespaces; elsewhere `(MapLeaf)` is `resolve.opaque_ctor`, whose hint names the API to use
instead (`map-from-list`, `map-put`, …). `(generate-via f)` makes a generated property input of
the type `(f r)` for a generated `r`, here a `(List (Pair k v))`, so generated maps are valid; an
opaque type without it can't be a property input (`check.ungeneratable`). `(canonical-via g)`
makes `eq`, `compare`, `hash` and `show` see `(g v)` instead of the tree, so two maps with the
same bindings are equal and print as `(map-from-list …)`. It also makes those four legal at a
type that holds a function: they judge its values by their view, which may not hold one. f and g
are pure definitions in the
type's namespace (or an `internal` one below it). A type with both options gets a law,
`T/round-trip` (`(eq (f (g v)) v)`), that `check T` runs. `prove` attempts a property whose
input is an opaque type T with `(generate-via f)` by quantifying over f's input instead (for
every `r`, `P (f r)`), when f is in the fragment; its counterexamples show as `(f r)`. An opaque
type nested inside another input's type is still not attempted (`uses opaque type …`), nor is a
property that uses `eq`, `compare`, `hash` or `show` at a type holding a canonical-via type.
The debugger's locals and `finish` values show a value's representation; `debug_eval` results
and a finished run's value are shown canonically, as `eval` shows them.

## Effects and handlers

`(effect …)` declares an effect and its operations. Calling an operation adds the effect's label
to the caller's row, as `println` adds `io`. `(handle BODY CLAUSE …)` runs BODY. When BODY calls an
operation, the matching clause runs instead, and its last parameter is the continuation: calling
it resumes BODY at the operation, with its argument as the operation's result.

```lisp
(effect (State s) (get : (-> s)) (put : (-> s Unit)))
(def incr (fn () (put (+ (get) 1))))          ; (-> Unit (! [(State Int)] Unit))
(def counter (fn ()
  ((handle (let ((u (incr))) (get))
     (get (k) (fn (s) ((k s) s)))
     (put (v k) (fn (s) ((k unit) v)))
     (return (x) (fn (s) x)))                 ; optional; the identity by default
   41)))                                      ; (counter) is 42
```

The rules:

- **Handlers are deep.** A resumed body runs under the same handler, so its later operations
  reach the same clauses. The innermost handler of an effect handles it.
- **A continuation resumes at most once.** A second resume faults with `eval.resumed_twice`. A
  continuation that is never resumed is dropped, and the body's frames are unwound.
- **User effects don't cross tasks.** The thunks of `spawn`, `timeout` and `race` run on another
  task, out of reach of the caller's handlers, so they may not perform a user effect; handle it
  inside the thunk. `scope` and `with-mutex` callbacks run on the current task and may.
- **What runs must handle everything.** `main`, an evaluated expression (`eval`, `debug_start`),
  a property and a top-level value (a CAF) may not leave a user effect unhandled. One exception:
  `eval` and a built `main` that leave only std's `Fs` run it under `with-real-fs` by
  themselves; `debug_start`, properties, CAFs and task thunks do not.

Only declared effects can be handled; `io`, `st`, `exn`, `div` and `async` can't. `debug_eval`
refuses an expression that performs one it doesn't handle itself, because it runs apart
from the paused program's handlers.

The new error codes:

| Code | Meaning |
| --- | --- |
| `type.unhandled_effect` | `main`, an evaluated expression, a property, a CAF or a task thunk has a user effect left in its row (`eval` and a built `main` handle std's `Fs` alone with `with-real-fs`; `debug_start`, properties, CAFs and task thunks don't). |
| `type.handler_ops` | A `handle` is missing an operation, names one twice or names a foreign one, or an effect has no operations. After an `update` of the effect, its handlers go to `todo` with this code. |
| `eval.resumed_twice` | A continuation was resumed a second time. |

Two things to know:

- **Cycles leak.** A clause that stores its continuation in a `Ref` that the continuation itself
  captures makes a reference cycle, and the cycle is never freed. Natively, `ALANG_CHECK_LEAKS=1`
  reports it at exit. The interpreter's leak check does not.
- **The cost.** Natively a `handle` costs about 290 ns, mostly in setting up the body's fiber.
  Code without handlers pays nothing for them.

### Effect laws and conformance

An `effect` may carry laws, `(law NAME (fn (x …) BOOL))`, after its operations. A law may perform
only its own effect's operations: no `io`, `st`, `exn`, `div`, `async` or other user effect
(`effect.law_effects`). Each is stored as its own row, `E/NAME`; laws never change the effect's
hash. To change them, `update` the whole effect form.

```lisp
(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))
  (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v))))))
(def with-memory-store (fn (th) …))           ; a handler: (-> (-> Unit (! [Store | e] a)) (! e a))
(conforms with-memory-store Store)
```

`(conforms H E)` declares that handler H keeps E's laws. It adds one ordinary law per law of E,
named `H/L` (stored as `(conforms H E L)`, which can also be written to take one law), that runs
the law's body under H: `(fn (k v) (with-memory-store (fn () …)))`. These rows are checked,
cached, locked and mutation-tested like any law, and a broken handler gets a counterexample.
They follow their effect's laws: a new law gives each conforming handler a row (one that doesn't
check waits in `todo`, pending), a changed law re-checks its rows, and an effect left with no laws
loses its conformance rows. Updating the effect, or a `lib upgrade` of the library holding it,
does this; a locked row is refused by `update` and drifts on an upgrade.

**Model handlers in specs.** A property may run its subject under a pure handler, so a scenario
becomes an ordinary property: `(eq (with-memory-fs (fn () (… (read-lines "f")))) (Ok xs))`. A
property that handles every effect its subject performs is pure. One that leaves a user effect
unhandled is refused with `type.unhandled_effect`, and when a handler conforms to that effect
the hint names it.

| Code | Meaning |
| --- | --- |
| `effect.bad_law` | A law is not a function, or does not return Bool. |
| `effect.law_effects` | A law performs something besides its own effect's operations. |
| `conforms.not_a_handler` | The `conforms` target doesn't have a handler's type for that effect. |
| `conforms.shadowed` | A law binds the handler's name, so its row couldn't call the handler. |
| `conforms.no_laws` | The effect has no laws to conform to. |
| `conforms.unknown_law` | `(conforms H E L)` names a law E doesn't have. |
| `conforms.law_clash` | H conforms to two effects that both have a law with this name. |

## Builtins

`alang guide` lists every builtin. Builtins and std share one argument order: an operation on a
value takes that value last, after the functions and configuration it needs: `(take n xs)`,
`(map-put k v m)`, `(split sep s)`, `(send v ch)`, `(spawn f s)`, `(substring start end s)`,
`(write-file text path)`. Math and comparison operators and symmetric combiners keep their natural
order: `(- a b)`, `(string-append a b)`, `(append xs ys)`.

Besides Int, String, Char, array, ref, console and file operations, there are:

- **Floats.** `+. -. *. /. <. <=. >. >=.`, `int->float`, `float->int`, and IEEE math (NaN or an
  infinity outside the domain; `round` is half away from zero): `sqrt floor ceil round trunc exp
  log log2 log10 sin cos tan asin acos atan atan2 powf` (`powf` is Float power; std's `int.pow`
  is Int power and returns an `(Option Int)`), `is-nan is-infinite is-finite`, and
  `string->float : (-> String (Option Float))`. The literals `#nan`, `#inf` and `#-inf` are
  how `show` prints them; `eq`, `compare` and `hash` treat every NaN as one value, ordered after
  `#inf`. Sampled Floats include these edge values, `-0.0`, subnormals and huge magnitudes, so
  guard float laws, e.g. with `is-finite`.
- **Bitwise ops** on the 63-bit two's-complement Int: `bit-and bit-or bit-xor bit-not bit-count
  shift-left shift-right shift-right-logical`; `(shift-left k x)` shifts x by k. A shift amount
  outside 0..=62 faults with `int.bad_shift`.
- **Bytes**, an immutable byte string with the literal `#x"00ff"` (`#x""` is empty). It works with
  `eq`, `compare`, `hash` and `show`, and may cross tasks. `bytes-length`, `(bytes-get i b)`,
  `(bytes-slice start end b)` (end exclusive), `bytes-append string->bytes bytes->string
  bytes-from-array bytes-to-array`, plus `read-file-bytes` and `write-file-bytes`.
  `bytes->string` is `(None)` unless the bytes are valid UTF-8. A bad index or range faults with
  `eval.index_out_of_bounds`, and an array element outside 0..=255 given to `bytes-from-array`
  with `eval.bad_byte`.
- **`random-seed : (-> Unit (! [io] Int))`**, 63 bits of OS entropy. Properties may not do io,
  so a property that needs randomness takes its seed as a generated argument and passes it to
  std.random's `random-from-seed` (or takes a std.random `Gen` as the argument).

## Networking

Programs can resolve names, open and accept TCP connections, and make HTTP/1.1 requests, with
the same behaviour in the interpreter and in native builds. Eleven builtins do the socket work;
the protocols are alang code in std (`std.net` and `std.http`, new in std 0.3.0).

- **Types.** `Conn` and `Listener` are identity-only built-ins, like `Mutex`: `eq`, `compare`, `hash`
  and `show` refuse them, and an eval result prints one as `<conn 127.0.0.1:50632 -> 127.0.0.1:8000>`.
  Errors are the prelude type `(data NetError (Refused) (Reset) (Unreachable) (HostNotFound)
  (AddrInUse) (NotAllowed) (Closed) (Busy) (NetOther String))`; `NetOther` carries the OS
  message.
- **Builtins.** `net-resolve host`, `tcp-connect host port`, `tcp-listen host port`,
  `tcp-accept`, `tcp-read n conn`, `tcp-write bytes conn` and `tcp-shutdown` (ends the writing
  half) return `(Result _ NetError)` in the row `[io exn]`, and park only their own task.
  `tcp-close`, `listener-close`, `conn-addrs` and `listener-addr` are `[io]`; `conn-addrs` gives
  `(Pair local peer)`, each a `(Pair host port)`. A host is a name or an IP literal. Port 0 lets
  the OS pick one; `listener-addr` tells you which.
- **Reading.** `tcp-read` returns at most n bytes, n in 1..=1048576, and empty Bytes at EOF.
- **Closing.** A socket closes when its last reference is dropped, so an eval, a timeout or a
  cancelled task never leaks one. `tcp-close` and `listener-close` close early; after that its reads,
  writes and accepts are `(Err (Closed))`, while `conn-addrs` and `listener-addr` still answer.
- **One at a time.** One `tcp-write` runs at a time per Conn, from its start until it returns,
  so another task's write meanwhile is `(Err (Busy))`. A read or an accept is `(Err (Busy))`
  while another task's is parked on the same Conn or Listener. `tcp-shutdown` takes no slot:
  under a parked write it ends that write in `(Err (Reset))`.

**The policy.** The CLI's `eval` and `debug`, `check` and native builds reach any host. MCP `eval`
and debug sessions resolve, connect and listen only on loopback (127.0.0.0/8, `::1`), unless the
server was started with `alang serve --allow-net`. By default, listen on `127.0.0.1` (`0.0.0.0` is
refused). A name that resolves to a mix keeps only its loopback addresses, silently. When nothing
is left, the builtin returns `(Err (NotAllowed))`. The run's first refusal adds a `net.not_allowed`
note to the reply, naming the builtin and the host; later ones add none.

**Bounded readers.** `std.net`'s `reader` buffers a Stream: `(NetPlain conn)`, or `(NetTls t)`
for TLS (`stream-read n s`, `stream-write bytes s` and `stream-close s` work on either).
`reader-line-max max r` and `reader-until-max delim max r` read one piece of at most `max` bytes and give `(NetGot bytes)`,
`(NetEof)` or `(NetTooLong)`, so a peer can't make you buffer without limit. Use them on
untrusted peers: `reader-line` and `reader-until` are unbounded. `reader-exact n r` reads n bytes
and `reader-rest` takes what is buffered. `std.http` bounds the response head at 64 KiB and the body at
the client's `max-body` (16 MiB with `client-new`).

An HTTP GET against a server on 127.0.0.1:

```lisp
(use std.http)
(match (get "http://127.0.0.1:8000/hello.txt" (client-new))
  ((Ok (HttpResponse status reason headers body)) (Pair status (bytes->string body)))
  ((Err e) (panic (show e))))
; (Pair 200 (Some "hello from 127.0.0.1\n")) : (Pair Int (Option String))
```

To run it, serve a directory holding `hello.txt` with `python3 -m http.server 8000 --bind
127.0.0.1`.

`(get url client)`, `(post url content-type body client)` and `(request (HttpRequest method
url headers body) client)`, with a Url from `url-parse`, give `(Ok (HttpResponse status reason headers
body))` for any final status, 4xx and 5xx included, or an `HttpError`: `(Net e)`, `(Tls e)`,
`(BadUrl)`, `(UnsupportedScheme)`, `(InsecureRedirect)`, `(BadResponse m)`, `(TooLarge)`,
`(TooManyRedirects)` or `(BadRequest why)`. Both http and https URLs work (see TLS).
They keep connections alive in the client's pool and follow redirects with Fetch's rules. A
redirect to another scheme, host or port drops `Authorization`, `Proxy-Authorization` and `Cookie`,
and a redirect from https to http is `(Err (InsecureRedirect))`, not followed.
`(client-new)` is `(client-with (None) 5 16777216 4)`: the arguments are extra-ca, max-redirects,
max-body and pool-per-host. A URL string that doesn't parse is `(Err (BadUrl))`, and one that
starts `scheme://` with a scheme other than http or https (`ftp://h`) is
`(Err (UnsupportedScheme))`. A method, header or hand-built Url that can't be sent as given is
`(Err (BadRequest why))`. All three are refused before anything is sent. There is no built-in
timeout: wrap a call in `timeout`.

An echo server, with `std.net`'s `serve`, which runs each connection's handler in its own task
and closes the connection when the handler returns:

```lisp
(namespace demo)
(use std.net)
; Echoes each line back until the client closes or sends a line over 1024 bytes.
(def echo-lines (fn (r c) (match (reader-line-max 1024 r)
  ((Ok (NetGot line)) (match (tcp-write (bytes-append line #x"0a") c)
    ((Ok u) (echo-lines r c))
    ((Err e) unit)))
  (_ unit))))
(def echo (fn (c) (echo-lines (reader (NetPlain c)) c)))
; One line from r as text, or (None) at EOF, on an error or past 1024 bytes.
(def line (fn (r) (match (reader-line-max 1024 r)
  ((Ok (NetGot b)) (bytes->string b))
  (_ (None)))))
```

Define these, then run the server and a client together in one eval:

```lisp
(namespace demo)
(use std.net)
(match (tcp-listen "127.0.0.1" 0)
  ((Err e) (Err e))
  ((Ok l) (scope (fn (s)
    (let ((server (spawn (fn () (serve echo l)) s))
          (port (match (listener-addr l) ((Pair _ p) p))))
      (match (tcp-connect "127.0.0.1" port)
        ((Err e) (let ((v (listener-close l))) (Err e)))
        ((Ok c) (let ((w (write-string "hello\nworld\n" (NetPlain c)))
                      (r (reader (NetPlain c)))
                      (a (line r))
                      (b (line r))
                      (u (tcp-close c))
                      (v (listener-close l)))
                  (Ok (Pair a b))))))))))
; (Ok (Pair (Some "hello") (Some "world"))) : (Result (Pair (Option String) (Option String)) NetError)
```

`listener-close` ends `serve`'s accept loop, and `serve` returns `(Ok unit)` once its running
handlers have finished. It doesn't interrupt a handler parked on a read: to stop at once, cancel
`serve`'s task (with `timeout` or `race`), or give the handlers their own timeouts.

The new error codes:

| Code | Meaning |
| --- | --- |
| `net.bad_port` | A port outside 0..=65535 was given to `tcp-connect` or `tcp-listen`. A fault; the CLI exits 1, not 101 as for `eval.*`. |
| `net.bad_size` | A read size outside 1..=1048576 was given to `tcp-read` or `tls-read`. A fault; the CLI exits 1, not 101 as for `eval.*`. |
| `net.not_allowed` | A note: an MCP `eval` or debug session was refused a non-loopback host. |
| `eval.too_many_sockets` | An eval would hold more than 1024 sockets at once. |

Images made before S1 (format 4 or older, networking's included) are refused with
`store.needs_rewrite`; see Upgrading for the steps.

## TLS

Client TLS (1.2 and 1.3, through rustls) runs over a TCP connection, with the same behaviour in
the interpreter and in native builds (a program that never reaches a TLS builtin, directly or
through std.http, links none of it). There is no TLS server side.

- **Builtins.** `(tls-connect server-name extra-ca conn)` runs the handshake over `conn`, which it
  takes over, and gives `(Result TlsConn TlsError)` in `[io exn]`. `TlsConn` is identity-only, like
  `Conn`. `(tls-read n t)`, `(tls-write bytes t)`, `(tls-close t)` and `(tls-info t)` work like
  their `tcp-*` counterparts: the same sizes, `(Result _ NetError)`, closing on the last drop
  (sending close_notify), one write and one parked read at a time. `tls-read` returns at most
  16 KiB per call, whatever n is. `tls-info` gives `(Pair version alpn)`, such as
  `(Pair "TLSv1.3" "")` (no ALPN is offered yet).
- **Errors.** The prelude type `(data TlsError (TlsNet NetError) (BadCert String) (NameMismatch
  String) (Expired) (UntrustedRoot) (Handshake String))`. `TlsNet` is a socket error during the
  handshake. A Conn that is closed or busy is left as it is (`(TlsNet (Closed))`,
  `(TlsNet (Busy))`); any other failure closes it. A failure after the handshake (a fatal alert or a
  corrupt record) makes that read or write, and every later one, `(Err (NetOther "tls: …"))`; a
  peer that closes without close_notify gives `(Err (Reset))`.
- **Trust.** Certificates are checked against the OS store: the Keychain on macOS; on Linux the
  system CA files, or `SSL_CERT_FILE` / `SSL_CERT_DIR` when set. In a container with no CA bundle,
  a connection without extra CAs gives
  `(Err (Handshake "no CA certificates were found in the system trust store"))`. `extra-ca` is
  `(None)` or `(Some pem)`: one or more PEM certificates trusted as well as the OS store, per
  `tls-connect` (or `tls-connect-within`) call or per `client-with`. There is no mode that skips
  verification: tests use a private CA passed as `extra-ca`.
- **Platform differences.** The error kinds are the same everywhere, but macOS applies Apple's
  policy on top of the chain check: it refuses a leaf valid for more than 398 days, or one without
  the serverAuth extended key usage, as `BadCert`, where Linux accepts it. A `timeout` around
  `tls-connect` fires only once the platform's verification returns, which can take a moment
  when it checks revocation.
- **std.** `std.net`'s `Stream` is `(NetPlain conn)` or `(NetTls t)`; `stream-read n s`,
  `stream-write bytes s`, `stream-close s`, `reader` and `write-string` work on either.
  `(tls-connect-within ms extra-ca host port)` connects and runs the handshake under one timeout and
  gives `(Option (Result Stream TlsError))`, `(None)` when it timed out. `std.http` fetches `https`
  URLs (`url-parse` gives an `(HttpsUrl host port path query)`, port 443 by default) with pooled TLS
  connections; its `(Tls e)` is a TlsError other than `TlsNet` (that one is `(Net e)`).

An https GET against a local server whose certificate comes from a private CA in `ca.pem`:

```lisp
(use std.http)
(match (read-file-bytes "ca.pem")
  ((Err e) (panic (show e)))
  ((Ok ca) (match (get "https://localhost:8443/hello.txt" (client-with (Some ca) 5 16777216 4))
    ((Ok (HttpResponse status reason headers body)) (Pair status (bytes->string body)))
    ((Err e) (panic (show e))))))
; (Pair 200 (Some "hello over tls\n")) : (Pair Int (Option String))
```

With `(client-new)` instead, the same request is `(Err (Tls (UntrustedRoot)))`: the private CA
isn't in the OS store.

## HTTP server

`std.http` also serves HTTP/1.1 (std 0.9.0), in the interpreter and in native builds. It has
keep-alive, pipelining, chunked bodies, timeouts and limits, and it is plain HTTP only: there is no
TLS server side. A handler is a function `(fn (req) …)` from a `ServerRequest` to a
`(ServerResponse e)`:

- **Responses.** `(text code s)`, `(ok s)`, `(html code s)`, `(bytes code ctype b)`,
  `(json code j)`, `(stream code ctype producer)`, `(redirect code location)`, `(status code)` and
  `not-found` build one; `(with-header k v resp)` adds a header.
- **Requests.** `(req-method req)`, `(req-path req)`, `(req-query-get name req)`,
  `(req-header name req)`, `(req-param name req)`, `(req-body req)` and `(json-body req)` read one;
  `(make-request method target headers body)` builds one for tests.
- **Routing.** `(route-get pattern h)`, and `route-post`, `route-put`, `route-patch`,
  `route-delete`, `route-head`, `route-options`, `route-any` (or `(route method pattern h)`), make
  routes. A pattern's `:name` segment captures one segment and `*name` the rest of the path.
  `(routes rs)` collects them into a router; the most specific matching route wins, whatever the
  order (ties go to the first declared). `(mount prefix sub parent)` adds `sub`'s routes under
  `prefix`, and `(router-handler r)` turns a router into a handler: no route is 404, and a path
  matched only for other methods is 405 with `Allow`.
- **Middleware** is a function from handler to handler. std's middleware: `log-requests`,
  `recover`, `(timeout-each ms)`, `(limit-body n)`, `(cors origin)`; `(wrap outer inner)` composes
  two, outer first. `(router-wrap mw r)` wraps one router's routes only.

A small API, defined with `define`:

```lisp
(namespace demo)
(use std.http)
(use std.json)
(def show-user (fn (req) (text 200 #f"user {(unwrap-or "?" (req-param "id" req))}")))
(def create-user (fn (req) (match (json-body req)
  ((Ok j) (json 201 (JObj (Cons (Pair "created" j) (Nil)))))
  ((Err (JsonError at why)) (text 400 why)))))
; Streams "3\n2\n1\n", one chunk at a time.
(def countdown (fn (req) (let ((n (ref 3)))
  (stream 200 "text/plain" (fn () (let ((k (ref-get n)))
    (if (eq k 0) (None) (let ((u (ref-set! (- k 1) n))) (Some (string->bytes #f"{(show k)}\n"))))))))))
(def api : (Router [st]) (routes (Cons (route-get "/users/:id" show-user)
                                 (Cons (route-post "/users" create-user) (Nil)))))
(def site (routes (Cons (route-get "/" (fn (req) (ok "home")))
                  (Cons (route-get "/countdown" countdown)
                  (Cons (route-get "/boom" (fn (req) (panic "boom"))) (Nil))))))
(def handler (router-handler (mount "/api" api site)))
(def app (wrap log-requests (wrap recover (timeout-each 2000)) handler))
```

A top-level `(def r (routes …))` is a call, not a function, so the value restriction fixes its
row: `site` is `(Router [st])` because `countdown` uses a Ref, and without its annotation `api`
would be `(Router [])`. Two routers whose handlers differ in effects can't be mounted together
(`type.effect_mismatch`, expected `(Router [])`, found `(Router [st])`). Give the narrower one the
wider row, as `api` has here, or make it a function, `(def api (fn () (routes …)))`, and mount
`(api)`.

`app` logs each request to stderr (`GET /api/users/42 200 0ms`), turns a fault in the handler into
a 500, and answers 504 when the handler takes more than 2 s. `recover` sits inside `log-requests`,
so a handler that panics with `boom` (`site`'s `GET /boom`) prints two lines, `recover`'s and then
`log-requests`':

```
500 GET /boom: eval.panic: boom
GET /boom 500 0ms
```

The server applies its own `recover` outermost anyway. A stream's producer is called by the
server, piece by piece, until it gives `(None)`.

**Effect-style handlers** (std 0.13.0). `(http-handler (fn (req) body))` is a handler whose body
builds its response with the `Respond` effect's operations: `(set-status code)`,
`(set-header k v)`, `(write bytes)`, `(write-text s)` and `(finish)`. The status (200 unless set)
and headers are buffered until the first `write`, which sends them, even a write of empty bytes;
after it, `set-status` and `set-header` fault. Each write's bytes then go out as a chunk (an
empty write sends none; an HTTP/1.0 client gets the body unchunked, and the connection closes after
it), and the body runs on only when the server asks for the next piece, so a slow body streams. `finish` ends
the response (the rest of the body does not run), and a body that never writes answers with its
head and an empty body (`Content-Length: 0`). Server-sent events, defined with `define`:

```lisp
(namespace demo)
(use std.http)
; Server-sent events: the head goes out at the first write.
(def ticks (http-handler (fn (req) (do
  (set-header "Content-Type" "text/event-stream")
  (write-text "data: 1\n\n")
  (sleep 1000)
  (write-text "data: 2\n\n")))))
; demo.ticks : (-> lib.std.http.ServerRequest (! [st exn div async] (lib.std.http.ServerResponse [st async])))
```

```lisp
(namespace demo)
(use std.http)
(bytes->string (http-test (make-request "GET" "/" (Nil) #x"") ticks))
; (Some "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\n\r\n9\r\ndata: 1\n\n\r\n9\r\ndata: 2\n\n\r\n0\r\n\r\n") : (Option String)
```

Effect-style and plain handlers mix in one router. The result's row gains `st` (the rest of the
body is kept in a Ref between pieces), so a router holding one is `(Router [st])` at least, and the
value-restriction paragraph above applies: `(def events (routes (Cons (route-get "/ticks" ticks)
(Cons (route-get "/" (fn (req) (ok "home"))) (Nil)))))` is `(Router [st async])`, and mounts only
with routers of that row.

Since the handler returns at the first write, `request-timeout`, `timeout-each` and `recover` cover
the body up to there. After it, the body runs as the server's producer calls: it is not timed, and
a fault (a late `set-status` among them) aborts the response mid-stream, logged as
`abort GET /ticks: eval.panic: …`, rather than turning into a 500. A HEAD request (the router
answers one with the GET route), or a 204 or 304 status, runs the body to its first write only, so
code after a write may never run; don't put cleanup there. Each write costs about 1,050
interpreter steps on the server side (see Eval's budget below). The same `events` router, HEAD and
GET:

```lisp
(namespace demo)
(use std.http)
(let ((h (router-handler events)))
  (Pair (bytes->string (http-test (make-request "HEAD" "/ticks" (Nil) #x"") h))
        (bytes->string (http-test (make-request "GET" "/" (Nil) #x"") h))))
; (Pair (Some "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\n\r\n") (Some "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 4\r\n\r\nhome")) : (Pair (Option String) (Option String))
```

An effect-style handler gives the same bytes as the plain handler it stands for, which a law can
state with `http-test` (see Testing below):

```lisp
(namespace demo)
(use std.http)
; An effect-style handler gives the same bytes as the plain stream it stands for.
(law effect-style-is-a-stream (fn (s)
  (let ((req (make-request "GET" "/" (Nil) #x"")))
    (eq (http-test req (http-handler (fn (req) (do
          (set-status 201)
          (set-header "Content-Type" "text/plain")
          (write-text s)))))
        (http-test req (fn (req) (let ((sent (ref false)))
          (stream 201 "text/plain" (fn () (if (ref-get sent) (None)
            (let ((u (ref-set! true sent))) (Some (string->bytes s)))))))))))))
; demo.effect-style-is-a-stream : (-> String (! [st exn div async] Bool))
; demo.effect-style-is-a-stream: passed (sampled, 100 trials, seed 2400888182173351072)
```

**Testing.** `(http-test req app)` gives the exact bytes the server would write for `req`, with no
socket, so it runs anywhere eval does and adds no io of its own:

```lisp
(namespace demo)
(use std.http)
(bytes->string (http-test (make-request "GET" "/api/users/42" (Nil) #x"") app))
; GET /api/users/42 200 0ms     (stderr, from log-requests)
; (Some "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 7\r\n\r\nuser 42") : (Option String)
```

The same with other requests:

| Request | Response |
| --- | --- |
| `POST /api/users` with body `{"name":"ada"}` | `HTTP/1.1 201 Created`, `Content-Type: application/json`, body `{"created":{"name":"ada"}}` |
| `POST /api/users` with body `{oops` | `HTTP/1.1 400 Bad Request`, body `expected a string key` |
| `GET /countdown` | `HTTP/1.1 200 OK`, `Transfer-Encoding: chunked`, body `2\r\n3\n\r\n2\r\n2\n\r\n2\r\n1\n\r\n0\r\n\r\n` |
| `DELETE /api/users/1` | `HTTP/1.1 405 Method Not Allowed`, `Allow: GET, HEAD` |

`http-test` drains a stream's producer, so it never returns for a producer that never gives
`(None)`.

Because the bytes are exact (there is no `Date` header), laws can compare them. Test `handler`,
not `app`: a law may not do io, and `log-requests` and `recover` print.

```lisp
(namespace demo)
(use std.http)
; Any user id routes to show-user, which answers with it.
(law users-answer-with-their-id (fn (n)
  (eq (http-test (make-request "GET" #f"/api/users/{(show n)}" (Nil) #x"") handler)
      (http-test (make-request "GET" "/" (Nil) #x"") (fn (req) (text 200 #f"user {(show n)}"))))))
; demo.users-answer-with-their-id : (forall (a) (-> a (! [st exn div async] Bool)))
; demo.users-answer-with-their-id: passed (sampled, 100 trials, seed 17103662535477105468)
```

**Running and stopping.** `(http-serve opts app listener)` makes a server that serves nothing
yet. `(server-run srv)` serves it until it is stopped, so run it in a task of its own.
`(server-stop grace srv)` closes the listener and idle connections, lets requests in flight finish
for up to `grace` ms, then cancels what is left (and waits up to `grace` ms more after
cancelling). It gives true if `server-run` ended within the grace. One eval that serves `app` on a
free port, fetches from it with the client, stops it and awaits `server-run`:

```lisp
(namespace demo)
(use std.http)
(match (tcp-listen "127.0.0.1" 0)
  ((Err e) (panic (show e)))
  ((Ok l) (scope (fn (s)
    (let ((srv (http-serve server-defaults app l))
          (running (spawn (fn () (server-run srv)) s))
          (port (match (server-addr srv) ((Pair _ p) p)))
          (got (get #f"http://127.0.0.1:{(show port)}/api/users/7" (client-new)))
          (stopped (server-stop 1000 srv))
          (ran (await running)))
      (match got
        ((Ok (HttpResponse status reason headers body)) (Pair (Pair stopped ran) (Pair status (bytes->string body))))
        ((Err e) (panic (show e)))))))))
; GET /api/users/7 200 0ms     (stderr)
; (Pair (Pair true (Ok unit)) (Pair 200 (Some "user 7"))) : (Pair (Pair Bool (Result Unit NetError)) (Pair Int (Option String)))
```

Don't call `server-stop` from one of the server's own handlers: it would wait out the grace for
its own request. Signal another task (a Chan) instead.

**Eval's budget.** An eval runs the server on its step budget: a typical request costs about 45k
steps on the server side, so the default 10M-step eval serves roughly 220; about half that when
the client runs in the same eval. Raise MCP eval's `max_steps` and `timeout_ms` for a longer test.
CLI `alang eval` has no `--max-steps` yet, so long-running servers belong in `alang build`: a built
program has no step budget.

**MCP eval.** The networking policy applies: MCP `eval` and debug sessions listen only on loopback
(`tcp-listen "127.0.0.1" 0`; `0.0.0.0` is refused) unless the server runs as
`alang serve --allow-net`. The sessions' 1024-socket limit counts the listener too, so give
`server-opts` fewer than 1024 connections there.

**Options.** `(server-opts max-head max-body request-timeout idle-timeout max-connections)` builds
a `ServerOpts`; `server-defaults` is:

| Option | Default | Meaning |
| --- | --- | --- |
| max-head | 16384 | Bytes of a request's head (request line and headers); past it, 431. |
| max-body | 16777216 | Bytes of a request's body; past it, 413. |
| request-timeout | 30000 ms | From a request's first byte to its response's head, the handler included; past it, 408. |
| idle-timeout | 5000 ms | How long a kept-alive connection waits for the next request before it closes quietly. |
| max-connections | 1024 | Connections open at once; accepting waits for one to close. |

**Static files.** `(files root)` is a handler serving `root/REST`, where REST is the route's `*rest`
param: `(route-get "/static/*rest" (files "public"))`. The target is canonicalised (symlinks
resolved) and must stay inside the canonical root, or it is 404. A REST with a segment starting
with `.` (`.env`, `.git/config`, `..`) is 404 as well, so dotfiles are never served, even through a
symlink. Content-Type comes from the extension. In MCP eval, the file sandbox (see File access)
applies too: `files` sees only the codebase's directory tree, unless the server runs with
`--allow-fs`. With `public/hi.txt` holding `hello` and a `public/.env` beside it:

```lisp
(namespace demo)
(use std.http)
(let ((h (router-handler (routes (Cons (route-get "/static/*rest" (files "public")) (Nil))))))
  (Pair (bytes->string (http-test (make-request "GET" "/static/hi.txt" (Nil) #x"") h))
        (bytes->string (http-test (make-request "GET" "/static/.env" (Nil) #x"") h))))
; (Pair (Some "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 6\r\n\r\nhello\n") (Some "HTTP/1.1 404 Not Found\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 9\r\n\r\nNot Found")) : (Pair (Option String) (Option String))
```

Each name's notes (`alang notes lib.std.http.http-serve`, or the `notes` tool) give the details.

## File access

MCP `eval` and debug sessions confine the file builtins (`read-file`, `read-file-bytes`,
`list-dir`, `file-info`, `real-path`, `write-file`, `append-file` and `write-file-bytes`) to the codebase
file's directory tree, the root. The CLI's `eval`, `check` and native builds are not restricted;
the CLI's `debug` uses any path but, like `--allow-fs`, never writes the codebase's own files.

- **Paths.** A relative path resolves against the virtual cwd: the server's working directory
  when that is inside the root, otherwise the root. `cwd` returns it. Paths are canonicalised,
  so symlinks and `..` are followed, and one that ends up outside the root is refused. `real-path`
  (the canonical path) is refused likewise, so its answer never names a path outside the root.
- **Protected writes.** Even inside the root, nothing may write the codebase file, its SQLite
  `-wal`, `-shm` and `-journal` files, its interaction log, a file named `.alang-export`, or
  anything in a directory holding one (exports and library bundles). Names match ignoring ASCII
  case only, and a hard link to the image is caught by inode. Reading these files is allowed.
- **Refusals.** A refused builtin returns `(Err (Other "not allowed"))`. The run's first refusal
  adds an `fs.not_allowed` note to the reply, kept even when the run faults. `std.fs`'s
  `walk-dir` stops at a symlink that leaves the root with `(Err (Pair p (Other "not allowed")))`.
- **`alang serve --allow-fs`** lifts the directory limit: paths go to the OS as given, and `cwd`
  is the process's. Writes to the codebase's own files and to exports are still refused.
- **`build`** must write its executable under the codebase's directory (anywhere, with
  `--allow-fs`), and never over a protected file: otherwise it fails with `build.bad_output`.
- **Log redaction.** When a call's run reads an environment variable (`env-var` returns
  `(Some _)`), its line in the interaction log records `"result": {"redacted": "env-var"}`; the
  reply itself is unchanged. Once a debug session has read one, every later reply it logs is
  redacted. This holds with or without `--allow-fs`.

The sandbox guards against an agent's mistakes and casual misuse through eval, not against a
hostile process on the same machine. alang code can't create links or directories or rename
anything, so the race between checking a path and opening it can only be exploited from outside
alang. A hard link, made beforehand, from inside the root to a file outside it is out of scope.

| Code | Meaning |
| --- | --- |
| `fs.not_allowed` | A note: an MCP `eval` or debug session was refused a path (outside the root, or a protected write). |
| `build.bad_output` | `build` can't write its executable there: an empty path, a directory, a protected file or an export directory, its directory does not exist, its path is not valid UTF-8, or (over MCP, without `--allow-fs`) outside the codebase's directory. |

## The CLI

Every command but `guide` and `migrate` takes `--codebase <file>` (or `--codebase=<file>`). Diagnostics go to
stderr as one JSON object per line. Exit status: 0 on success, 1 on diagnostics, 2 on a usage
error, 101 on an `eval.*` fault, and `n` when the evaluated program calls `exit n`.
`alang --help` lists the exact syntax.

| Command | What it does |
| --- | --- |
| `alang guide` | Print the language guide (the MCP server's agent instructions). |
| `alang migrate OLD NEW` | Copy a format-5, 6, 7, 8, 9, 10 or current (11) image into a new file in the current format (the old file is untouched). Older images are refused with `store.needs_rewrite` (see Upgrading). |
| `alang serve [--allow-net] [--allow-fs]` | Run the MCP server on stdio. Creates the codebase if missing. `--allow-net` lets its `eval` and debug sessions reach any host (see Networking); `--allow-fs` lets them use files outside the codebase's directory (see File access). |
| `alang define <source-file\|->` | Add the forms in a file (or stdin, with `-`). Creates the codebase if missing. |
| `alang update <name> <source-file\|->` | Replace one name with the single form in a file or stdin (a spec by its target's name), as the MCP `update` tool does. |
| `alang eval [--seed n] [--real-clock] '<expr>'` | Type-check and run an expression in the interpreter. `--seed` picks the interleaving of spawned tasks (default 0); `--real-clock` makes `sleep` really wait. |
| `alang check [name] [--trials n] [--seed s\|random] [--exhaustive] [--prove]` | Run specs and laws; exits 1 unless every property passed. `--prove` also tries an SMT proof (see Proofs). |
| `alang check --adequacy [--target <def>] <name>` | Mutation-test a passing spec or law; exits 1 if a mutant survived, time ran out before every mutant was tried, or no mutant ran. |
| `alang build --main <name> -o <out>` | Compile a `(-> Unit Unit)` definition to a native executable. |
| `alang view <name>` | Print a name's source, its spec and the latest checks. |
| `alang ls [prefix] [--namespace <ns>] [--include-libs]` | List names with their types and check status. |
| `alang typeof '<expr>'` | Print an expression's type without running it. |
| `alang find [--docs] [--namespace <ns>] [--include-libs] <pattern>` | Search definitions: a bare word matches names (substring), a parenthesised pattern matches types, and a bare capitalised type name such as `Int` does both (type matches first); `--docs` searches note text. |
| `alang notes <name>` | Print a name's notes. |
| `alang note add\|edit\|rm …` | Add, replace or delete a note (text from a file or `-`). |
| `alang lock <name>` / `unlock <name>` / `locks` | Approve, un-approve and list locked specs, laws and assumptions (see below). |
| `alang assumptions` | List every `(assume-total NAME)` claim: `NAME<TAB>current` or `NAME<TAB>stale`, with `<TAB>locked` or `<TAB>drifted` when locked. |
| `alang export <dir>` | Write the codebase as source files, notes, locks and library bundles, for git. Refuses while `todo` has entries, and with `export.unprintable` when a name would not read back. |
| `alang import <dir>` | Build a new codebase file from an exported directory. A directory with no `libs/lib/std` (even if std is mounted elsewhere) gets the builtin std at `lib.std`. |
| `alang lib install\|upgrade\|remove\|ls\|pack\|unmount …` | Manage libraries (bundles made by `lib pack`, or `builtin` for std). |

`define`, `update`, `view`, `ls`, `typeof` and `find` share their logic with the MCP tools of the
same names; `--json` prints the tool's result as one JSON line instead of text. `ls` and `find`
hide installed libraries unless given `--include-libs`, a `--namespace` inside a library, or a prefix or pattern
starting with `lib.`. `define` and `update` exit 0 once the change is committed, even when its
checks fail; the failures are printed.

`eval` and `build` need an existing codebase. `import` refuses an existing one.

To change a spec, put the whole new spec form in a file and replace it by its target's name:

```sh
cat > double-spec.al <<'EOF'
(spec double : (-> Int Int)
  (prop twice (fn (x) (eq (double x) (+ x x))))
  (prop even (fn (x) (eq (% (double x) 2) 0))))
EOF
alang update --codebase app.alang double double-spec.al
alang view --codebase app.alang double
```

`update` re-runs the spec's checks and prints them. A locked property can't be changed or
removed this way (`spec.locked`); add new ones beside it, or `alang unlock` it first.

## Proofs

`alang check --prove [name]` (MCP: `check` with `prove: true`) also tries to prove each property
with an SMT solver, on top of the usual run. A proved property reads `passed (proved)`, the
strongest evidence: example < sampled < exhaustive < proved. A property that can't be proved
keeps its sampled (or exhaustive) evidence, and the CLI adds why, e.g.
`len-pos: passed (sampled, 100 trials, seed …); proof: not_attempted (uses String in len-pos)`. The proof
status is one of `proved`, `refuted`, `unknown`, `timeout`, `not_attempted`, `no_solver` or
`vacuous`.
`--prove` composes with `--exhaustive`, not with `--adequacy`, and doesn't change the exit status
rules or the call's time budget.

**Installing a solver.** alang talks to z3 (or cvc5) over a pipe. `mise install` installs the z3
version pinned in `mise.toml`; `brew install z3` works too. `ALANG_SMT` picks the solver: unset or
`z3` (z3 on `PATH`), `cvc5`, an absolute path to either, or `none` to turn proving off. Without a
solver every property says `no_solver` and keeps its sampled (or exhaustive) evidence.

**What can be proved.** Everything the property reaches (its callees, transitively) must be:
- pure: no io, `st`, async or user effects or handlers (but see Handlers below), and
  terminating, unless the function is claimed with `(assume-total NAME)`;
- first-order, except for function arguments the call site makes known: a named function, a
  builtin such as `+`, or a lambda (its captured variables become extra parameters). The callee
  is copied once per such argument (`fold` with `+`; identical lambdas share one copy), through
  its own recursion, at most 4 levels deep (`specialises function arguments too deeply in
  NAME`). A function computed at run time, stored in data, bound with `let` or partially applied
  is still out (`uses a function value in NAME (argument K of CALLEE is not a known function)`).
  A lambda passed for a parameter that may already diverge (an assumed-total callee's) may not
  define a `letrec` or call back into a recursive group, its enclosing function's or an outer
  `letrec`'s: the claim would hide that it may not terminate (`may not terminate: …`). Since an
  argument's `div` reaches the caller, such a cycle is already declined there unless its
  function is itself claimed total, so this is defence in depth;
- over Int, Bool, Char and Unit, and data types and GADTs built from them (no String, Float,
  Bytes, Array, Ref, …; no existential constructors); an opaque input with `(generate-via f)`
  is taken over f's input (see Data types);
- built from literals, variables, calls, constructors, `let`, `if`, `match` and the builtins
  `+ - * / % < <= > >= not eq compare char->int int->char`. Int is 63-bit and wraps, as at run
  time.

`/` and `%` are allowed only where the solver shows the divisor can't be zero on that path,
given the `if`/`match` conditions inside the function that divides. Each function's check is
over its own parameters: a guard in a caller or in the property doesn't count, and recursive
callees are left uninterpreted. Otherwise, or when the solver can't decide (`unknown` or out of
time), the property is not attempted, with `possible division by zero at PATH`. `int->char` is
allowed only where the solver shows the Int is a Unicode scalar value (0–0x10FFFF, not a
surrogate), with `possible invalid int->char at PATH` otherwise. A function with `requires` rows
is checked assuming them; then every call of it in what the property reaches (its own recursive
calls, and calls in `letrec` members and lambdas, included) must meet them, or the property is
not attempted, with `a call may break NAME/ROW at PATH`. A cached proof that assumed a
function's rows holds only while they are still its rows. Anything else outside the fragment is
not attempted, and the reason names the first offender: `uses String in NAME`, `may not
terminate: NAME`, `uses a function value in NAME`.

**How.** First a plain query: the negated property over its inputs. `unsat` is a proof. A
counterexample from the solver is replayed in the interpreter: if it fails, it's an ordinary
counterexample (shrunk, shown as source; the property fails, `proof: refuted`). If it passes,
the encoding is wrong (an alang bug): the result gets a `check.smt_mismatch` warning and keeps
its sampled (or exhaustive) evidence; set `ALANG_SMT_DUMP=DIR` to save the query. If the plain
query is undecided, structural induction is tried on each input of a recursive data type, in
parameter order, one case per constructor. Each case tries the hypothesis at the other inputs
as given first, then with them left general. That reads `passed (proved by induction on xs)`.
There is no lemma discovery: a law that needs one stays `unknown`. Each property's attempt gets
2000 ms of wall-clock time (`ALANG_SMT_TIME_MS`), the division checks included, capped by what
is left of the call's time budget.

**Handlers.** A property shaped `(fn (x …) (H (fn () BODY)))`, as a conformance row is, can be
proved when H is a stored handler whose clauses are tail-resumptive: each one resumes once, as
its last step, with a pure value, as in `(get (k resume) (resume 0))`. The handler is eliminated
by putting each clause's value in place of its operation in BODY, which leaves a pure body. A
handler that threads state through its clauses (they return functions, like
`with-memory-store`'s) is not attempted.

**Trust.** A proof is the solver's `unsat`, taken at its word: alang doesn't check a certificate.
`ALANG_SMT` decides which solver that is, so point it only at a z3 or cvc5 you trust. Every
`sat` model is replayed in the interpreter, so a wrong `sat` can't produce a counterexample, but a
wrong `unsat` would produce a wrong `proved`.

**Assumptions.** A proof that reaches an `(assume-total NAME)` function takes the claim at its
word and says so: `passed (proved, assuming total: gcd)`. `unassume`, or changing the function
so the claim goes stale, drops the proof.

**Caching.** A proof is cached by content hash like any check result, with the solver, the
encoding version and the assumptions it used. `define` and a plain `check` show a cached proof
without running the solver, and `check --prove` without proving it again, unless its solver is
a different one. A change to anything the property reaches gives it a new hash, so it is
sampled afresh and has no proof (a modular proof can come back: see below). `unassume`, a stale
assumption or a new encoding version (an alang upgrade) drops the proof without re-running
anything: the property falls back to its cached sampled (or exhaustive) evidence. `unknown`,
`timeout`, `not_attempted`, `vacuous`, mismatches and `no_solver` are never cached. Proofs live
only in the image's cache: `export` doesn't write them, so an imported image is proved again.

**Requires rows.** A spec can state a precondition next to its properties:

```
(spec pred : (-> Int Int)
  (requires pos (fn (n) (> n 0)))
  (prop smaller (fn (n) (< (pred n) n))))
```

`(requires NAME (fn (x …) COND))` takes exactly the spec's inputs (as many as the spec type's
arguments) and returns a Bool, purely and totally. Callers must ensure it; the spec's props are
checked only where it holds. Rows of both kinds share one namespace and may come in any order,
and a spec may have only requires rows. A polymorphic spec needs an explicit `forall` for its
requires rows to type. A row that has the wrong number of inputs, isn't Bool, needs an effect
(`div` included, unless `assume-total` removes it), sits on a non-function spec type or on a spec
with no inputs (`(-> R)`) is a `spec.bad_requires` error at `define`/`update`.

Filtering follows the calling convention: a property whose body calls the spec's subject on its
own first inputs, in order (`(pred n)` in `smaller`), runs only on inputs that meet every requires
row. Other inputs are discarded (counted in `discarded`), a requires row that rarely holds gets
`check.vacuous`, and a counterexample always meets the requires. A property that calls the
subject any other way (computed arguments, another order, fewer inputs) is checked unfiltered. The
filter is part of the property's hash: changing a requires row re-checks the props it filters,
and is refused (`spec.locked`) when one of them is locked. With `--prove`, a property whose
requires rows can never hold all at once is `vacuous`: the solver checks the guard before it
reports `proved`, and a vacuous proof is never cached. When that check is undecided the proof
stands, and the CLI adds `; proof note: could not check that the requires can hold (…)`; such a
proof isn't cached, so the next `--prove` checks again. A requires row is not a property itself:
`check pred/pos` is `check.not_a_property` (as are `--adequacy` and `debug --replay` on it), and
MCP `ls` shows its `check` as `precondition`.

**Modular proofs.** A property's callees are normally inlined into its query. When a callee has
spec props that are currently proved, they are tried first instead of its body: the callee becomes
an uninterpreted function and its proved props become axioms. That reads `passed (proved by
induction on xs, modular via append)` (MCP: `proof.method: "modular"`, `callees: ["append"]`,
`by: "induction on xs"`). A callee is abstracted only when it is not the property's own subject,
not mutually recursive, called at the Int instance (props are proved at Int, so they say nothing
about `(List Bool)`), and has at least one proved prop that uses it (calls it, so that its proof
covered the callee's body, a possible division by zero included, under the callee's `requires`
rows); its other proved props come along as axioms. Every call of an abstracted callee with
`requires` rows must meet them, as for an inlined one. Requires rows are always inlined. The
modular attempt gets half the property's time, at most 4 s; when it can't decide, isn't
attempted, or the solver's counterexample passes in the interpreter (the interface is too weak),
the property falls back to the inlined attempt with the rest of its time. If the inlined
encoding, asked about that same input, also says the property fails there, the encoding is
wrong: the result gets a `check.smt_mismatch` warning and no proof from the fallback is kept. A
modular proof is cached by its exact query (the callees' signatures and axioms, not their
bodies), so it survives any change to a callee's implementation once the props it used are
proved again: until then the caller shows its sampled evidence, and re-proving the callee brings
the caller's proof back without the solver. A modular proof stays valid while every callee prop
it used is still proved: proving more of a callee's props keeps it, though only a property's 8
newest modular rows are rebuilt from their axioms. Changing a prop it used, renaming a callee or
withdrawing an assumption a callee's proof rests on needs `--prove` again.

**Call-site checks.** With `--prove` (MCP `prove: true`) only, each call in the implementation
of each spec being checked to a callee with requires rows is checked: the solver looks for an
input that reaches the call with a requires row false, and the model is replayed in the
interpreter. A confirmed call is a `spec.precondition` warning on the caller's result, never an
error:

```
back/any: passed (proved); warning spec.precondition: `back` calls `pred` at back/body/fn-body with (-4611686018427387903), which `pred/pos` rejects
```

The caller's own requires rows are assumed (its callers must ensure them). A model the replay
doesn't confirm is a `check.smt_mismatch` warning instead. Results are cached by the caller and
its callees' requires rows. Laws and definitions without a spec are not callers. A call in a
`letrec` member is checked for every argument the member accepts, not only those the caller
passes, and without the caller's requires rows. When some argument could break the row, no
caller input replays it, so the caller is listed as unchecked rather than given a warning. So is
a caller that calls a callee with requires rows inside a lambda, or passes one as a function
argument. A caller whose calls couldn't be checked (outside the fragment, or undecided) is named
in one `check.preconditions_unchecked` note (info):

```
note check.preconditions_unchecked: `shout` (uses String in shout)
```

## Locks

Locks record a human's approval of a property. `alang lock <name>` locks a definition's spec
properties and its `(assume-total name)` claim (or one property, `name/prop`, or a law) as they
are now. Agents can then add new properties but can't change or remove locked ones. When a
helper a locked property depends on changes, the lock is marked drifted and shows up in `todo`
as `spec.locked_drift`; the human reviews it and runs `alang lock` again to re-approve, or
`alang unlock` to drop it.
`alang locks` lists every lock with its state.

Locking is CLI-only on purpose: the MCP server has no tool to lock or unlock, so an agent can't
approve its own properties.

## Environment variables

| Variable | Effect |
| --- | --- |
| `ALANG_CLANG` | Path to the clang used for native builds (default: `clang` on `PATH`). |
| `ALANG_CHECK_TIME_MS` | Time budget, in milliseconds, for property checks: those `define`/`update` run, `check`, and `check --adequacy` (CLI and server). |
| `ALANG_SMT` | The SMT solver for `--prove` (and MCP `check` with `prove: true`): `z3` (default, on `PATH`), `cvc5`, an absolute path to either, or `none`. |
| `ALANG_SMT_TIME_MS` | Wall-clock time per property's proof attempt, in milliseconds, for `--prove` and MCP `prove: true` (default 2000; capped by the call's budget). |
| `ALANG_SMT_DUMP` | A directory: under `--prove` or MCP `prove: true`, when the SMT encoding disagrees with the interpreter (`check.smt_mismatch`), the query is saved there. |
| `ALANG_SANITIZE` | `thread` or `address`: build native executables with that sanitizer. |
| `ALANG_THREADS` | Worker threads in a native executable (1–1024; default: the number of cores). |
| `ALANG_IO_THREADS` | File and stdin IO threads in a native executable (1–64; default 4). |
| `ALANG_CHECK_LEAKS` | `1`: a native executable fails with status 101 if objects are still live at exit (a runtime debugging aid). |
