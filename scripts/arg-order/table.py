"""S1's reorder table: every builtin and std function whose argument order changes.

Generated from the reviewed inventory
(docs/superpowers/plans/2026-11-28-alang-arg-order-s1-inventory.md), subject-last rows only.
Each entry: name -> (module, old parameters, new parameters, area, review).
`module` is "builtin" or the std namespace that owns the name. `review` is why every rewritten
call goes on the hand-review list: "same-type" (old-order calls still type-check), "writer"
(J4: every file writer), or "" (an old-order call fails to type-check).
"""

REORDERS = {
    # builtins: Int shifts
    "shift-left": ("builtin", "x k", "k x", "shifts", "same-type"),
    "shift-right": ("builtin", "x k", "k x", "shifts", "same-type"),
    "shift-right-logical": ("builtin", "x k", "k x", "shifts", "same-type"),
    # builtins: strings and bytes
    "string-char-at": ("builtin", "s i", "i s", "text", ""),
    "substring": ("builtin", "s start end", "start end s", "text", ""),
    "bytes-get": ("builtin", "b i", "i b", "text", ""),
    "bytes-slice": ("builtin", "b start end", "start end b", "text", ""),
    # builtins: arrays and refs
    "array-get": ("builtin", "a i", "i a", "state", ""),
    "array-set!": ("builtin", "a i x", "i x a", "state", ""),
    "array-push!": ("builtin", "a x", "x a", "state", ""),
    "ref-set!": ("builtin", "r x", "x r", "state", ""),
    # builtins: files
    "write-file": ("builtin", "path text", "text path", "files", "same-type"),
    "write-file-bytes": ("builtin", "path b", "b path", "files", "writer"),
    "append-file": ("builtin", "path text", "text path", "files", "same-type"),
    # builtins: sockets
    "tcp-read": ("builtin", "c n", "n c", "net", ""),
    "tcp-write": ("builtin", "c b", "b c", "net", ""),
    # builtins: concurrency
    "spawn": ("builtin", "s f", "f s", "conc", ""),
    "send": ("builtin", "ch v", "v ch", "conc", ""),
    "with-mutex": ("builtin", "m f", "f m", "conc", ""),
    # std
    "array-fill": ("std.array", "a x", "x a", "std.array", ""),
    "write-lines": ("std.fs", "p xs", "xs p", "std.fs", "writer"),
    "append-lines": ("std.fs", "p xs", "xs p", "std.fs", "writer"),
    "header-get": ("std.http", "hs name", "name hs", "std.http", ""),
    "parse-response": ("std.http", "p chunk", "chunk p", "std.http", ""),
    # J18 (user, 2026-11-28): the client goes last
    "request": ("std.http", "cl req", "req cl", "std.http", ""),
    "get": ("std.http", "cl s", "s cl", "std.http", ""),
    "post": ("std.http", "cl s ct body", "s ct body cl", "std.http", ""),
    "clamp": ("std.int", "x lo hi", "lo hi x", "std.int", "same-type"),
    "nth": ("std.list", "xs i", "i xs", "std.list", ""),
    "take": ("std.list", "xs n", "n xs", "std.list", ""),
    "drop": ("std.list", "xs n", "n xs", "std.list", ""),
    "map-get": ("std.map", "m k", "k m", "std.map", ""),
    "map-has": ("std.map", "m k", "k m", "std.map", ""),
    "map-update": ("std.map", "f m k", "f k m", "std.map", ""),
    "map-put": ("std.map", "m k v", "k v m", "std.map", ""),
    "map-remove": ("std.map", "m k", "k m", "std.map", ""),
    "take-exact": ("std.net", "b n", "n b", "std.net", ""),
    "split-until": ("std.net", "b d", "d b", "std.net", "same-type"),
    "reader-line-max": ("std.net", "r m", "m r", "std.net", ""),
    "reader-until": ("std.net", "r d", "d r", "std.net", ""),
    "reader-until-max": ("std.net", "r d m", "d m r", "std.net", ""),
    "reader-exact": ("std.net", "r n", "n r", "std.net", ""),
    "write-string": ("std.net", "c s", "s c", "std.net", ""),
    "serve": ("std.net", "l handler", "handler l", "std.net", ""),
    "unwrap-or": ("std.option", "o d", "d o", "std.option", ""),
    "set-add": ("std.set", "s x", "x s", "std.set", ""),
    "set-remove": ("std.set", "s x", "x s", "std.set", ""),
    "set-has": ("std.set", "s x", "x s", "std.set", ""),
    "join": ("std.string", "parts sep", "sep parts", "std.string", ""),
    "split": ("std.string", "s sep", "sep s", "std.string", "same-type"),
    "replace": ("std.string", "s old new", "old new s", "std.string", "same-type"),
    "starts-with": ("std.string", "s prefix", "prefix s", "std.string", "same-type"),
    "ends-with": ("std.string", "s suffix", "suffix s", "std.string", "same-type"),
    "string-find": ("std.string", "s needle", "needle s", "std.string", "same-type"),
    "repeat": ("std.string", "s n", "n s", "std.string", ""),
    "pad-left": ("std.string", "s width c", "width c s", "std.string", ""),
}


def perm(name):
    """new argument i is old argument perm[i]."""
    _, old, new, _, _ = REORDERS[name]
    old, new = old.split(), new.split()
    return [old.index(p) for p in new]


# Every other builtin and std function with two or more arguments: unchanged, by category.
# name -> (module, category). Task 0 checks REORDERS and KEPT together cover every one.
KEPT = {
    '+': ('builtin', 'exempt'),
    '-': ('builtin', 'exempt'),
    '*': ('builtin', 'exempt'),
    '/': ('builtin', 'exempt'),
    '%': ('builtin', 'exempt'),
    '<': ('builtin', 'exempt'),
    '<=': ('builtin', 'exempt'),
    '>': ('builtin', 'exempt'),
    '>=': ('builtin', 'exempt'),
    'bit-and': ('builtin', 'exempt'),
    'bit-or': ('builtin', 'exempt'),
    'bit-xor': ('builtin', 'exempt'),
    '+.': ('builtin', 'exempt'),
    '-.': ('builtin', 'exempt'),
    '*.': ('builtin', 'exempt'),
    '/.': ('builtin', 'exempt'),
    '<.': ('builtin', 'exempt'),
    '<=.': ('builtin', 'exempt'),
    '>.': ('builtin', 'exempt'),
    '>=.': ('builtin', 'exempt'),
    'powf': ('builtin', 'exempt'),
    'atan2': ('builtin', 'exempt'),
    'eq': ('builtin', 'exempt'),
    'compare': ('builtin', 'exempt'),
    'string-append': ('builtin', 'exempt'),
    'bytes-append': ('builtin', 'exempt'),
    'array-new': ('builtin', 'no subject'),
    'tcp-connect': ('builtin', 'no subject'),
    'tcp-listen': ('builtin', 'no subject'),
    'timeout': ('builtin', 'already compliant'),
    'race': ('builtin', 'exempt'),
    'array-map': ('std.array', 'already compliant'),
    'array-fold': ('std.array', 'already compliant'),
    'io-error-message': ('std.fs', 'already compliant'),
    'url-resolve': ('std.http', 'already compliant'),
    'response-parser': ('std.http', 'no subject'),
    'client-with': ('std.http', 'no subject'),
    'min': ('std.int', 'exempt'),
    'max': ('std.int', 'exempt'),
    'pow': ('std.int', 'exempt'),
    'gcd': ('std.int', 'exempt'),
    'append': ('std.list', 'exempt'),
    'map': ('std.list', 'already compliant'),
    'filter': ('std.list', 'already compliant'),
    'any': ('std.list', 'already compliant'),
    'all': ('std.list', 'already compliant'),
    'find': ('std.list', 'already compliant'),
    'concat-map': ('std.list', 'already compliant'),
    'partition': ('std.list', 'already compliant'),
    'sort-by': ('std.list', 'already compliant'),
    'fold': ('std.list', 'already compliant'),
    'fold-right': ('std.list', 'already compliant'),
    'zip': ('std.list', 'exempt'),
    'range': ('std.list', 'no subject'),
    'map-fold': ('std.map', 'already compliant'),
    'connect-within': ('std.net', 'no subject'),
    'option-map': ('std.option', 'already compliant'),
    'option-bind': ('std.option', 'already compliant'),
    'option-or': ('std.option', 'exempt'),
    'result-map': ('std.result', 'already compliant'),
    'result-map-err': ('std.result', 'already compliant'),
    'result-bind': ('std.result', 'already compliant'),
    'result-or': ('std.result', 'exempt'),
    'path-join': ('std.path', 'exempt'),
    'set-union': ('std.set', 'exempt'),
    'set-inter': ('std.set', 'exempt'),
    'set-diff': ('std.set', 'exempt'),
    'worker-pool': ('std.task', 'already compliant'),
    'par-map': ('std.task', 'already compliant'),
    'with-timeout': ('std.task', 'already compliant'),
}


AREAS = sorted({v[3] for v in REORDERS.values()})
