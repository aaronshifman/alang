#!/usr/bin/env python3
"""S1 Task 0: re-checks the reviewed inventory (table.py) against the code.

  /usr/bin/python3 scripts/arg-order/inventory.py [--root ROOT]

Lists every builtin (crates/alang-types/src/builtins.rs) and every exported std function
(crates/alang-mcp/std-src/*.al, names without an `internal` segment) with two or more arguments,
and exits non-zero when one is missing from table.py (REORDERS or KEPT), when table.py has a row
the code lacks, or when a REORDERS row's old parameters no longer match the code (a std def's
parameter names, or a builtin's argument count). Each such line is a new or changed row for the
user to review before any conversion. With --done it also checks that applied.txt names every
REORDERS row (Task 16).
"""

import argparse
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from convert import LEDGER, Node, Tok, identity, read  # noqa: E402
from table import KEPT, REORDERS  # noqa: E402


def arity_of_type(ty):
    top, _ = read(identity(ty, 0, "code"))
    c = top[0].code()
    if isinstance(c[0], Tok) and c[0].text == "forall":
        c = c[2].code()
    if not (isinstance(c[0], Tok) and c[0].text == "->"):
        return 0
    return len(c) - 2


def builtins(root):
    src = open(os.path.join(root, "crates/alang-types/src/builtins.rs")).read()
    table = src.split("pub const BUILTINS")[1].split("];")[0]
    return {n: arity_of_type(t) for n, t in re.findall(r'\(\s*"([^"]+)",\s*"([^"]+)",?\s*\)', table)}


def std_exports(root):
    """name -> (namespace, parameter names) for each exported std def with a fn body."""
    out = {}
    for f in sorted(glob.glob(os.path.join(root, "crates/alang-mcp/std-src/*.al"))):
        src = open(f).read()
        top, _ = read(identity(src, 0, "code"))
        ns = None
        for form in top:
            if not isinstance(form, Node) or not form.code():
                continue
            c = form.code()
            if c[0].text == "namespace":
                ns = c[1].text
            if c[0].text != "def" or "internal." in c[1].text:
                continue
            body = c[4] if len(c) > 4 and isinstance(c[2], Tok) and c[2].text == ":" else c[2]
            if isinstance(body, Node) and body.code() and body.code()[0].text == "fn":
                out[c[1].text] = (ns, [p.text for p in body.code()[1].code()])
    return out


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.normpath(os.path.join(os.path.dirname(__file__), "..", "..")))
    ap.add_argument("--done", action="store_true")
    a = ap.parse_args(argv)
    problems = []
    found = {}
    for n, k in builtins(a.root).items():
        if k >= 2:
            found[n] = ("builtin", k, None)
    for n, (ns, ps) in std_exports(a.root).items():
        if len(ps) >= 2:
            found[n] = (ns, len(ps), ps)
    rows = {n: r[0] for n, r in REORDERS.items()}
    rows.update({n: r[0] for n, r in KEPT.items()})
    for n in sorted(set(found) - set(rows)):
        problems.append("NEW (no row): %s %s, %d arguments %s" % (found[n][0], n, found[n][1], found[n][2] or ""))
    for n in sorted(set(rows) - set(found)):
        problems.append("GONE (row, no code): %s %s" % (rows[n], n))
    for n, (mod, old, new, area, review) in sorted(REORDERS.items()):
        if n not in found:
            continue
        m, k, ps = found[n]
        if m != mod:
            problems.append("MOVED: %s is in %s, the table says %s" % (n, m, mod))
        elif ps is not None and ps != old.split() and ps != new.split():
            problems.append("CHANGED: %s takes (%s), the table says (%s)" % (n, " ".join(ps), old))
        elif k != len(old.split()):
            problems.append("CHANGED: %s takes %d arguments, the table says %d" % (n, k, len(old.split())))
    if a.done:
        done = set(open(LEDGER).read().split()) if os.path.exists(LEDGER) else set()
        for n in sorted(set(REORDERS) - done):
            problems.append("NOT APPLIED: %s" % n)
    b = sum(1 for v in found.values() if v[0] == "builtin")
    print("%d builtins and %d std functions with two or more arguments; %d rows change, %d stay"
          % (b, len(found) - b, len(REORDERS), len(KEPT)))
    for p in problems:
        print(p)
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main(sys.argv[1:])
