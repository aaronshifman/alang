#!/usr/bin/env python3
"""S1's dev-only call-site converter: rewrites calls to the functions in table.REORDERS from the
old argument order to subject-last, in alang sources and in alang text embedded in Rust.

  /usr/bin/python3 scripts/arg-order/convert.py --area AREA [--area ...] [--write] [--report FILE]
  /usr/bin/python3 scripts/arg-order/convert.py --names take,drop [--write] [--report FILE]

Without --write it changes nothing and prints the report (a dry run). With --write it rewrites the
files in place and appends the names to applied.txt; a name already there is refused, because a
second run would swap the arguments back. It always scans the whole repository scope (SCOPE), so
no file can be missed. It does not ship (S1 spec §6, O-4): it is deleted in S1's last task.

What it rewrites: a call `(NAME a1 .. an ...)`, NAME bare or `std.MOD.NAME`, with at least the
function's arity of arguments, whose NAME is not bound locally (fn parameter, let, match pattern,
handler clause parameter) and not defined by the file itself (a user's own `take`). In the std
module that owns NAME it also permutes the definition's parameters, its spec's and inline
annotation's argument types, and `requires` parameters.

What it flags for hand-editing (never rewritten): NAME used as a value, a partial application, an
over-application (the first n arguments are rewritten), a call left unclosed in a Rust string (a
snippet split across literals, or an assertion fragment like "(spawn s") or in prose (a call that
runs onto the next line), a file that defines its own NAME and each call it skips there, and a
comment between a rewritten call's arguments. Every rewrite of a function whose `review` is set (same-type swaps and J4's writers) goes on the review list.
"""

import argparse
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from table import AREAS, REORDERS, perm  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
LEDGER = os.path.join(HERE, "applied.txt")
CODE_EXT = (".al", ".alang")
PROSE_EXT = (".notes", ".md")
EXCLUDE = ("crates/alang-mcp/std/", "/target/", "crates/alang-mcp/tests/fixtures/")
SPECIAL_SKIP = {"data", "effect", "namespace", "use", "assume-total"}
LITERAL_ATOMS = {"true", "false", "unit", "_"}


def scope(root):
    out = []
    readme = os.path.join(root, "README.md")
    if os.path.isfile(readme):
        out.append(readme)
    for d, dirs, files in os.walk(os.path.join(root, "crates")):
        dirs[:] = sorted(x for x in dirs if x != "target")
        for f in sorted(files):
            p = os.path.join(d, f)
            rel = os.path.relpath(p, root)
            if any(e in "/" + rel for e in EXCLUDE):
                continue
            if f.endswith(CODE_EXT + PROSE_EXT + (".rs",)):
                out.append(p)
    return out


# ------------------------------------------------------------------ segments and decoding


class Segment:
    """A piece of a file holding alang text: `text` is the decoded alang text, `raw_at[i]` the
    file offset of decoded character i (raw_at[len(text)] is the segment's end)."""

    def __init__(self, text, raw_at, mode):
        self.text, self.raw_at, self.mode = text, raw_at, mode


def identity(text, base, mode):
    return Segment(text, list(range(base, base + len(text) + 1)), mode)


def decode_rust(raw, base):
    """Decodes a normal Rust string literal's body, keeping each character's raw offset."""
    out, at, i, n = [], [], 0, len(raw)
    while i < n:
        c = raw[i]
        if c == "\\" and i + 1 < n:
            e = raw[i + 1]
            if e == "\n":  # line continuation: the newline and leading whitespace vanish
                j = i + 2
                while j < n and raw[j] in " \t\n\r":
                    j += 1
                i = j
                continue
            m = re.match(r"u\{([0-9a-fA-F_]+)\}", raw[i + 1 :])
            if m:
                out.append(chr(int(m.group(1).replace("_", ""), 16)))
                at.append(base + i)
                i += 1 + m.end()
                continue
            m = re.match(r"x([0-9a-fA-F]{2})", raw[i + 1 :])
            if m:
                out.append(chr(int(m.group(1), 16)))
                at.append(base + i)
                i += 4
                continue
            out.append({"n": "\n", "t": "\t", "r": "\r", "0": "\0"}.get(e, e))
            at.append(base + i)
            i += 2
            continue
        out.append(c)
        at.append(base + i)
        i += 1
    at.append(base + n)
    return Segment("".join(out), at, "code")


def looks_like_alang(text):
    """A Rust literal holds alang code when it starts with a form or defines something; any
    other literal (messages, hints, names) is read as prose: exact calls only, no value flags."""
    t = text.lstrip()
    return t.startswith("(") or "(def " in t or "(fn (" in t


def rust_segments(src):
    """Every string literal of a Rust file (code mode) and every comment line (prose mode)."""
    segs, i, n = [], 0, len(src)
    while i < n:
        if src.startswith("//", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            segs.append(identity(src[i:j], i, "prose"))
            i = j
            continue
        if src.startswith("/*", i):
            j = src.find("*/", i)
            j = n if j < 0 else j + 2
            for k, line in enumerate(src[i:j].split("\n")):
                off = i + sum(len(x) + 1 for x in src[i:j].split("\n")[:k])
                segs.append(identity(line, off, "prose"))
            i = j
            continue
        word_before = i > 0 and (src[i - 1].isalnum() or src[i - 1] == "_")
        m = re.match(r'b?r(#*)"', src[i:])
        if m and not word_before:
            end = '"' + m.group(1)
            st = i + m.end()
            j = src.find(end, st)
            seg = identity(src[st:j], st, "code")
            seg.mode = "code" if looks_like_alang(seg.text) else "prose"
            segs.append(seg)
            i = j + len(end)
            continue
        if src[i] == "'":
            m = re.match(r"'(\\u\{[0-9a-fA-F]+\}|\\x[0-9a-fA-F]{2}|\\.|[^\\'])'", src[i:])
            i += m.end() if m else 1
            continue
        if src[i] == '"' or (src[i] == "b" and src.startswith('b"', i) and not word_before):
            st = i + (2 if src[i] == "b" else 1)
            j = st
            while src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            seg = decode_rust(src[st:j], st)
            seg.mode = "code" if looks_like_alang(seg.text) else "prose"
            segs.append(seg)
            i = j + 1
            continue
        i += 1
    return segs


def file_segments(path, src):
    if path.endswith(".rs"):
        return rust_segments(src)
    if path.endswith(PROSE_EXT):
        segs, off = [], 0
        for line in src.split("\n"):
            segs.append(identity(line, off, "prose"))
            off += len(line) + 1
        return segs
    return [identity(src, 0, "code")]


# ------------------------------------------------------------------ reading


class Tok:
    def __init__(self, kind, start, end, text):
        self.kind, self.start, self.end, self.text = kind, start, end, text


class Node:
    def __init__(self, open_tok):
        self.open, self.items, self.close = open_tok, [], None

    @property
    def start(self):
        return self.open.start

    @property
    def end(self):
        return self.close.end if self.close else None

    def code(self):
        return [x for x in self.items if not (isinstance(x, Tok) and x.kind == "comment")]


DELIM = set("()[];\"")


def tokenize(t, prose):
    toks, i, n = [], 0, len(t)
    while i < n:
        c = t[i]
        if c.isspace():
            i += 1
        elif c in "([":
            toks.append(Tok("open", i, i + 1, c))
            i += 1
        elif c in ")]":
            toks.append(Tok("close", i, i + 1, c))
            i += 1
        elif c == ";" and not prose:
            j = t.find("\n", i)
            j = n if j < 0 else j
            toks.append(Tok("comment", i, j, t[i:j]))
            i = j
        elif c == '"' or t.startswith('#x"', i):
            j = i + (3 if c == "#" else 1)
            while j < n and t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            if j >= n:
                toks.append(Tok("broken", i, n, t[i:]))
                return toks
            toks.append(Tok("atom", i, j + 1, t[i : j + 1]))
            i = j + 1
        elif t.startswith("#\\", i) and i + 2 < n:
            j = i + 3
            if t[i + 2].isalnum():
                while j < n and t[j].isalnum():
                    j += 1
            toks.append(Tok("atom", i, j, t[i:j]))
            i = j
        elif c == "{":
            j = t.find("}", i)
            j = n - 1 if j < 0 else j
            toks.append(Tok("atom", i, j + 1, t[i : j + 1]))
            i = j + 1
        else:
            j = i
            while j < n and not t[j].isspace() and t[j] not in DELIM:
                j += 1
            if j == i:
                j = i + 1
            toks.append(Tok("atom", i, j, t[i:j]))
            i = j
    return toks


def read(seg):
    """The segment's top-level items; unmatched `)` are dropped, unclosed lists keep close=None."""
    toks = tokenize(seg.text, seg.mode == "prose")
    top, stack, broken = [], [], False
    for tk in toks:
        cur = stack[-1].items if stack else top
        if tk.kind == "open":
            nd = Node(tk)
            cur.append(nd)
            stack.append(nd)
        elif tk.kind == "close":
            if stack:
                stack.pop().close = tk
        elif tk.kind == "broken":
            broken = True
        else:
            cur.append(tk)
    return top, broken


# ------------------------------------------------------------------ analysis and rendering


def resolve(atom):
    """The table name an atom calls, if any: bare `take` or `std.list.take`."""
    if atom in REORDERS:
        return atom
    for name, row in REORDERS.items():
        mod = row[0]
        if mod != "builtin" and atom == mod + "." + name:
            return name
    return None


def pattern_vars(p, out):
    if isinstance(p, Tok):
        if p.kind == "atom" and re.match(r"[a-z][\w!?*<>=+\-/.]*$", p.text) and p.text not in LITERAL_ATOMS:
            out.add(p.text)
    else:
        for x in p.code()[1:]:  # the head is the constructor
            pattern_vars(x, out)


def params_of(node):
    return {x.text for x in node.code() if isinstance(x, Tok)} if isinstance(node, Node) else set()


class Run:
    def __init__(self, names, root):
        self.names, self.root = set(names), root
        self.rewrites, self.flags, self.owner = [], [], []
        self.file = None

    def where(self, seg, pos):
        raw = seg.raw_at[min(pos, len(seg.raw_at) - 1)]
        return "%s:%d" % (os.path.relpath(self.file, self.root), self.src.count("\n", 0, raw) + 1)

    def flag(self, seg, pos, kind, name, text):
        self.flags.append((kind, name, self.where(seg, pos), text.strip()[:160]))

    def raw(self, seg, a, b):
        return self.src[seg.raw_at[a] : seg.raw_at[b]]

    def span_end(self, seg, x):
        if isinstance(x, Tok):
            return x.end
        if x.close:
            return x.close.end
        last = x.items[-1] if x.items else x.open
        return self.span_end(seg, last)

    # Renders x (a Tok or Node) as raw text with rewrites applied.
    def render(self, seg, x, bound, prose):
        if isinstance(x, Tok):
            if x.kind == "comment":
                return self.render_prose(seg, x)
            if not prose and x.kind == "atom":
                n = resolve(x.text)
                if n in self.names and x.text not in bound and n not in self.shadowed:
                    self.flag(seg, x.start, "value use", n, self.context(seg, x))
            return self.raw(seg, x.start, x.end)
        code = x.code()
        head = code[0] if code else None
        hname = head.text if isinstance(head, Tok) and head.kind == "atom" else None
        order = list(range(len(code)))  # code item k is rendered from code item order[k]
        inner = [bound] * len(code)
        skip = set()  # code items rendered verbatim (types, names)
        if not prose and hname in SPECIAL_SKIP:
            return self.raw(seg, x.start, self.span_end(seg, x))
        if not prose and hname == "fn" and len(code) >= 2:
            b = bound | params_of(code[1])
            inner = [bound, bound] + [b] * (len(code) - 2)
            skip.add(1)
        elif not prose and hname == "let" and len(code) >= 2 and isinstance(code[1], Node):
            b = set(bound)
            for bd in code[1].code():
                if isinstance(bd, Node) and bd.code() and isinstance(bd.code()[0], Tok):
                    b.add(bd.code()[0].text)
            inner = [("bindings", bound)] + [bound] + [b] * (len(code) - 2)
            inner[1] = ("bindings", bound)
            inner[0] = bound
        elif not prose and hname == "match":
            for k in range(2, len(code)):
                arm = code[k]
                if isinstance(arm, Node) and arm.code():
                    vs = set()
                    pattern_vars(arm.code()[0], vs)
                    inner[k] = ("arm", bound | vs)
        elif not prose and hname == "handle":
            for k in range(2, len(code)):
                cl = code[k]
                if isinstance(cl, Node) and len(cl.code()) >= 2:
                    inner[k] = ("clause", bound | params_of(cl.code()[1]))
        elif not prose and hname in ("def", "spec", "law", "refines", "prop", "requires"):
            skip.add(1)  # the defined name, or the property's label
            if len(code) > 3 and isinstance(code[2], Tok) and code[2].text == ":":
                skip.update({2, 3})
        elif not prose and hname == "the":
            skip.add(1)
        elif hname is not None:
            n = resolve(hname)
            if not prose and n in self.shadowed and hname not in bound:
                self.flag(seg, x.start, "skipped: file defines its own " + n, n,
                          self.raw(seg, x.start, self.span_end(seg, x)))
            if n in self.names and (prose or (hname not in bound and n not in self.shadowed)):
                arity = len(REORDERS[n][1].split())
                args = len(code) - 1
                text = self.raw(seg, x.start, self.span_end(seg, x))
                if prose and x.close is None:
                    self.flag(seg, x.start, "unclosed call (prose)", n, text)
                elif prose and args != arity:
                    pass  # prose: "(spawn it in a scope)" is English, not a call
                elif x.close is None:
                    if not prose:
                        self.flag(seg, x.start, "unclosed call", n, text)
                elif args < arity:
                    if not prose:
                        self.flag(seg, x.start, "partial application", n, text)
                else:
                    if args > arity:
                        self.flag(seg, x.start, "over-application", n, text)
                    p = perm(n)
                    order = [0] + [1 + p[i] for i in range(arity)] + list(range(arity + 1, len(code)))
                    between = [c for c in x.items if isinstance(c, Tok) and c.kind == "comment"]
                    if between and not prose:
                        self.flag(seg, x.start, "comment inside call", n, text)
        # Render children, then permute the code items' texts.
        rendered = []
        for k, c in enumerate(code):
            b = inner[k]
            if k in skip or (k == 0 and isinstance(c, Tok)):  # a head atom is not a value use
                rendered.append(self.raw(seg, c.start, self.span_end(seg, c)))
            elif isinstance(b, tuple) and b[0] == "bindings" and isinstance(c, Node):
                rendered.append(self.render_bindings(seg, c, b[1], prose))
            elif isinstance(b, tuple):
                rendered.append(self.render_arm(seg, c, b[1], prose) if isinstance(c, Node)
                                else self.render(seg, c, b[1], prose))
            else:
                rendered.append(self.render(seg, c, b, prose))
        out, pos, ci = [], x.start, 0
        out.append(self.raw(seg, x.start, x.open.end))
        pos = x.open.end
        for item in x.items:
            out.append(self.raw(seg, pos, item.start))
            if isinstance(item, Tok) and item.kind == "comment":
                out.append(self.render_prose(seg, item))
            else:
                out.append(rendered[order[ci]])
                ci += 1
            pos = self.span_end(seg, item)
        end = self.span_end(seg, x)
        out.append(self.raw(seg, pos, end))
        text = "".join(out)
        if order != list(range(len(code))):
            n = resolve(hname)
            before = self.raw(seg, x.start, end)
            self.rewrites.append((n, self.where(seg, x.start), before, text, prose))
        return text

    def render_arm(self, seg, arm, bound, prose):
        """A match arm or handler clause: the pattern or clause head verbatim, the body in scope."""
        code = arm.code()
        out, pos = [self.raw(seg, arm.start, arm.open.end)], arm.open.end
        for k, item in enumerate(arm.items):
            out.append(self.raw(seg, pos, item.start))
            if isinstance(item, Tok) and item.kind == "comment":
                out.append(self.render_prose(seg, item))
            elif item is code[0] or (len(code) > 2 and item is code[1]):
                out.append(self.raw(seg, item.start, self.span_end(seg, item)))
            else:
                out.append(self.render(seg, item, bound, prose))
            pos = self.span_end(seg, item)
        end = self.span_end(seg, arm)
        out.append(self.raw(seg, pos, end))
        return "".join(out)

    def render_bindings(self, seg, node, bound, prose):
        """A let's ((x e) ...): each name verbatim, each e in scope of the bindings before it."""
        out, pos = [self.raw(seg, node.start, node.open.end)], node.open.end
        for item in node.items:
            out.append(self.raw(seg, pos, item.start))
            if isinstance(item, Node) and item.code():
                out.append(self.render_arm(seg, item, bound, prose))
                if isinstance(item.code()[0], Tok):  # let is sequential: in scope from here on
                    bound = bound | {item.code()[0].text}
            else:
                out.append(self.render(seg, item, bound, prose))
            pos = self.span_end(seg, item)
        end = self.span_end(seg, node)
        out.append(self.raw(seg, pos, end))
        return "".join(out)

    def render_prose(self, seg, tok):
        sub = Segment(seg.text[tok.start : tok.end], seg.raw_at[tok.start : tok.end + 1], "prose")
        return self.render_segment(sub)

    def context(self, seg, tok):
        a = max(0, tok.start - 40)
        return seg.text[a : tok.end + 40].replace("\n", " ")

    def render_segment(self, seg):
        top, broken = read(seg)
        if broken:
            if seg.mode == "code":
                self.flag(seg, 0, "unterminated string", "-", seg.text[:80])
            return self.raw(seg, 0, len(seg.text))
        out, pos = [], 0
        for item in top:
            out.append(self.raw(seg, pos, item.start))
            if isinstance(item, Tok) and item.kind == "comment":
                out.append(self.render_prose(seg, item))
            else:
                out.append(self.render(seg, item, frozenset(), seg.mode == "prose"))
            pos = self.span_end(seg, item)
        out.append(self.raw(seg, pos, len(seg.text)))
        return "".join(out)

    def convert(self, path):
        self.file = path
        with open(path, encoding="utf-8") as f:
            self.src = f.read()
        m = re.search(r"\(namespace\s+([\w.\-]+)\)", self.src) if path.endswith(CODE_EXT) else None
        self.namespace = m.group(1) if m else None
        # A file that defines its own NAME (outside NAME's std module) keeps its calls: flagged.
        self.shadowed = set()
        for n in self.names:
            if REORDERS[n][0] == self.namespace:
                continue
            if re.search(r"\((?:def|spec)\s+" + re.escape(n) + r"[\s)]", self.src):
                self.shadowed.add(n)
                self.flags.append(("defines its own name", n, os.path.relpath(path, self.root), ""))
        segs = file_segments(path, self.src)
        pieces, pos = [], 0
        for seg in segs:
            a, b = seg.raw_at[0], seg.raw_at[-1]
            if path.endswith(".rs") and resolve(seg.text.strip()) in self.names:
                # e.g. a table of builtins and their types: the type beside it needs editing
                self.flag(seg, 0, "name literal", resolve(seg.text.strip()), seg.text)
            pieces.append(self.src[pos:a])
            pieces.append(self.render_segment(seg))
            pos = b
        pieces.append(self.src[pos:])
        return "".join(pieces)


# ------------------------------------------------------------------ owner rewrites (std modules)


def permute_arrow(ty, n, p):
    """`(-> A1 .. An R)` (optionally under `(forall (..) ...)`) with A1..An permuted."""
    seg = identity(ty, 0, "code")
    top, _ = read(seg)
    node = top[0]
    code = node.code()
    if code and isinstance(code[0], Tok) and code[0].text == "forall":
        inner = code[2]
        a, b = inner.start, inner.close.end
        return ty[:a] + permute_arrow(ty[a:b], n, p) + ty[b:]
    assert code[0].text == "->", ty
    args = code[1 : 1 + n]
    texts = [ty[c.start : (c.close.end if isinstance(c, Node) else c.end)] for c in args]
    out, pos = [], 0
    for k, c in enumerate(args):
        out.append(ty[pos : c.start])
        out.append(texts[p[k]])
        pos = c.close.end if isinstance(c, Node) else c.end
    out.append(ty[pos:])
    return "".join(out)


def owner_rewrite(src, namespace, names):
    """Permutes, for each NAME owned by `namespace`: (def NAME (fn (PARAMS) ..)), (def NAME : T
    ..), (spec NAME : T ..) and (requires LABEL (fn (PARAMS) ..)) inside that spec."""
    log = []
    for n in sorted(names):
        if REORDERS[n][0] != namespace:
            continue
        arity, p = len(REORDERS[n][1].split()), perm(n)
        seg = identity(src, 0, "code")
        top, _ = read(seg)
        edits = []
        for form in top:
            if not isinstance(form, Node):
                continue
            code = form.code()
            if len(code) < 2 or not isinstance(code[1], Tok) or code[1].text != n:
                continue
            if code[0].text not in ("def", "spec"):
                continue
            rest = code[2:]
            if len(rest) >= 2 and isinstance(rest[0], Tok) and rest[0].text == ":":
                t = rest[1]
                edits.append((t.start, t.close.end, permute_arrow(src[t.start : t.close.end], arity, p)))
                rest = rest[2:]
            fns = []
            if code[0].text == "def" and rest and isinstance(rest[0], Node):
                fns.append(rest[0])
            if code[0].text == "spec":
                for item in rest:
                    if isinstance(item, Node) and item.code() and item.code()[0].text == "requires":
                        fns.append(item.code()[2])
            for fn in fns:
                fc = fn.code()
                if fc and isinstance(fc[0], Tok) and fc[0].text == "fn" and isinstance(fc[1], Node):
                    ps = fc[1].code()
                    if len(ps) == arity:
                        new = [ps[p[k]].text for k in range(arity)]
                        edits.append((fc[1].start, fc[1].close.end, "(" + " ".join(new) + ")"))
            log.append((n, code[0].text))
        for a, b, t in sorted(edits, reverse=True):
            src = src[:a] + t + src[b:]
    return src, log


# ------------------------------------------------------------------ report and main


def report(run, write):
    lines = ["# arg-order conversion report (%s)" % ("applied" if write else "dry run"), ""]
    lines.append("names: " + " ".join(sorted(run.names)))
    lines.append("")
    rv = [r for r in run.rewrites if REORDERS[r[0]][4]]
    lines.append("## Review list: %d same-type and writer rewrites" % len(rv))
    lines.append("")
    for n, w, b, a, prose in rv:
        lines.append("- [ ] `%s` %s%s: `%s` → `%s`" % (n, w, " (prose)" if prose else "", one(b), one(a)))
    lines.append("")
    lines.append("## Flags: %d (hand-edit each)" % len(run.flags))
    lines.append("")
    for kind, n, w, t in sorted(run.flags):
        lines.append("- [ ] %s `%s` %s: `%s`" % (kind, n, w, one(t)))
    lines.append("")
    lines.append("## Owner rewrites (std definitions, specs)")
    lines.append("")
    for n, form, w in run.owner:
        lines.append("- `%s` %s at %s" % (n, form, w))
    lines.append("")
    pr = [r for r in run.rewrites if r[4]]
    lines.append("## Prose rewrites: %d (notes, comments, messages; check each reads right)" % len(pr))
    lines.append("")
    for n, w, b, a, _ in pr:
        lines.append("- [ ] `%s` %s: `%s` → `%s`" % (n, w, one(b), one(a)))
    lines.append("")
    by = {}
    for n, w, _, _, prose in run.rewrites:
        f = w.rsplit(":", 1)[0]
        by[f] = by.get(f, 0) + 1
    lines.append("## Rewrites: %d calls in %d files" % (len(run.rewrites), len(by)))
    lines.append("")
    for f in sorted(by):
        lines.append("- %s: %d" % (f, by[f]))
    return "\n".join(lines) + "\n"


def one(s):
    return re.sub(r"\s+", " ", s).replace("`", "'")[:200]


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--area", action="append", default=[], choices=AREAS)
    ap.add_argument("--names", default="")
    ap.add_argument("--all", action="store_true", help="every name (dry runs: Task 0's inventory)")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--report")
    ap.add_argument("--root", default=os.path.normpath(os.path.join(HERE, "..", "..")))
    ap.add_argument("--ledger", default=LEDGER)
    a = ap.parse_args(argv)
    names = {n for n, r in REORDERS.items() if r[3] in a.area or a.all}
    names |= {n for n in a.names.split(",") if n}
    unknown = [n for n in names if n not in REORDERS]
    if not names or unknown:
        sys.exit("no names given, or not in the table: %s" % unknown)
    done = set()
    if os.path.exists(a.ledger):
        done = set(open(a.ledger).read().split())
    again = sorted(names & done)
    if a.write and again:
        sys.exit("already applied (a second run would swap them back): %s" % " ".join(again))
    run = Run(names, a.root)
    changed = {}
    for path in scope(a.root):
        with open(path, encoding="utf-8") as f:
            old = f.read()
        if not any(re.search(r"[(\s.\"]" + re.escape(n) + r"[\s)\]\"]", old) for n in names):
            continue
        new = run.convert(path)
        if path.endswith(CODE_EXT) and run.namespace:
            new, log = owner_rewrite(new, run.namespace, names)
            for n, form in log:
                run.owner.append((n, form + " (params/types)", os.path.relpath(path, a.root)))
        if new != old:
            changed[path] = new
    text = report(run, a.write)
    if a.report:
        with open(a.report, "w") as f:
            f.write(text)
    else:
        sys.stdout.write(text)
    if a.write:
        for path, new in changed.items():
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
        with open(a.ledger, "a") as f:
            for n in sorted(names):
                f.write(n + "\n")
    sys.stderr.write("%d calls rewritten in %d files, %d flags, %d to review\n" % (
        len(run.rewrites), len(changed), len(run.flags),
        len([r for r in run.rewrites if REORDERS[r[0]][4]])))


if __name__ == "__main__":
    main(sys.argv[1:])
