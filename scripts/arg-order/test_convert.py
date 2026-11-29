"""Tests for convert.py: /usr/bin/python3 -m unittest discover -s scripts/arg-order"""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import convert  # noqa: E402


def run_on(files, names, write=True, extra=()):
    """Runs convert.py over a temporary repo holding `files`; returns (files after, report)."""
    root = tempfile.mkdtemp()
    try:
        for rel, text in files.items():
            p = os.path.join(root, rel)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, "w") as f:
                f.write(text)
        ledger = os.path.join(root, "applied.txt")
        report = os.path.join(root, "report.md")
        cmd = [sys.executable, os.path.join(HERE, "convert.py"), "--names", ",".join(names),
               "--root", root, "--ledger", ledger, "--report", report] + list(extra)
        if write:
            cmd.append("--write")
        r = subprocess.run(cmd, capture_output=True, text=True)
        out = {}
        for rel in files:
            with open(os.path.join(root, rel)) as f:
                out[rel] = f.read()
        rep = r.stderr
        if os.path.exists(report):
            with open(report) as f:
                rep = f.read()
        return out, rep, r
    finally:
        shutil.rmtree(root)


AL = "crates/x/tests/corpus/t.alang"
RS = "crates/x/tests/t.rs"
NOTES = "crates/alang-mcp/std-src/net.notes"


class Calls(unittest.TestCase):
    def test_a_call_takes_its_subject_last(self):
        out, _, _ = run_on({AL: "(def f (fn (xs) (take xs 2)))\n"}, ["take"])
        self.assertEqual(out[AL], "(def f (fn (xs) (take 2 xs)))\n")

    def test_nested_calls_and_layout(self):
        src = "(def f (fn (xs)\n  (take (drop xs 1)\n        2)))\n"
        out, _, _ = run_on({AL: src}, ["take", "drop"])
        self.assertEqual(out[AL], "(def f (fn (xs)\n  (take 2\n        (drop 1 xs))))\n")

    def test_qualified_names_and_three_arguments(self):
        out, _, _ = run_on({AL: "(std.map.map-put m k v)\n(substring s 0 2)\n"}, ["map-put", "substring"])
        self.assertEqual(out[AL], "(std.map.map-put k v m)\n(substring 0 2 s)\n")

    def test_a_local_binding_shadows(self):
        src = "(def f (fn (split xs) (if split (take xs 1) xs)))\n(def g (fn (b) (let ((split 1)) (split b))))\n"
        out, rep, _ = run_on({AL: src}, ["split", "take"])
        self.assertEqual(out[AL], src.replace("(take xs 1)", "(take 1 xs)"))
        self.assertNotIn("value use `split`", rep)

    def test_match_pattern_variables_shadow(self):
        src = "(match p ((Pair take n) (take n)))\n"
        out, _, _ = run_on({AL: src}, ["take"])
        self.assertEqual(out[AL], src)

    def test_value_use_and_partial_application_are_flagged_not_rewritten(self):
        src = "(def f (fn (m ks) (fold map-remove m ks)))\n(def g (take xs))\n"
        out, rep, _ = run_on({AL: src}, ["map-remove", "take"])
        self.assertEqual(out[AL], src)
        self.assertIn("value use `map-remove`", rep)
        self.assertIn("partial application `take`", rep)

    def test_a_file_that_defines_its_own_name_is_left_alone(self):
        src = "(def take (fn (n xs) xs))\n(def f (take 1 xs))\n"
        out, rep, _ = run_on({AL: src}, ["take"])
        self.assertEqual(out[AL], src)
        self.assertIn("defines its own name `take`", rep)

    def test_let_is_sequential_a_binding_shadows_later_bindings(self):
        src = "(let ((take (fn (a b) a)) (y (take 1 2))) y)\n(let ((y (take xs 1)) (take 3)) y)\n"
        out, _, _ = run_on({AL: src}, ["take"])
        self.assertEqual(out[AL], src.replace("(take xs 1)", "(take 1 xs)"))

    def test_every_skipped_site_in_a_file_that_defines_its_own_name_is_flagged(self):
        src = "(def take (fn (n xs) xs))\n(def f (take 1 xs))\n\n(def g (take 2 ys))\n"
        out, rep, _ = run_on({AL: src}, ["take"])
        self.assertEqual(out[AL], src)
        self.assertIn("- [ ] defines its own name `take` %s: " % AL, rep)
        self.assertIn("skipped: file defines its own take `take` %s:2" % AL, rep)
        self.assertIn("skipped: file defines its own take `take` %s:4" % AL, rep)

    def test_an_unclosed_call_in_prose_is_flagged_not_rewritten(self):
        src = "See (take xs\n2) for the prefix.\n"
        out, rep, _ = run_on({NOTES: src}, ["take"])
        self.assertEqual(out[NOTES], src)
        self.assertIn("unclosed call (prose) `take` %s:1" % NOTES, rep)

    def test_an_unclosed_call_in_a_comment_is_flagged(self):
        out, rep, _ = run_on({AL: "; (take xs\n;  2) is the prefix\n(take ys 1)\n"}, ["take"])
        self.assertIn("unclosed call (prose) `take` %s:1" % AL, rep)

    def test_comments_are_rewritten_as_prose(self):
        out, _, _ = run_on({AL: "; (take xs n) is the first n\n(take ys 1)\n"}, ["take"])
        self.assertEqual(out[AL], "; (take n xs) is the first n\n(take 1 ys)\n")


class Rust(unittest.TestCase):
    def test_escaped_strings_and_placeholders(self):
        src = 'let a = "(split s \\",\\")";\nlet b = format!("(write-file {p:?} \\"x\\")");\n'
        out, rep, _ = run_on({RS: src}, ["split", "write-file"])
        self.assertEqual(out[RS], 'let a = "(split \\",\\" s)";\nlet b = format!("(write-file \\"x\\" {p:?})");\n')
        self.assertIn("Review list: 2", rep)

    def test_raw_strings_and_continuations(self):
        src = 'let a = r#"(def m (fn () (send ch 1)))"#;\nlet b = "(def m (fn () \\\n    (send ch 2)))";\n'
        out, _, _ = run_on({RS: src}, ["send"])
        self.assertEqual(out[RS], src.replace("(send ch 1)", "(send 1 ch)").replace("(send ch 2)", "(send 2 ch)"))

    def test_an_unclosed_call_in_a_code_string_is_flagged(self):
        src = 'assert!(out.contains("(def f (fn () (spawn s"));\n'
        out, rep, _ = run_on({RS: src}, ["spawn"])
        self.assertEqual(out[RS], src)
        self.assertIn("unclosed call `spawn`", rep)

    def test_messages_are_prose(self):
        src = 'let m = "use update to replace it";\nlet n = "(take xs n)";\n'
        out, rep, _ = run_on({RS: src}, ["replace", "take"])
        self.assertEqual(out[RS], 'let m = "use update to replace it";\nlet n = "(take n xs)";\n')
        self.assertNotIn("value use", rep)

    def test_a_name_literal_is_flagged(self):
        _, rep, _ = run_on({RS: 'let t = [("tcp-read", "(-> Conn Int ...)")];\n'}, ["tcp-read"])
        self.assertIn("name literal `tcp-read`", rep)


class Std(unittest.TestCase):
    def test_the_owner_permutes_parameters_and_types(self):
        src = ("(namespace std.list)\n"
               "(spec take : (forall (a) (-> (List a) Int (! [] (List a))))\n"
               "  (prop ex (fn (xs n) (eq (take xs n) xs))))\n"
               "(def take (fn (xs n) (match xs ((Nil) (Nil)) ((Cons x r) (take r (- n 1))))))\n")
        f = "crates/alang-mcp/std-src/list.al"
        out, _, _ = run_on({f: src}, ["take"])
        self.assertEqual(out[f], (
            "(namespace std.list)\n"
            "(spec take : (forall (a) (-> Int (List a) (! [] (List a))))\n"
            "  (prop ex (fn (xs n) (eq (take n xs) xs))))\n"
            "(def take (fn (n xs) (match xs ((Nil) (Nil)) ((Cons x r) (take (- n 1) r)))))\n"))

    def test_notes_rewrite_exact_calls_only(self):
        src = "(take-exact b n) is a pair; (spawn it in a scope) is English.\n"
        out, _, _ = run_on({NOTES: src}, ["take-exact", "spawn"])
        self.assertEqual(out[NOTES], "(take-exact n b) is a pair; (spawn it in a scope) is English.\n")

    def test_generated_std_and_target_are_out_of_scope(self):
        gen = "crates/alang-mcp/std/terms/list/take.al"
        out, _, _ = run_on({gen: "(take xs 1)\n"}, ["take"])
        self.assertEqual(out[gen], "(take xs 1)\n")


class Ledger(unittest.TestCase):
    def test_a_second_write_is_refused(self):
        root = tempfile.mkdtemp()
        try:
            p = os.path.join(root, AL)
            os.makedirs(os.path.dirname(p))
            with open(p, "w") as f:
                f.write("(take xs 1)\n")
            cmd = [sys.executable, os.path.join(HERE, "convert.py"), "--names", "take", "--root",
                   root, "--ledger", os.path.join(root, "applied.txt"), "--write"]
            self.assertEqual(subprocess.run(cmd, capture_output=True).returncode, 0)
            r = subprocess.run(cmd, capture_output=True, text=True)
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("already applied", r.stderr)
            with open(p) as f:
                self.assertEqual(f.read(), "(take 1 xs)\n")
        finally:
            shutil.rmtree(root)


class Table(unittest.TestCase):
    def test_every_row_is_a_permutation(self):
        for n, (mod, old, new, area, review) in convert.REORDERS.items():
            self.assertEqual(sorted(old.split()), sorted(new.split()), n)
            self.assertNotEqual(old, new, n)
            self.assertIn(review, ("", "same-type", "writer"), n)


if __name__ == "__main__":
    unittest.main()
