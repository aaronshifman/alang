; std.string: String helpers. Indices are byte offsets, as in the builtins (string-length,
; string-char-at, substring); a "char" is a Unicode scalar value. Everything walks (chars s)
; (a char's UTF-8 width is (string-length (char->string c))), so no function hands
; string-char-at or substring an offset inside a char.
(namespace std.string)
(use std.list)
(use std.char)

; ---------------------------------------------------------------- models for the properties

(def internal.int-min -4611686018427387904)
(def internal.int-max 4611686018427387903)
; s without any c.
(def internal.without (fn (c s) (from-chars (filter (fn (d) (not (eq d c))) (chars s)))))
; c, or x when c is a space: a char trim keeps.
(def internal.solid (fn (c) (if (is-space c) #\x c)))
; Every char is-space accepts: space, tab, newline, return, VT (11), FF (12).
(def internal.spaces (fn () (from-chars (map int->char (Cons 32 (Cons 9 (Cons 10 (Cons 11 (Cons 12 (Cons 13 (Nil)))))))))))
; The byte offset of every char of s, then (string-length s).
(def internal.offsets (fn (s)
  (reverse (fold (fn (acc c) (match acc
                   ((Cons i _) (Cons (+ i (string-length (char->string c))) acc))
                   ((Nil) acc)))
                 (Cons 0 (Nil)) (chars s)))))
; How often c occurs in s.
(def internal.count (fn (c s) (length (filter (fn (d) (eq d c)) (chars s)))))
; x without its trailing \r chars (\r elsewhere stays): a line lines gives back unchanged.
(def internal.no-final-crs (fn (x) (from-chars
  (fold (fn (acc c) (match acc ((Nil) (if (eq c #\return) acc (Cons c acc))) ((Cons _ _) (Cons c acc))))
        (Nil) (reverse (chars x))))))
; Generated strings hold no spaces but ' ', and no \n or \r: these join generated parts with them.
(def internal.spaced (fn (xs) (join (internal.spaces) xs)))
; Model of split, as one fold over the chars: field is the current field's chars reversed; it
; ends as soon as it ends with sep (the earliest-ending occurrence is the leftmost one, as sep
; has a fixed length), and sep is dropped from it.
(def internal.split-model (fn (s sep)
  (let ((rsep (reverse (chars sep))))
    (match rsep
      ((Nil) (Cons s (Nil)))
      ((Cons _ _)
        (match (fold (fn (st c) (match st ((Pair fields field)
                       (let ((grown (Cons c field)))
                         (if (eq (take (length rsep) grown) rsep)
                             (Pair (Cons (from-chars (reverse (drop (length rsep) grown))) fields) (Nil))
                             (Pair fields grown))))))
                     (Pair (Nil) (Nil)) (chars s))
          ((Pair fields field) (reverse (Cons (from-chars (reverse field)) fields)))))))))
; Model of lines: the fields of (split "\n" s), except that a last field of "" (what follows a
; final \n, or all of s = "") is no line; each line then loses one trailing \r.
(def internal.lines-model (fn (s)
  (let ((without-final-empty (fn (rev) (match rev ((Cons "" before) before) (_ rev)))))
    (map (fn (l) (if (ends-with "\r" l) (substring 0 (- (string-length l) 1) l) l))
         (reverse (without-final-empty (reverse (split "\n" s))))))))
; Codes on both sides of each UTF-8 width boundary.
(def internal.edges (fn () (Cons 0 (Cons 127 (Cons 128 (Cons 2047 (Cons 2048 (Cons 65535 (Cons 65536 (Cons 1114111 (Nil)))))))))))

; ---------------------------------------------------------------- chars, from-chars

(spec from-chars : (-> (List Char) (! [] String))
  (prop nil (fn () (eq (from-chars (Nil)) "")))
  (prop cons (fn (c cs) (eq (from-chars (Cons c cs)) (string-append (char->string c) (from-chars cs)))))
  (prop example (fn () (eq (from-chars (Cons #\a (Cons #\é (Cons #\中 (Cons #\😀 (Nil)))))) "aé中😀"))))
(def from-chars : (-> (List Char) (! [] String)) (fn (cs) (match cs ((Nil) "") ((Cons c r) (string-append (char->string c) (from-chars r))))))

; The chars of s from byte offset i (a char boundary) on.
(spec internal.chars-from : (-> String Int (! [exn] (List Char)))
  (prop whole (fn (s) (eq (from-chars (internal.chars-from s 0)) s)))
  (prop suffix (fn (p s) (eq (from-chars (internal.chars-from (string-append p s) (string-length p))) s)))
  (prop end (fn (s) (eq (internal.chars-from s (string-length s)) (Nil)))))
; total: i rises by the width (>= 1) of the char at i on every call and the recursion stops
; once i >= (string-length s).
(def internal.chars-from (fn (s i) (if (>= i (string-length s)) (Nil)
  (let ((c (string-char-at i s))) (Cons c (internal.chars-from s (+ i (string-length (char->string c)))))))))
(assume-total internal.chars-from)

(spec chars : (-> String (! [exn] (List Char)))
  (prop from-chars (fn (s) (eq (from-chars (chars s)) s)))
  (prop of-from-chars (fn (cs) (eq (chars (from-chars cs)) cs)))
  (prop count (fn (s) (<= (length (chars s)) (string-length s))))
  (prop edges (fn () (let ((cs (map int->char (internal.edges)))) (eq (chars (from-chars cs)) cs))))
  (prop example (fn () (eq (chars "aé中😀") (Cons #\a (Cons #\é (Cons #\中 (Cons #\😀 (Nil)))))))))
(def chars : (-> String (! [exn] (List Char))) (fn (s) (internal.chars-from s 0)))

; ---------------------------------------------------------------- split, join, replace

; Whether xs starts with p. Stops at the first difference, so a mismatch usually costs one step.
(spec internal.prefix? : (forall (a) (-> (List a) (List a) (! [] Bool)))
  (prop is-take (fn (p xs) (eq (internal.prefix? p xs) (eq (take (length p) xs) p))))
  (prop of-append (fn (p ys) (internal.prefix? p (append p ys))))
  (prop examples (fn () (if (internal.prefix? (Nil) (Cons 1 (Nil)))
                            (if (internal.prefix? (Cons 1 (Nil)) (Nil)) false
                                (not (internal.prefix? (Cons 1 (Cons 2 (Nil))) (Cons 1 (Cons 3 (Nil))))))
                            false))))
(def internal.prefix? (fn (p xs) (match p ((Nil) true)
  ((Cons y q) (match xs ((Nil) false) ((Cons x r) (if (eq x y) (internal.prefix? q r) false)))))))

(spec join : (-> String (List String) (! [] String))
  (prop nil (fn (sep) (eq (join sep (Nil)) "")))
  (prop one (fn (p sep) (eq (join sep (Cons p (Nil))) p)))
  (prop cons (fn (p q ps sep) (eq (join sep (Cons p (Cons q ps)))
                                  (string-append p (string-append sep (join sep (Cons q ps)))))))
  (prop example (fn () (eq (join ", " (Cons "a" (Cons "" (Cons "b" (Nil))))) "a, , b"))))
; Model: the right fold join used to be.
(def internal.join-model (fn (sep parts) (match parts ((Nil) "")
  ((Cons p r) (match r ((Nil) p) ((Cons _ _) (string-append p (string-append sep (internal.join-model sep r)))))))))
; One level of a balanced join: (a b c d e) -> (a+sep+b c+sep+d e). Joined with sep, the
; result is what xs joined with sep is.
(spec internal.pairs : (-> String (List String) (! [] (List String)))
  (prop half (fn (sep xs) (let ((n (length xs)) (m (length (internal.pairs sep xs))))
    (if (eq (* 2 m) n) true (eq (- (* 2 m) 1) n)))))
  (prop joins-alike (fn (sep xs) (eq (internal.join-model sep (internal.pairs sep xs)) (internal.join-model sep xs))))
  (prop example (fn () (eq (internal.pairs "," (Cons "a" (Cons "b" (Cons "c" (Nil))))) (Cons "a,b" (Cons "c" (Nil)))))))
(def internal.pairs : (-> String (List String) (! [] (List String))) (fn (sep xs) (match xs ((Nil) (Nil))
  ((Cons a r) (match r ((Nil) xs) ((Cons b rest) (Cons (string-append a (string-append sep b)) (internal.pairs sep rest))))))))
; total: pairs maps a list of two or more strings to one of ceil(n/2) < n.
(def internal.concat : (-> String (List String) (! [div] String)) (fn (sep xs) (match xs ((Nil) "")
  ((Cons a r) (match r ((Nil) a) ((Cons _ _) (internal.concat sep (internal.pairs sep xs))))))))
(assume-total internal.concat)
; Pairwise, so each byte is copied about log2 (length parts) times, not once per later part;
; each boundary between parts gets its sep once, at one level.
(def join : (-> String (List String) (! [] String)) (fn (sep parts) (internal.concat sep parts)))
; join's work is in internal.concat and internal.pairs; the gate also mutates them under this
; law (LAW_TARGETS).
(law join-is-model (fn (sep parts) (eq (join sep parts) (internal.join-model sep parts))))

(spec split : (-> String String (! [exn] (List String)))
  (prop rejoins (fn (s sep) (eq (join sep (split sep s)) s)))
  (prop rejoins-planted (fn (a sep b) (let ((s (string-append a (string-append sep (string-append a b)))))
    (eq (join sep (split sep s)) s))))
  (prop fields (fn (c p ps) (let ((parts (map (fn (x) (internal.without c x)) (Cons p ps))))
    (eq (split (char->string c) (join (char->string c) parts)) parts))))
  (prop count (fn (a c b) (let ((s (string-append a (string-append (char->string c) b))))
    (eq (length (split (char->string c) s)) (+ 1 (internal.count c s))))))
  (prop absent (fn (s c) (eq (split (string-append s (char->string c)) s) (Cons s (Nil)))))
  (prop empty-sep (fn (s) (eq (split "" s) (Cons s (Nil)))))
  (prop examples (fn () (if (eq (split "," "a,b,,c") (Cons "a" (Cons "b" (Cons "" (Cons "c" (Nil))))))
                        (if (eq (split "," ",é,") (Cons "" (Cons "é" (Cons "" (Nil)))))
                        (if (eq (split "," "") (Cons "" (Nil)))
                        (if (eq (split "--" "a--b---c") (Cons "a" (Cons "b" (Cons "-c" (Nil)))))
                            (eq (split "aa" "aaa") (Cons "" (Cons "a" (Nil))))
                            false) false) false) false))))
; split's walk is internal.split-go; the gate also mutates it under this law (LAW_TARGETS).
(law split-is-model (fn (a sep b)
  (let ((s (string-append a (string-append sep (string-append a (string-append sep b))))))
    (if (eq (split sep s) (internal.split-model s sep))
        (if (eq (split "--" "é--λ---中") (Cons "é" (Cons "λ" (Cons "-中" (Nil)))))
            (if (eq (split "aa" "aaaa") (Cons "" (Cons "" (Cons "" (Nil)))))
                (eq (split "," ",a,,é,") (Cons "" (Cons "a" (Cons "" (Cons "é" (Cons "" (Nil)))))))
                false)
            false)
        false))))
; The fields of s from byte offset i on, where xs are s's chars from i, the current field
; starts at byte fstart, and sc (non-empty, sw bytes) is the separator. A match is tested at
; each char from fstart on, left to right, so the cuts are the leftmost non-overlapping
; occurrences (while i < fstart, i is inside the separator just cut). Fields are substrings
; between char boundaries: no char lists to rebuild.
(def internal.split-go : (-> String (List Char) Int Int Int (List Char) (! [exn] (List String))) (fn (s sc sw fstart i xs) (match xs
  ((Nil) (Cons (substring fstart i s) (Nil)))
  ((Cons c r) (let ((j (+ i (string-length (char->string c)))))
    (if (< i fstart)
        (internal.split-go s sc sw fstart j r)
        (if (internal.prefix? sc xs)
            (Cons (substring fstart i s) (internal.split-go s sc sw (+ i sw) j r))
            (internal.split-go s sc sw fstart j r))))))))
(def split : (-> String String (! [exn] (List String))) (fn (sep s) (let ((sc (chars sep)))
  (match sc
    ((Nil) (Cons s (Nil)))
    ((Cons _ _) (internal.split-go s sc (string-length sep) 0 0 (chars s)))))))

(spec replace : (-> String String String (! [exn] String))
  (prop is-split-join (fn (s old new) (eq (replace old new s) (join new (split old s)))))
  (prop planted (fn (a old b new) (let ((s (string-append a (string-append old b))))
    (eq (replace old new s) (join new (split old s))))))
  (prop empty-old (fn (s new) (eq (replace "" new s) s)))
  (prop examples (fn () (if (eq (replace "." "::" "a.b.c") "a::b::c")
                        (if (eq (replace "aa" "b" "aaa") "ba")
                            (eq (replace "é" "" "héhé") "hh")
                            false) false))))
; (split "" s) is (Cons s (Nil)), so old "" leaves s unchanged.
(def replace : (-> String String String (! [exn] String)) (fn (old new s) (join new (split old s))))

; ---------------------------------------------------------------- trim, prefixes, find

(spec trim : (-> String (! [exn] String))
  (prop idempotent (fn (xs) (let ((s (internal.spaced xs))) (eq (trim (trim s)) (trim s)))))
  (prop ends (fn (xs) (match (chars (trim (internal.spaced xs))) ((Nil) true)
    ((Cons c r) (if (is-space c) false (match (reverse r) ((Nil) true) ((Cons d _) (not (is-space d)))))))))
  (prop padded (fn (s) (eq (trim (string-append (internal.spaces) (string-append s (internal.spaces)))) (trim s))))
  (prop solid (fn (c s d) (let ((t (string-append (char->string (internal.solid c))
                                                  (string-append s (char->string (internal.solid d))))))
    (eq (trim t) t))))
  (prop examples (fn () (if (eq (trim " \t a b \r\n") "a b")
                            (if (eq (trim (internal.spaces)) "") (eq (trim "é") "é") false)
                            false))))
; strip drops the leading spaces and reverses; twice drops both ends and restores the order.
(def trim : (-> String (! [exn] String)) (fn (s)
  (let ((strip (fn (cs) (fold (fn (acc c) (match acc
                                ((Nil) (if (is-space c) acc (Cons c acc)))
                                ((Cons _ _) (Cons c acc))))
                              (Nil) cs))))
    (from-chars (strip (strip (chars s)))))))

(spec starts-with : (-> String String (! [exn] Bool))
  (prop prefix (fn (p s) (starts-with p (string-append p s))))
  (prop empty (fn (s) (starts-with "" s)))
  (prop longer (fn (s c) (not (starts-with (string-append s (char->string c)) s))))
  (prop differs (fn (c d s t) (if (eq c d) true
    (not (starts-with (string-append (char->string d) t) (string-append (char->string c) s))))))
  (prop examples (fn () (if (starts-with "hé" "héllo")
                            (if (starts-with "hè" "héllo") false (not (starts-with "lo" "hello")))
                            false))))
(def starts-with : (-> String String (! [exn] Bool)) (fn (prefix s) (internal.prefix? (chars prefix) (chars s))))

(spec ends-with : (-> String String (! [exn] Bool))
  (prop suffix (fn (s p) (ends-with p (string-append s p))))
  (prop empty (fn (s) (ends-with "" s)))
  (prop longer (fn (s c) (not (ends-with (string-append (char->string c) s) s))))
  (prop differs (fn (c d s t) (if (eq c d) true
    (not (ends-with (string-append t (char->string d)) (string-append s (char->string c)))))))
  (prop examples (fn () (if (ends-with "lo" "héllo")
                            (if (ends-with "hé" "héllo") false (not (ends-with "e" "hé")))
                            false))))
(def ends-with : (-> String String (! [exn] Bool)) (fn (suffix s) (internal.prefix? (reverse (chars suffix)) (reverse (chars s)))))

; Model: the first char boundary of s where the rest of s starts with the needle.
(def internal.find-model (fn (s n)
  (find (fn (i) (starts-with n (substring i (string-length s) s))) (internal.offsets s))))

(spec string-find : (-> String String (! [exn] (Option Int)))
  (prop model (fn (s n) (eq (string-find n s) (internal.find-model s n))))
  (prop planted (fn (a n b) (let ((s (string-append a (string-append n b))))
    (eq (string-find n s) (internal.find-model s n)))))
  (prop at (fn (a n b) (let ((s (string-append a (string-append n b))))
    (match (string-find n s)
      ((Some i) (if (<= i (string-length a)) (eq (substring i (+ i (string-length n)) s) n) false))
      ((None) false)))))
  (prop empty (fn (s) (eq (string-find "" s) (Some 0))))
  (prop examples (fn () (if (eq (string-find "l" "héllo") (Some 3))
                        (if (eq (string-find "ca" "abcabc") (Some 2))
                        (if (eq (string-find "abcd" "abc") (None))
                            (eq (string-find "X" "aXbX") (Some 1))
                            false) false) false))))
; The byte offset (off, plus the bytes of xs before it) of the first place in xs that starts
; with the non-empty nd; the walk stops at the first match.
(def internal.find-from : (-> (List Char) Int (List Char) (! [] (Option Int))) (fn (nd off xs) (match xs ((Nil) (None))
  ((Cons x r) (if (internal.prefix? nd xs)
                  (Some off)
                  (internal.find-from nd (+ off (string-length (char->string x))) r))))))
(def string-find : (-> String String (! [exn] (Option Int))) (fn (needle s) (let ((nd (chars needle)))
  (match nd
    ((Nil) (Some 0))
    ((Cons _ _) (internal.find-from nd 0 (chars s)))))))
; string-find's walk is in internal.find-from; the gate also mutates it under this law
; (LAW_TARGETS).
(law string-find-is-first-boundary (fn (a n b) (let ((s (string-append a (string-append n b))))
  (if (eq (string-find n s) (internal.find-model s n))
      (if (eq (string-find "X" "aéXbX") (Some 3))
          (if (eq (string-find "ba" "abab") (Some 1)) (eq (string-find "abc" "ab") (None)) false)
          false)
      false))))

; ---------------------------------------------------------------- lines, unlines

(spec unlines : (-> (List String) (! [] String))
  (prop nil (fn () (eq (unlines (Nil)) "")))
  (prop cons (fn (x xs) (eq (unlines (Cons x xs)) (string-append x (string-append "\n" (unlines xs))))))
  (prop example (fn () (eq (unlines (Cons "a" (Cons "" (Cons "b" (Nil))))) "a\n\nb\n"))))
(def unlines : (-> (List String) (! [] String)) (fn (xs) (match xs ((Nil) "") ((Cons x r) (string-append x (string-append "\n" (unlines r)))))))

(spec lines : (-> String (! [exn] (List String)))
  (prop of-unlines (fn (xss) (let ((ys (map (fn (xs) (internal.no-final-crs (join "\r" xs))) xss)))
    (eq (lines (unlines ys)) ys))))
  (prop count (fn (xs) (let ((s (join "\n" xs))) (eq (length (lines s))
    (+ (internal.count #\newline s) (if (eq s "") 0 (if (ends-with "\n" s) 0 1)))))))
  (prop crlf (fn (xs) (let ((ys (map (fn (x) (internal.without #\return (internal.without #\newline x))) xs)))
    (eq (lines (join "" (map (fn (y) (string-append y "\r\n")) ys))) ys))))
  (prop examples (fn () (if (eq (lines "a\r\nb") (Cons "a" (Cons "b" (Nil))))
                        (if (eq (lines "a\n") (Cons "a" (Nil)))
                        (if (eq (lines "") (Nil))
                        (if (eq (lines "\n") (Cons "" (Nil)))
                        (if (eq (lines "a\r") (Cons "a" (Nil)))
                        (if (eq (lines "\r") (Cons "" (Nil)))
                        (if (eq (lines "a\r\r\n") (Cons "a\r" (Nil)))
                            (eq (lines "a\n\nb\r\r\nc") (Cons "a" (Cons "" (Cons "b\r" (Cons "c" (Nil))))))
                            false) false) false) false) false) false) false))))
; lines's walk is internal.lines-go; the gate also mutates it under this law (LAW_TARGETS).
(law lines-is-model (fn (xss) (let ((s (join "\n" (map (fn (xs) (join "\r" xs)) xss))))
  (if (eq (lines s) (internal.lines-model s))
      (if (eq (lines "é\r\nλ\r\r\n\n中\r") (Cons "é" (Cons "λ\r" (Cons "" (Cons "中" (Nil))))))
          (eq (lines "\r\n\r") (Cons "" (Cons "" (Nil))))
          false)
      false))))
; The lines of s from byte offset i on (xs: s's chars from i); the current line starts at byte
; fstart, and cr says whether the char before i is \r. A line ends at \n and loses one \r
; before it (one byte, so the end stays a char boundary). At the end of s an unfinished line
; (fstart < i) is the last; a final \n, or s = "", leaves none, so it adds no empty line.
(def internal.lines-go : (-> String Int Int Bool (List Char) (! [exn] (List String))) (fn (s fstart i cr xs) (match xs
  ((Nil) (if (< fstart i) (Cons (substring fstart (if cr (- i 1) i) s) (Nil)) (Nil)))
  ((Cons c r) (let ((j (+ i (string-length (char->string c)))))
    (if (eq c #\newline)
        (Cons (substring fstart (if cr (- i 1) i) s) (internal.lines-go s j j false r))
        (internal.lines-go s fstart j (eq c #\return) r)))))))
(def lines : (-> String (! [exn] (List String))) (fn (s) (internal.lines-go s 0 0 false (chars s))))

; ---------------------------------------------------------------- numbers

(spec from-int : (-> Int (! [] String))
  (prop is-show (fn (n) (eq (from-int n) (show n))))
  (prop examples (fn () (if (eq (from-int 0) "0")
                        (if (eq (from-int -42) "-42")
                            (eq (from-int internal.int-min) "-4611686018427387904")
                            false) false))))
; Annotated: inferred, (show n) would take any type.
(def from-int : (-> Int String) (fn (n) (show n)))

; n folded onto 0.. (n < 0 maps to -1 - n), so it never overflows when negated.
(def internal.natural (fn (n) (if (< n 0) (- -1 n) n)))

(spec to-int : (-> String (! [exn] (Option Int)))
  (prop from-int (fn (n) (eq (to-int (from-int n)) (Some n))))
  (prop zeros (fn (n) (let ((k (internal.natural n)))
    (if (eq (to-int (string-append "00" (from-int k))) (Some k))
        (eq (to-int (string-append "-00" (from-int k))) (Some (- 0 k)))
        false))))
  (prop non-digit (fn (n c) (if (is-digit c) true
    (eq (to-int (string-append (from-int n) (char->string c))) (None)))))
  (prop rejects (fn () (all (fn (s) (eq (to-int s) (None)))
    (Cons "" (Cons "-" (Cons "1a" (Cons "+1" (Cons " 1" (Cons "1 " (Cons "--1" (Cons "1-" (Cons "١"
    (Cons (string-append (from-int internal.int-max) "0")
    (Cons "4611686018427387904" (Cons "-4611686018427387905" (Cons "-4611686018427387910"
    (Cons "-4611686018427387909" (Cons "46116860184273879030" (Nil)))))))))))))))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s n) (eq (to-int s) (Some n)))))
    (Cons (Pair "0" 0) (Cons (Pair "-0" 0) (Cons (Pair "42" 42) (Cons (Pair "-17" -17)
    (Cons (Pair "4611686018427387903" internal.int-max) (Cons (Pair "-4611686018427387904" internal.int-min)
    (Cons (Pair "-4611686018427387900" -4611686018427387900) (Cons (Pair "461168601842738790" 461168601842738790)
    (Nil)))))))))))))
; Accumulates the negated value (INT_MIN has no positive counterpart), refusing a digit that
; would take it below INT_MIN.
(def to-int : (-> String (! [exn] (Option Int))) (fn (s)
  (match (match (chars s) ((Cons #\- ds) (Pair true ds)) (cs (Pair false cs)))
    ((Pair neg ds) (match ds ((Nil) (None))
      ((Cons _ _)
        (match (fold (fn (acc c) (match acc
                       ((None) (None))
                       ((Some a) (if (is-digit c)
                         (if (< a -461168601842738790) (None)
                           (let ((t (* a 10)) (d (- (char->int c) 48)))
                             (if (< t (+ internal.int-min d)) (None) (Some (- t d)))))
                         (None)))))
                     (Some 0) ds)
          ((None) (None))
          ((Some a) (if neg (Some a) (if (eq a internal.int-min) (None) (Some (- 0 a))))))))))))

; ---------------------------------------------------------------- repeat, pad-left

(spec repeat : (-> Int String (! [] String))
  (prop length (fn (s xs) (eq (string-length (repeat (length xs) s)) (* (length xs) (string-length s)))))
  (prop step (fn (s xs) (eq (repeat (+ 1 (length xs)) s) (string-append s (repeat (length xs) s)))))
  (prop non-positive (fn (s n) (eq (repeat (if (> n 0) (- 0 n) n) s) "")))
  (prop example (fn () (eq (repeat 3 "ab") "ababab"))))
; Joined rather than appended one by one: every copy is the same, so an append order would be
; arbitrary (and a mutant swapping it equivalent).
(def repeat : (-> Int String (! [] String)) (fn (n s) (join "" (map (fn (_) s) (range 0 n)))))

(spec pad-left : (-> Int Char String (! [exn] String))
  (prop count (fn (s xs c) (let ((w (length xs)) (n (length (chars s))))
    (eq (length (chars (pad-left w c s))) (if (< n w) w n)))))
  (prop suffix (fn (s xs c) (ends-with s (pad-left (length xs) c s))))
  (prop fill (fn (s xs c) (let ((p (chars (pad-left (length xs) c s))))
    (all (fn (d) (eq d c)) (take (- (length p) (length (chars s))) p)))))
  (prop wide-enough (fn (s n c) (if (<= n (length (chars s))) (eq (pad-left n c s) s) true)))
  (prop examples (fn () (if (eq (pad-left 3 #\0 "7") "007")
                        (if (eq (pad-left 3 #\· "é") "··é")
                            (eq (pad-left 2 #\0 "abc") "abc")
                            false) false))))
; (range n width) has width - n elements when n < width, none otherwise, and cannot overflow.
(def pad-left : (-> Int Char String (! [exn] String)) (fn (width c s)
  (string-append (from-chars (map (fn (_) c) (range (length (chars s)) width))) s)))

; ---------------------------------------------------------------- extras: contains, pad-right, words, trim-start, trim-end

(spec contains : (-> String String (! [exn] Bool))
  (prop inside (fn (a n b) (contains n (string-append a (string-append n b)))))
  (prop longer (fn (s c) (not (contains (string-append s (char->string c)) s))))
  (prop examples (fn () (if (contains "ll" "héllo") (if (contains "" "abc") (not (contains "abd" "abc")) false) false))))
(def contains : (-> String String (! [exn] Bool)) (fn (needle s) (match (string-find needle s) ((Some _) true) ((None) false))))

(spec pad-right : (-> Int Char String (! [exn] String))
  (prop count (fn (s xs c) (let ((w (length xs)) (n (length (chars s))))
    (eq (length (chars (pad-right w c s))) (if (< n w) w n)))))
  (prop prefix (fn (s xs c) (starts-with s (pad-right (length xs) c s))))
  (prop fill (fn (s xs c) (all (fn (d) (eq d c)) (drop (length (chars s)) (chars (pad-right (length xs) c s))))))
  (prop wide-enough (fn (s n c) (if (<= n (length (chars s))) (eq (pad-right n c s) s) true)))
  (prop examples (fn () (if (eq (pad-right 4 #\. "ab") "ab..")
                        (if (eq (pad-right 3 #\. "é") "é..")
                            (eq (pad-right 2 #\. "abc") "abc")
                            false) false))))
; (range n width) has width - n elements when n < width, none otherwise, and cannot overflow.
(def pad-right : (-> Int Char String (! [exn] String)) (fn (width c s)
  (string-append s (from-chars (map (fn (_) c) (range (length (chars s)) width))))))

; s with every is-space char made a plain space: a model for words.
(def internal.spaces-to-space (fn (s) (from-chars (map (fn (c) (if (is-space c) #\space c)) (chars s)))))

(spec words : (-> String (! [exn] (List String)))
  (prop model (fn (s) (eq (words s) (filter (fn (w) (not (eq w ""))) (split " " (internal.spaces-to-space s))))))
  (prop rejoin (fn (xs) (let ((ws (filter (fn (w) (not (eq w ""))) (map (fn (x) (internal.without #\space x)) xs))))
    (eq (words (internal.spaced ws)) ws))))
  (prop example (fn () (eq (words "  a\tb\n\nc ") (Cons "a" (Cons "b" (Cons "c" (Nil))))))))
; One fold over the chars: cur is the current word's chars reversed, done the words so far
; reversed; a space ends a non-empty word.
(def words : (-> String (! [exn] (List String))) (fn (s)
  (let ((flush (fn (cur done) (match cur ((Nil) done) ((Cons _ _) (Cons (from-chars (reverse cur)) done))))))
    (match (fold (fn (st c) (match st ((Pair done cur)
                   (if (is-space c) (Pair (flush cur done) (Nil)) (Pair done (Cons c cur))))))
                 (Pair (Nil) (Nil)) (chars s))
      ((Pair done cur) (reverse (flush cur done)))))))

; cs without its leading is-space chars.
(def internal.drop-spaces : (-> (List Char) (! [] (List Char))) (fn (cs) (match cs ((Nil) cs)
  ((Cons c r) (if (is-space c) (internal.drop-spaces r) cs)))))

(spec trim-start : (-> String (! [exn] String))
  (prop with-end-is-trim (fn (s) (eq (trim-start (trim-end s)) (trim s))))
  (prop suffix (fn (s) (ends-with (trim-start s) s)))
  (prop no-leading-space (fn (s) (match (chars (trim-start s)) ((Nil) true) ((Cons c _) (not (is-space c))))))
  (prop keeps-the-end (fn (s) (if (eq (trim s) "") true
    (eq (trim-start (string-append s (internal.spaces))) (string-append (trim-start s) (internal.spaces))))))
  (prop example (fn () (eq (trim-start " \ta b ") "a b "))))
(def trim-start : (-> String (! [exn] String)) (fn (s) (from-chars (internal.drop-spaces (chars s)))))

(spec trim-end : (-> String (! [exn] String))
  (prop with-start-is-trim (fn (s) (eq (trim-end (trim-start s)) (trim s))))
  (prop prefix (fn (s) (starts-with (trim-end s) s)))
  (prop no-trailing-space (fn (s) (match (reverse (chars (trim-end s))) ((Nil) true) ((Cons c _) (not (is-space c))))))
  (prop keeps-the-start (fn (s) (if (eq (trim s) "") true
    (eq (trim-end (string-append (internal.spaces) s)) (string-append (internal.spaces) (trim-end s))))))
  (prop example (fn () (eq (trim-end " a b \n") " a b"))))
(def trim-end : (-> String (! [exn] String)) (fn (s) (from-chars (reverse (internal.drop-spaces (reverse (chars s)))))))
; trim-start's and trim-end's walk is internal.drop-spaces; the gate also mutates it under this
; law (LAW_TARGETS), as trim-start and trim-end themselves have nothing to mutate (NO_MUTANTS).
; t starts and ends with a char trim keeps.
(law trims-drop-only-spaces (fn (a s b) (let ((t (string-append (char->string (internal.solid a))
                                                 (string-append s (char->string (internal.solid b))))))
  (if (eq (trim-start (string-append (internal.spaces) t)) t)
      (if (eq (trim-end (string-append t (internal.spaces))) t)
          (if (eq (trim-start t) t) (eq (trim-end t) t) false)
          false)
      false))))
