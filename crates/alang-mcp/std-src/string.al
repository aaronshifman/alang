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
; Codes on both sides of each UTF-8 width boundary.
(def internal.edges (fn () (Cons 0 (Cons 127 (Cons 128 (Cons 2047 (Cons 2048 (Cons 65535 (Cons 65536 (Cons 1114111 (Nil)))))))))))

; ---------------------------------------------------------------- chars, from-chars

(spec from-chars : (-> (List Char) (! [] String))
  (prop nil (fn () (eq (from-chars (Nil)) "")))
  (prop cons (fn (c cs) (eq (from-chars (Cons c cs)) (string-append (char->string c) (from-chars cs)))))
  (prop example (fn () (eq (from-chars (Cons #\a (Cons #\é (Cons #\中 (Cons #\😀 (Nil)))))) "aé中😀"))))
(def from-chars (fn (cs) (match cs ((Nil) "") ((Cons c r) (string-append (char->string c) (from-chars r))))))

; The chars of s from byte offset i (a char boundary) on.
(spec internal.chars-from : (-> String Int (! [exn] (List Char)))
  (prop whole (fn (s) (eq (from-chars (internal.chars-from s 0)) s)))
  (prop suffix (fn (p s) (eq (from-chars (internal.chars-from (string-append p s) (string-length p))) s)))
  (prop end (fn (s) (eq (internal.chars-from s (string-length s)) (Nil)))))
; total: i rises by the width (>= 1) of the char at i on every call and the recursion stops
; once i >= (string-length s).
(def internal.chars-from (fn (s i) (if (>= i (string-length s)) (Nil)
  (let ((c (string-char-at s i))) (Cons c (internal.chars-from s (+ i (string-length (char->string c)))))))))
(assume-total internal.chars-from)

(spec chars : (-> String (! [exn] (List Char)))
  (prop from-chars (fn (s) (eq (from-chars (chars s)) s)))
  (prop of-from-chars (fn (cs) (eq (chars (from-chars cs)) cs)))
  (prop count (fn (s) (<= (length (chars s)) (string-length s))))
  (prop edges (fn () (let ((cs (map int->char (internal.edges)))) (eq (chars (from-chars cs)) cs))))
  (prop example (fn () (eq (chars "aé中😀") (Cons #\a (Cons #\é (Cons #\中 (Cons #\😀 (Nil)))))))))
(def chars (fn (s) (internal.chars-from s 0)))

; ---------------------------------------------------------------- split, join, replace

(spec join : (-> (List String) String (! [] String))
  (prop nil (fn (sep) (eq (join (Nil) sep) "")))
  (prop one (fn (p sep) (eq (join (Cons p (Nil)) sep) p)))
  (prop cons (fn (p q ps sep) (eq (join (Cons p (Cons q ps)) sep)
                                  (string-append p (string-append sep (join (Cons q ps) sep))))))
  (prop example (fn () (eq (join (Cons "a" (Cons "" (Cons "b" (Nil)))) ", ") "a, , b"))))
(def join (fn (parts sep) (match parts ((Nil) "")
  ((Cons p r) (match r ((Nil) p) ((Cons _ _) (string-append p (string-append sep (join r sep)))))))))

(spec split : (-> String String (! [exn] (List String)))
  (prop rejoins (fn (s sep) (eq (join (split s sep) sep) s)))
  (prop rejoins-planted (fn (a sep b) (let ((s (string-append a (string-append sep (string-append a b)))))
    (eq (join (split s sep) sep) s))))
  (prop fields (fn (c p ps) (let ((parts (map (fn (x) (internal.without c x)) (Cons p ps))))
    (eq (split (join parts (char->string c)) (char->string c)) parts))))
  (prop count (fn (a c b) (let ((s (string-append a (string-append (char->string c) b))))
    (eq (length (split s (char->string c))) (+ 1 (internal.count c s))))))
  (prop absent (fn (s c) (eq (split s (string-append s (char->string c))) (Cons s (Nil)))))
  (prop empty-sep (fn (s) (eq (split s "") (Cons s (Nil)))))
  (prop examples (fn () (if (eq (split "a,b,,c" ",") (Cons "a" (Cons "b" (Cons "" (Cons "c" (Nil))))))
                        (if (eq (split ",é," ",") (Cons "" (Cons "é" (Cons "" (Nil)))))
                        (if (eq (split "" ",") (Cons "" (Nil)))
                        (if (eq (split "a--b---c" "--") (Cons "a" (Cons "b" (Cons "-c" (Nil)))))
                            (eq (split "aaa" "aa") (Cons "" (Cons "a" (Nil))))
                            false) false) false) false))))
; One left-to-right pass: cur is the current field's chars reversed; a field ends as soon as
; it ends with sep (the earliest-ending occurrence is the leftmost one, as sep has a fixed
; length), and sep is dropped from it.
(def split (fn (s sep)
  (if (eq sep "") (Cons s (Nil))
    (let ((rsep (reverse (chars sep))) (m (length (chars sep))))
      (match (fold (fn (st c) (match st ((Pair fields cur)
                     (let ((cur (Cons c cur)))
                       (if (eq (take cur m) rsep)
                           (Pair (Cons (from-chars (reverse (drop cur m))) fields) (Nil))
                           (Pair fields cur))))))
                   (Pair (Nil) (Nil)) (chars s))
        ((Pair fields cur) (reverse (Cons (from-chars (reverse cur)) fields))))))))

(spec replace : (-> String String String (! [exn] String))
  (prop is-split-join (fn (s old new) (eq (replace s old new) (join (split s old) new))))
  (prop planted (fn (a old b new) (let ((s (string-append a (string-append old b))))
    (eq (replace s old new) (join (split s old) new)))))
  (prop empty-old (fn (s new) (eq (replace s "" new) s)))
  (prop examples (fn () (if (eq (replace "a.b.c" "." "::") "a::b::c")
                        (if (eq (replace "aaa" "aa" "b") "ba")
                            (eq (replace "héhé" "é" "") "hh")
                            false) false))))
; (split s "") is (Cons s (Nil)), so old "" leaves s unchanged.
(def replace (fn (s old new) (join (split s old) new)))

; ---------------------------------------------------------------- trim, prefixes, find

(spec trim : (-> String (! [exn] String))
  (prop idempotent (fn (s) (eq (trim (trim s)) (trim s))))
  (prop ends (fn (s) (match (chars (trim s)) ((Nil) true)
    ((Cons c r) (if (is-space c) false (match (reverse r) ((Nil) true) ((Cons d _) (not (is-space d)))))))))
  (prop padded (fn (s) (eq (trim (string-append (internal.spaces) (string-append s (internal.spaces)))) (trim s))))
  (prop solid (fn (c s d) (let ((t (string-append (char->string (internal.solid c))
                                                  (string-append s (char->string (internal.solid d))))))
    (eq (trim t) t))))
  (prop examples (fn () (if (eq (trim " \t a b \r\n") "a b")
                            (if (eq (trim (internal.spaces)) "") (eq (trim "é") "é") false)
                            false))))
; strip drops the leading spaces and reverses; twice drops both ends and restores the order.
(def trim (fn (s)
  (let ((strip (fn (cs) (fold (fn (acc c) (match acc
                                ((Nil) (if (is-space c) acc (Cons c acc)))
                                ((Cons _ _) (Cons c acc))))
                              (Nil) cs))))
    (from-chars (strip (strip (chars s)))))))

(spec starts-with : (-> String String (! [exn] Bool))
  (prop prefix (fn (p s) (starts-with (string-append p s) p)))
  (prop empty (fn (s) (starts-with s "")))
  (prop longer (fn (s c) (not (starts-with s (string-append s (char->string c))))))
  (prop differs (fn (c d s t) (if (eq c d) true
    (not (starts-with (string-append (char->string c) s) (string-append (char->string d) t))))))
  (prop examples (fn () (if (starts-with "héllo" "hé")
                            (if (starts-with "héllo" "hè") false (not (starts-with "hello" "lo")))
                            false))))
(def starts-with (fn (s prefix) (let ((p (chars prefix))) (eq (take (chars s) (length p)) p))))

(spec ends-with : (-> String String (! [exn] Bool))
  (prop suffix (fn (s p) (ends-with (string-append s p) p)))
  (prop empty (fn (s) (ends-with s "")))
  (prop longer (fn (s c) (not (ends-with s (string-append (char->string c) s)))))
  (prop differs (fn (c d s t) (if (eq c d) true
    (not (ends-with (string-append s (char->string c)) (string-append t (char->string d)))))))
  (prop examples (fn () (if (ends-with "héllo" "lo")
                            (if (ends-with "héllo" "hé") false (not (ends-with "hé" "e")))
                            false))))
(def ends-with (fn (s suffix) (let ((p (reverse (chars suffix))))
  (eq (take (reverse (chars s)) (length p)) p))))

; Model: the first char boundary of s where the rest of s starts with the needle.
(def internal.find-model (fn (s n)
  (find (fn (i) (starts-with (substring s i (string-length s)) n)) (internal.offsets s))))

(spec string-find : (-> String String (! [exn] (Option Int)))
  (prop model (fn (s n) (eq (string-find s n) (internal.find-model s n))))
  (prop planted (fn (a n b) (let ((s (string-append a (string-append n b))))
    (eq (string-find s n) (internal.find-model s n)))))
  (prop at (fn (a n b) (let ((s (string-append a (string-append n b))))
    (match (string-find s n)
      ((Some i) (if (<= i (string-length a)) (eq (substring s i (+ i (string-length n))) n) false))
      ((None) false)))))
  (prop empty (fn (s) (eq (string-find s "") (Some 0))))
  (prop examples (fn () (if (eq (string-find "héllo" "l") (Some 3))
                        (if (eq (string-find "abcabc" "ca") (Some 2))
                        (if (eq (string-find "abc" "abcd") (None))
                            (eq (string-find "aXbX" "X") (Some 1))
                            false) false) false))))
; The first field of (split s needle) ends where the first occurrence starts; one field means
; there is none. (split s "") is one field, so "" is handled first.
(def string-find (fn (s needle) (if (eq needle "") (Some 0)
  (match (split s needle)
    ((Cons f (Cons _ _)) (Some (string-length f)))
    ((Cons _ (Nil)) (None))
    ((Nil) (None))))))

; ---------------------------------------------------------------- lines, unlines

(spec unlines : (-> (List String) (! [] String))
  (prop nil (fn () (eq (unlines (Nil)) "")))
  (prop cons (fn (x xs) (eq (unlines (Cons x xs)) (string-append x (string-append "\n" (unlines xs))))))
  (prop example (fn () (eq (unlines (Cons "a" (Cons "" (Cons "b" (Nil))))) "a\n\nb\n"))))
(def unlines (fn (xs) (match xs ((Nil) "") ((Cons x r) (string-append x (string-append "\n" (unlines r)))))))

(spec lines : (-> String (! [exn] (List String)))
  (prop of-unlines (fn (xs) (let ((ys (map (fn (x) (internal.without #\return (internal.without #\newline x))) xs)))
    (eq (lines (unlines ys)) ys))))
  (prop count (fn (s) (eq (length (lines s))
    (+ (internal.count #\newline s) (if (eq s "") 0 (if (ends-with s "\n") 0 1))))))
  (prop crlf (fn (xs) (let ((ys (map (fn (x) (internal.without #\return (internal.without #\newline x))) xs)))
    (eq (lines (join (map (fn (y) (string-append y "\r\n")) ys) "")) ys))))
  (prop examples (fn () (if (eq (lines "a\r\nb") (Cons "a" (Cons "b" (Nil))))
                        (if (eq (lines "a\n") (Cons "a" (Nil)))
                        (if (eq (lines "") (Nil))
                        (if (eq (lines "\n") (Cons "" (Nil)))
                        (if (eq (lines "a\r") (Cons "a" (Nil)))
                            (eq (lines "a\n\nb\r\r\nc") (Cons "a" (Cons "" (Cons "b\r" (Cons "c" (Nil))))))
                            false) false) false) false) false))))
; split on \n; a last field of "" (s is "" or ends with \n) is no line; each line loses one
; trailing \r (one byte, so the substring ends on a char boundary).
(def lines (fn (s)
  (map (fn (l) (if (ends-with l "\r") (substring l 0 (- (string-length l) 1)) l))
       (reverse (match (reverse (split s "\n"))
                  ((Cons last r) (if (eq last "") r (Cons last r)))
                  ((Nil) (Nil)))))))

; ---------------------------------------------------------------- numbers

(spec from-int : (-> Int (! [] String))
  (prop is-show (fn (n) (eq (from-int n) (show n))))
  (prop examples (fn () (if (eq (from-int 0) "0")
                        (if (eq (from-int -42) "-42")
                            (eq (from-int internal.int-min) "-4611686018427387904")
                            false) false))))
(def from-int (fn (n) (show n)))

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
(def to-int (fn (s)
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

(spec repeat : (-> String Int (! [] String))
  (prop length (fn (s xs) (eq (string-length (repeat s (length xs))) (* (length xs) (string-length s)))))
  (prop step (fn (s xs) (eq (repeat s (+ 1 (length xs))) (string-append s (repeat s (length xs))))))
  (prop non-positive (fn (s n) (eq (repeat s (if (> n 0) (- 0 n) n)) "")))
  (prop example (fn () (eq (repeat "ab" 3) "ababab"))))
; Joined rather than appended one by one: every copy is the same, so an append order would be
; arbitrary (and a mutant swapping it equivalent).
(def repeat (fn (s n) (join (map (fn (_) s) (range 0 n)) "")))

(spec pad-left : (-> String Int Char (! [exn] String))
  (prop count (fn (s xs c) (let ((w (length xs)) (n (length (chars s))))
    (eq (length (chars (pad-left s w c))) (if (< n w) w n)))))
  (prop suffix (fn (s xs c) (ends-with (pad-left s (length xs) c) s)))
  (prop fill (fn (s xs c) (let ((p (chars (pad-left s (length xs) c))))
    (all (fn (d) (eq d c)) (take p (- (length p) (length (chars s))))))))
  (prop wide-enough (fn (s n c) (if (<= n (length (chars s))) (eq (pad-left s n c) s) true)))
  (prop examples (fn () (if (eq (pad-left "7" 3 #\0) "007")
                        (if (eq (pad-left "é" 3 #\·) "··é")
                            (eq (pad-left "abc" 2 #\0) "abc")
                            false) false))))
; (range n width) has width - n elements when n < width, none otherwise, and cannot overflow.
(def pad-left (fn (s width c)
  (string-append (from-chars (map (fn (_) c) (range (length (chars s)) width))) s)))
