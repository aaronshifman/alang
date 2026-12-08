; std.regex: regular expressions matched in time linear in the input (RE2-style): a pattern is
; parsed, compiled to a Thompson NFA program, and run as a Pike VM, so there is no backtracking
; and no pattern can take exponential time. No backreferences or lookaround. Matching is over
; Unicode scalar values; every offset is a byte offset. Leftmost-first, as RE2. Subject last (S1):
; the regex first, the string last.
(namespace std.regex)
(use std.list)
(use std.string)
(use std.char)
(use std.map)
(use std.set)
(use std.option)
(use std.int)

; A pattern regex-compile refuses: the byte offset in the pattern and why.
(data RegexError (RegexError Int String))

; A parsed pattern. AClass: negated?, inclusive scalar ranges (sorted, merged). AAssert: 0 ^, 1 $,
; 2 \b. ARep: min, max (-1 unbounded), greedy?. AGroup: the capture group's number (from 1).
(data internal.Ast
  (AEmpty)
  (AClass Bool (List (Pair Int Int)))
  (AAssert Int)
  (ACat (List internal.Ast))
  (AAlt (List internal.Ast))
  (ARep Int Int Bool internal.Ast)
  (AGroup Int internal.Ast))

; The parser's state: the rest of the pattern (byte offset, scalar), groups so far, names (newest
; first), and whether (?i) is on.
(data internal.St (St (List (Pair Int Int)) Int (List (Pair String Int)) Bool))

; ---------------------------------------------------------------- scanning

; A generated Int as a scalar value, as often 1, 2, 3 as 4 UTF-8 bytes wide (a surrogate becomes
; 97, a) (for the specs).
(def internal.gen-scalar : (-> Int (! [exn] Int)) (fn (c)
  (let ((b (bit-and c 3))
        (v (cond ((eq b 0) (abs (% c 128))) ((eq b 1) (+ 128 (abs (% c 1920))))
                 ((eq b 2) (+ 2048 (abs (% c 63488)))) (else (+ 65536 (abs (% c 1048576)))))))
    (if (if (>= v 55296) (<= v 57343) false) 97 v))))
; The text of scalar c (for the specs).
(def internal.text-of : (-> Int (! [exn] String)) (fn (c) (char->string (int->char c))))

; The UTF-8 width of scalar c.
(spec internal.width : (-> Int (! [] Int))
  (prop utf8 (fn (c) (let ((v (internal.gen-scalar c))) (eq (internal.width v) (string-length (internal.text-of v))))))
  (prop examples (fn () (eq (map internal.width (Cons 0 (Cons 127 (Cons 128 (Cons 2047 (Cons 2048 (Cons 65535 (Cons 65536 (Cons 1114111 (Nil))))))))))
                            (Cons 1 (Cons 1 (Cons 2 (Cons 2 (Cons 3 (Cons 3 (Cons 4 (Cons 4 (Nil)))))))))))))
(def internal.width : (-> Int (! [] Int)) (fn (c) (cond ((< c 128) 1) ((< c 2048) 2) ((< c 65536) 3) (else 4))))

; The scalars of s (length n) from byte i, a char boundary, with their byte offsets.
(spec internal.scalars-from : (-> String Int Int (! [exn div] (List (Pair Int Int))))
  ; each offset holds its scalar, and the scalars are s's
  (prop reads (fn (a x b) (let ((s (string-append a (string-append (internal.text-of (internal.gen-scalar x)) b))))
    (eq (map (fn (p) (match p ((Pair i c) (char->int (string-char-at i s))))) (internal.scalars-from s (string-length s) 0))
        (map char->int (chars s))))))
  ; from a later boundary: the rest, at its offsets in s
  (prop resumes (fn (a x b) (let ((t (string-append (internal.text-of (internal.gen-scalar x)) b)) (s (string-append a t)) (k (string-length a)))
    (eq (internal.scalars-from s (string-length s) k)
        (map (fn (p) (match p ((Pair i c) (Pair (+ i k) c)))) (internal.scalars-from t (string-length t) 0))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.scalars-from "aé€😀" 10 0) (Cons (Pair 0 97) (Cons (Pair 1 233) (Cons (Pair 3 8364) (Cons (Pair 6 128512) (Nil))))))
    (Cons (eq (internal.scalars-from "abc" 2 0) (Cons (Pair 0 97) (Cons (Pair 1 98) (Nil))))
    (Cons (eq (internal.scalars-from "abc" 3 3) (Nil))
    (Cons (eq (internal.scalars-from "abc" 3 4) (Nil))
    (Cons (eq (internal.scalars-from "" 0 0) (Nil)) (Nil))))))))))
; total: i rises by the width of a scalar (at least 1) on every call and stops at n.
(def internal.scalars-from : (-> String Int Int (! [exn div] (List (Pair Int Int)))) (fn (s n i)
  (if (>= i n) (Nil)
    (let ((c (char->int (string-char-at i s))))
      (Cons (Pair i c) (internal.scalars-from s n (+ i (internal.width c))))))))
(assume-total internal.scalars-from)

; s's scalars with their byte offsets.
(spec internal.scalars : (-> String (! [exn] (List (Pair Int Int))))
  (prop values (fn (s) (eq (map (fn (p) (match p ((Pair _ c) (int->char c)))) (internal.scalars s)) (chars s))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.scalars "a€😀") (Cons (Pair 0 97) (Cons (Pair 1 8364) (Cons (Pair 4 128512) (Nil)))))
    (Cons (eq (internal.scalars "") (Nil)) (Nil)))))))
(def internal.scalars : (-> String (! [exn] (List (Pair Int Int)))) (fn (s) (internal.scalars-from s (string-length s) 0)))

; The scalar at byte i (a char boundary) of s (length n), or -1 at or past the end.
(spec internal.at : (-> String Int Int (! [exn] Int))
  (prop reads (fn (a x) (let ((v (internal.gen-scalar x)) (s (string-append a (internal.text-of v))))
    (eq (internal.at s (string-length s) (string-length a)) v))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.at "aé" 3 0) 97) (Cons (eq (internal.at "aé" 3 1) 233)
    (Cons (eq (internal.at "aé" 3 3) -1) (Cons (eq (internal.at "aé" 3 4) -1)
    (Cons (eq (internal.at "ab" 1 1) -1) (Nil))))))))))
(def internal.at : (-> String Int Int (! [exn] Int)) (fn (s n i) (if (>= i n) -1 (char->int (string-char-at i s)))))

; The scalar that ends at byte i (a char boundary) of s, or -1 at 0: steps back over UTF-8
; continuation bytes (10xxxxxx).
(spec internal.prev-scalar : (-> String Int (! [exn] Int))
  (prop reads (fn (a x b) (let ((v (internal.gen-scalar x)) (s (string-append a (string-append (internal.text-of v) b))))
    (eq (internal.prev-scalar s (+ (string-length a) (internal.width v))) v))))
  (prop start (fn (s) (eq (internal.prev-scalar s 0) -1)))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.prev-scalar "aé" 3) 233) (Cons (eq (internal.prev-scalar "aé" 1) 97)
    (Cons (eq (internal.prev-scalar "😀" 4) 128512) (Cons (eq (internal.prev-scalar "€x" 3) 8364)
    (Cons (eq (internal.prev-scalar "ab" 0) -1) (Cons (eq (internal.prev-scalar "ab" -1) -1)
    (Cons (eq (internal.prev-scalar "" 0) -1) (Nil))))))))))))
(def internal.prev-scalar : (-> String Int (! [exn] Int)) (fn (s i)
  (if (<= i 0) -1
    (let ((b (string->bytes s)))
      (char->int (string-char-at (internal.char-start b (- i 1)) s))))))

; The start of the char that holds byte j of b (0 for j at or below 0).
(spec internal.char-start : (-> Bytes Int (! [exn div] Int))
  ; every byte of a scalar's encoding leads back to its first byte
  (prop starts (fn (a x k) (let ((v (internal.gen-scalar x)) (s (string-append a (internal.text-of v))) (n (string-length a)))
    (eq (internal.char-start (string->bytes s) (+ n (abs (% k (internal.width v))))) n))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (map (fn (j) (internal.char-start (string->bytes "aé€") j)) (range 0 6)) (Cons 0 (Cons 1 (Cons 1 (Cons 3 (Cons 3 (Cons 3 (Nil))))))))
    (Cons (eq (internal.char-start (string->bytes "ab") -1) 0)
    (Cons (eq (internal.char-start (string->bytes "") 0) 0) (Nil))))))))
; total: j falls by 1 on every call and stops at 0 (or at a byte that is not a continuation).
(def internal.char-start : (-> Bytes Int (! [exn div] Int)) (fn (b j)
  (if (<= j 0) 0 (if (eq (shift-right-logical 6 (bytes-get j b)) 2) (internal.char-start b (- j 1)) j))))
(assume-total internal.char-start)

; ---------------------------------------------------------------- classes

(def internal.max-scalar : Int 1114111)
(def internal.digit-ranges : (List (Pair Int Int)) (Cons (Pair 48 57) (Nil)))
(def internal.word-ranges : (List (Pair Int Int))
  (Cons (Pair 48 57) (Cons (Pair 65 90) (Cons (Pair 95 95) (Cons (Pair 97 122) (Nil))))))
; \s is RE2's: \t \n \f \r and space (no \v).
(def internal.space-ranges : (List (Pair Int Int)) (Cons (Pair 9 10) (Cons (Pair 12 13) (Cons (Pair 32 32) (Nil)))))

; Generated pairs as small ranges a..b within 0..319, unsorted (for the specs).
(def internal.gen-ranges : (-> (List (Pair Int Int)) (! [exn] (List (Pair Int Int)))) (fn (xs)
  (map (fn (p) (match p ((Pair x y) (let ((a (abs (% x 300)))) (Pair a (+ a (abs (% y 20)))))))) xs)))
; Whether rs is sorted, each range non-empty, with a gap of at least one scalar between ranges
; (for the specs).
(def internal.canonical? : (-> (List (Pair Int Int)) (! [] Bool)) (fn (rs) (match rs
  ((Nil) true)
  ((Cons (Pair a b) r) (if (<= a b)
    (match r ((Nil) true) ((Cons (Pair c _) _) (if (> c (+ b 1)) (internal.canonical? r) false)))
    false)))))

; Whether c is in (or, negated, outside) the ranges rs.
(spec internal.in-class? : (-> Bool (List (Pair Int Int)) Int (! [] Bool))
  (prop negates (fn (xs c) (let ((rs (internal.gen-ranges xs)))
    (eq (internal.in-class? true rs c) (not (internal.in-class? false rs c))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (internal.in-class? false (Cons (Pair 5 7) (Nil)) 5) (Cons (internal.in-class? false (Cons (Pair 5 7) (Nil)) 7)
    (Cons (not (internal.in-class? false (Cons (Pair 5 7) (Nil)) 4)) (Cons (not (internal.in-class? false (Cons (Pair 5 7) (Nil)) 8))
    (Cons (internal.in-class? false (Cons (Pair 1 2) (Cons (Pair 5 7) (Nil))) 6)
    (Cons (not (internal.in-class? false (Nil) 0)) (Cons (internal.in-class? true (Nil) 0)
    (Cons (not (internal.in-class? true (Cons (Pair 5 7) (Nil)) 6)) (Nil)))))))))))))
(def internal.in-class? : (-> Bool (List (Pair Int Int)) Int (! [] Bool)) (fn (neg rs c)
  (let ((hit (any (fn (p) (match p ((Pair a b) (if (>= c a) (<= c b) false)))) rs))) (if neg (not hit) hit))))

; Sorted ranges with overlapping or adjacent ones merged.
(spec internal.merge-ranges : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (prop canonical (fn (xs) (internal.canonical? (internal.merge-ranges (sort (internal.gen-ranges xs))))))
  (prop members (fn (xs c) (let ((rs (sort (internal.gen-ranges xs))) (k (abs (% c 330))))
    (eq (internal.in-class? false (internal.merge-ranges rs) k) (internal.in-class? false rs k)))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.merge-ranges (Cons (Pair 1 2) (Cons (Pair 3 4) (Nil)))) (Cons (Pair 1 4) (Nil)))
    (Cons (eq (internal.merge-ranges (Cons (Pair 1 10) (Cons (Pair 2 3) (Nil)))) (Cons (Pair 1 10) (Nil)))
    (Cons (eq (internal.merge-ranges (Cons (Pair 1 5) (Cons (Pair 5 8) (Nil)))) (Cons (Pair 1 8) (Nil)))
    (Cons (eq (internal.merge-ranges (Cons (Pair 1 2) (Cons (Pair 4 5) (Cons (Pair 7 7) (Nil))))) (Cons (Pair 1 2) (Cons (Pair 4 5) (Cons (Pair 7 7) (Nil)))))
    (Cons (eq (internal.merge-ranges (Nil)) (Nil)) (Nil))))))))))
(def internal.merge-ranges : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int)))) (fn (rs)
  (reverse (fold (fn (acc p) (match p ((Pair c d) (match acc
      ((Cons (Pair a b) r) (if (<= c (+ b 1)) (Cons (Pair a (max d b)) r) (Cons p acc)))
      ((Nil) (Cons p acc))))))
    (Nil) rs))))

; Any ranges, sorted and merged.
(spec internal.normalize : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (prop canonical (fn (xs) (internal.canonical? (internal.normalize (internal.gen-ranges xs)))))
  (prop members (fn (xs c) (let ((rs (internal.gen-ranges xs)) (k (abs (% c 330))))
    (eq (internal.in-class? false (internal.normalize rs) k) (internal.in-class? false rs k)))))
  (prop examples (fn () (eq (internal.normalize (Cons (Pair 7 9) (Cons (Pair 1 2) (Cons (Pair 3 3) (Nil))))) (Cons (Pair 1 3) (Cons (Pair 7 9) (Nil)))))))
(def internal.normalize : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int)))) (fn (rs) (internal.merge-ranges (sort rs))))

; The scalars lo..max-scalar not in rs (canonical ranges at or above lo).
(spec internal.complement-from : (-> Int (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.complement-from 10 (Nil)) (Cons (Pair 10 1114111) (Nil)))
    (Cons (eq (internal.complement-from 10 (Cons (Pair 10 20) (Nil))) (Cons (Pair 21 1114111) (Nil)))
    (Cons (eq (internal.complement-from 10 (Cons (Pair 12 20) (Nil))) (Cons (Pair 10 11) (Cons (Pair 21 1114111) (Nil))))
    (Cons (eq (internal.complement-from 1114111 (Nil)) (Cons (Pair 1114111 1114111) (Nil)))
    (Cons (eq (internal.complement-from 1114112 (Nil)) (Nil)) (Nil))))))))))
(def internal.complement-from : (-> Int (List (Pair Int Int)) (! [] (List (Pair Int Int)))) (fn (lo rs) (match rs
  ((Nil) (if (> lo internal.max-scalar) (Nil) (Cons (Pair lo internal.max-scalar) (Nil))))
  ((Cons (Pair a b) r) (if (< lo a) (Cons (Pair lo (- a 1)) (internal.complement-from (+ b 1) r))
                                    (internal.complement-from (+ b 1) r))))))

; The scalars 0..max-scalar not in rs (canonical ranges), as canonical ranges.
(spec internal.complement : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (prop canonical (fn (xs) (internal.canonical? (internal.complement (internal.normalize (internal.gen-ranges xs))))))
  (prop members (fn (xs c) (let ((rs (internal.normalize (internal.gen-ranges xs))) (k (abs (% c 330))))
    (eq (internal.in-class? false (internal.complement rs) k) (not (internal.in-class? false rs k))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.complement (Nil)) (Cons (Pair 0 1114111) (Nil)))
    (Cons (eq (internal.complement (Cons (Pair 0 1114111) (Nil))) (Nil))
    (Cons (eq (internal.complement (Cons (Pair 0 5) (Nil))) (Cons (Pair 6 1114111) (Nil)))
    (Cons (eq (internal.complement (Cons (Pair 5 1114111) (Nil))) (Cons (Pair 0 4) (Nil)))
    (Cons (eq (internal.complement (Cons (Pair 3 3) (Cons (Pair 5 6) (Nil)))) (Cons (Pair 0 2) (Cons (Pair 4 4) (Cons (Pair 7 1114111) (Nil)))))
    (Cons (eq (internal.complement (Cons (Pair 0 1114110) (Nil))) (Cons (Pair 1114111 1114111) (Nil))) (Nil)))))))))))
(def internal.complement : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int)))) (fn (rs) (internal.complement-from 0 rs)))

; The other ASCII case of c, or c when it is not an ASCII letter.
(spec internal.other-case : (-> Int (! [] Int))
  (prop examples (fn () (eq (map internal.other-case (Cons 64 (Cons 65 (Cons 90 (Cons 91 (Cons 96 (Cons 97 (Cons 122 (Cons 123 (Cons 233 (Nil)))))))))))
    (Cons 64 (Cons 97 (Cons 122 (Cons 91 (Cons 96 (Cons 65 (Cons 90 (Cons 123 (Cons 233 (Nil))))))))))))))
(def internal.other-case : (-> Int (! [] Int)) (fn (c) (cond
  ((if (>= c 65) (<= c 90) false) (+ c 32))
  ((if (>= c 97) (<= c 122) false) (- c 32))
  (else c))))
(def internal.letters : (List Int) (append (range 65 91) (range 97 123)))
; rs with the other ASCII case of each letter in it ((?i)): rs and every letter whose other case
; is in rs, sorted and merged.
(spec internal.fold-case : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (prop canonical (fn (xs) (internal.canonical? (internal.fold-case (internal.normalize (internal.gen-ranges xs))))))
  (prop members (fn (xs c) (let ((rs (internal.normalize (internal.gen-ranges xs))) (k (+ 60 (abs (% c 70)))))
    (eq (internal.in-class? false (internal.fold-case rs) k)
        (if (internal.in-class? false rs k) true (internal.in-class? false rs (internal.other-case k)))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.fold-case (Cons (Pair 107 107) (Nil))) (Cons (Pair 75 75) (Cons (Pair 107 107) (Nil))))
    (Cons (eq (internal.fold-case (Cons (Pair 75 75) (Nil))) (Cons (Pair 75 75) (Cons (Pair 107 107) (Nil))))
    (Cons (eq (internal.fold-case (Cons (Pair 65 65) (Nil))) (Cons (Pair 65 65) (Cons (Pair 97 97) (Nil))))
    (Cons (eq (internal.fold-case (Cons (Pair 122 122) (Nil))) (Cons (Pair 90 90) (Cons (Pair 122 122) (Nil))))
    (Cons (eq (internal.fold-case (Cons (Pair 0 1114111) (Nil))) (Cons (Pair 0 1114111) (Nil)))
    (Cons (eq (internal.fold-case (Cons (Pair 48 64) (Cons (Pair 91 96) (Cons (Pair 123 127) (Nil))))) (Cons (Pair 48 64) (Cons (Pair 91 96) (Cons (Pair 123 127) (Nil)))))
    (Cons (eq (internal.fold-case (Cons (Pair 88 99) (Nil))) (Cons (Pair 65 67) (Cons (Pair 88 99) (Cons (Pair 120 122) (Nil)))))
    (Cons (eq (internal.fold-case (Nil)) (Nil)) (Nil)))))))))))))
(def internal.fold-case : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int)))) (fn (rs)
  (internal.normalize (fold (fn (acc c) (Cons (Pair c c) acc)) rs
    (filter (fn (c) (internal.in-class? false rs (internal.other-case c))) internal.letters)))))

; Whether c is an ASCII word scalar ([0-9A-Za-z_]).
(spec internal.word? : (-> Int (! [] Bool))
  (prop examples (fn () (eq (map internal.word? (Cons -1 (Cons 0 (Cons 47 (Cons 48 (Cons 57 (Cons 58 (Cons 64 (Cons 65 (Cons 90 (Cons 91 (Cons 94 (Cons 95 (Cons 96 (Cons 97 (Cons 122 (Cons 123 (Cons 233 (Nil)))))))))))))))))))
    (Cons false (Cons false (Cons false (Cons true (Cons true (Cons false (Cons false (Cons true (Cons true (Cons false (Cons false (Cons true (Cons false (Cons true (Cons true (Cons false (Cons false (Nil))))))))))))))))))))))
(def internal.word? : (-> Int (! [] Bool)) (fn (c) (cond
  ((< c 65) (if (>= c 48) (<= c 57) false))
  ((<= c 90) true)
  ((eq c 95) true)
  (else (if (>= c 97) (<= c 122) false)))))

; One scalar, folded under (?i).
(spec internal.lit : (-> Bool Int (! [] internal.Ast))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.lit false 97) (AClass false (Cons (Pair 97 97) (Nil))))
    (Cons (eq (internal.lit true 97) (AClass false (Cons (Pair 65 65) (Cons (Pair 97 97) (Nil)))))
    (Cons (eq (internal.lit true 65) (AClass false (Cons (Pair 65 65) (Cons (Pair 97 97) (Nil)))))
    (Cons (eq (internal.lit false 65) (AClass false (Cons (Pair 65 65) (Nil))))
    (Cons (eq (internal.lit true 49) (AClass false (Cons (Pair 49 49) (Nil)))) (Nil))))))))))
(def internal.lit : (-> Bool Int (! [] internal.Ast)) (fn (ci c)
  (let ((o (internal.other-case c)))
    (AClass false (cond
      ((if ci (< o c) false) (Cons (Pair o o) (Cons (Pair c c) (Nil))))
      ((if ci (> o c) false) (Cons (Pair c c) (Cons (Pair o o) (Nil))))
      (else (Cons (Pair c c) (Nil))))))))

; ---------------------------------------------------------------- parsing

(def internal.err : (forall (a) (-> Int String (! [] (Result a RegexError)))) (fn (at why) (Err (RegexError at why))))
; The scalars of s after its first k (for the specs).
(def internal.tail-of : (-> String Int (! [exn] (List (Pair Int Int)))) (fn (s k) (drop k (internal.scalars s))))
; The parser's state at the start of src (for the specs).
(def internal.st-of : (-> String (! [exn] internal.St)) (fn (src) (St (internal.scalars src) 0 (Nil) false)))

; Whether cs starts with scalar c.
(spec internal.next-is? : (-> Int (List (Pair Int Int)) (! [] Bool))
  (prop examples (fn () (all (fn (b) b)
    (Cons (internal.next-is? 97 (internal.scalars "ab"))
    (Cons (not (internal.next-is? 98 (internal.scalars "ab")))
    (Cons (not (internal.next-is? 97 (Nil))) (Nil))))))))
(def internal.next-is? : (-> Int (List (Pair Int Int)) (! [] Bool)) (fn (c cs) (match cs ((Cons (Pair _ d) _) (eq d c)) ((Nil) false))))

; Whether c is an ASCII digit.
(spec internal.digit? : (-> Int (! [] Bool))
  (prop examples (fn () (all (fn (b) b)
    (Cons (not (internal.digit? 47)) (Cons (internal.digit? 48) (Cons (internal.digit? 57) (Cons (not (internal.digit? 58)) (Nil)))))))))
(def internal.digit? : (-> Int (! [] Bool)) (fn (c) (if (>= c 48) (<= c 57) false)))

; The value of a hex digit, or -1.
(spec internal.hexval : (-> Int (! [] Int))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.hexval 47) -1) (Cons (eq (internal.hexval 48) 0) (Cons (eq (internal.hexval 57) 9) (Cons (eq (internal.hexval 58) -1)
    (Cons (eq (internal.hexval 64) -1) (Cons (eq (internal.hexval 65) 10) (Cons (eq (internal.hexval 70) 15) (Cons (eq (internal.hexval 71) -1)
    (Cons (eq (internal.hexval 96) -1) (Cons (eq (internal.hexval 97) 10) (Cons (eq (internal.hexval 102) 15) (Cons (eq (internal.hexval 103) -1)
    (Nil)))))))))))))))))
(def internal.hexval : (-> Int (! [] Int)) (fn (c) (cond
  ((internal.digit? c) (- c 48))
  ((if (>= c 97) (<= c 102) false) (- c 87))
  ((if (>= c 65) (<= c 70) false) (- c 55))
  (else -1))))

; Whether v is a Unicode scalar value (0..0x10FFFF, not a surrogate).
(spec internal.scalar? : (-> Int (! [] Bool))
  (prop examples (fn () (all (fn (b) b)
    (Cons (not (internal.scalar? -1)) (Cons (internal.scalar? 0) (Cons (internal.scalar? 55295) (Cons (not (internal.scalar? 55296))
    (Cons (not (internal.scalar? 57343)) (Cons (internal.scalar? 57344) (Cons (internal.scalar? 1114111) (Cons (not (internal.scalar? 1114112))
    (Nil)))))))))))))
(def internal.scalar? : (-> Int (! [] Bool)) (fn (v)
  (if (if (>= v 0) (<= v internal.max-scalar) false) (if (< v 55296) true (> v 57343)) false)))

; ASCII punctuation, which an escape makes literal.
(spec internal.punct? : (-> Int (! [] Bool))
  ; the printable ASCII scalars that are not letters, digits or space; _ is one
  (prop model (fn (c) (let ((k (abs (% c 140))))
    (eq (internal.punct? k) (if (if (> k 32) (< k 127) false) (if (eq k 95) true (not (internal.word? k))) false)))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (not (internal.punct? 32)) (Cons (internal.punct? 33) (Cons (internal.punct? 47) (Cons (not (internal.punct? 48))
    (Cons (not (internal.punct? 57)) (Cons (internal.punct? 58) (Cons (internal.punct? 64) (Cons (not (internal.punct? 65))
    (Cons (not (internal.punct? 90)) (Cons (internal.punct? 91) (Cons (internal.punct? 96) (Cons (not (internal.punct? 97))
    (Cons (not (internal.punct? 122)) (Cons (internal.punct? 123) (Cons (internal.punct? 126) (Cons (not (internal.punct? 127))
    (Nil)))))))))))))))))))))
(def internal.punct? : (-> Int (! [] Bool)) (fn (c) (cond
  ((if (>= c 33) (<= c 47) false) true) ((if (>= c 58) (<= c 64) false) true)
  ((if (>= c 91) (<= c 96) false) true) (else (if (>= c 123) (<= c 126) false)))))

; The digits at the head of cs appended to the count v (saturating at 1000001, which is out of
; range anyway), and the rest.
(spec internal.number-go : (-> (List (Pair Int Int)) Int (! [] (Pair Int (List (Pair Int Int)))))
  (prop reads (fn (k s) (let ((v (abs (% k 100000))) (cs (internal.scalars (string-append (show v) (string-append "x" s)))))
    (eq (internal.number-go cs 0) (Pair v (drop (string-length (show v)) cs))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.number-go (internal.scalars "2") 4) (Pair 42 (Nil)))
    (Cons (eq (internal.number-go (internal.scalars "9") 99999) (Pair 999999 (Nil)))
    (Cons (eq (internal.number-go (internal.scalars "0") 100000) (Pair 1000001 (Nil)))
    (Cons (eq (internal.number-go (internal.scalars "99999999999999999999999") 0) (Pair 1000001 (Nil)))
    (Cons (eq (internal.number-go (internal.scalars "07}") 0) (Pair 7 (internal.tail-of "07}" 2)))
    (Cons (eq (internal.number-go (internal.scalars "x") 5) (Pair 5 (internal.scalars "x")))
    (Cons (eq (internal.number-go (Nil) 5) (Pair 5 (Nil))) (Nil))))))))))))
(def internal.number-go : (-> (List (Pair Int Int)) Int (! [] (Pair Int (List (Pair Int Int))))) (fn (cs v) (match cs
  ((Cons (Pair _ c) r) (if (internal.digit? c)
     (internal.number-go r (if (< v 100000) (+ (* v 10) (- c 48)) 1000001))
     (Pair v cs)))
  ((Nil) (Pair v cs)))))

; A decimal count at the head of cs and the rest, or None when cs does not start with a digit.
(spec internal.number : (-> (List (Pair Int Int)) (! [] (Option (Pair Int (List (Pair Int Int))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.number (internal.scalars "12x")) (Some (Pair 12 (internal.tail-of "12x" 2))))
    (Cons (eq (internal.number (internal.scalars "0")) (Some (Pair 0 (Nil))))
    (Cons (eq (internal.number (internal.scalars "9")) (Some (Pair 9 (Nil))))
    (Cons (eq (internal.number (internal.scalars "x1")) (None))
    (Cons (eq (internal.number (Nil)) (None)) (Nil))))))))))
(def internal.number : (-> (List (Pair Int Int)) (! [] (Option (Pair Int (List (Pair Int Int)))))) (fn (cs) (match cs
  ((Cons (Pair _ c) r) (if (internal.digit? c) (Some (internal.number-go r (- c 48))) (None)))
  ((Nil) (None)))))

; After a {: m}, m,} or m,n} as (min, max) and the rest after }, else None (the { is literal).
(spec internal.counts : (-> (List (Pair Int Int)) (! [] (Option (Pair (Pair Int Int) (List (Pair Int Int))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.counts (internal.scalars "2}x")) (Some (Pair (Pair 2 2) (internal.tail-of "2}x" 2))))
    (Cons (eq (internal.counts (internal.scalars "2,}x")) (Some (Pair (Pair 2 -1) (internal.tail-of "2,}x" 3))))
    (Cons (eq (internal.counts (internal.scalars "2,15}x")) (Some (Pair (Pair 2 15) (internal.tail-of "2,15}x" 5))))
    (Cons (eq (internal.counts (internal.scalars "2")) (None))
    (Cons (eq (internal.counts (internal.scalars "2,")) (None))
    (Cons (eq (internal.counts (internal.scalars "2,5")) (None))
    (Cons (eq (internal.counts (internal.scalars "2,5x")) (None))
    (Cons (eq (internal.counts (internal.scalars ",5}")) (None))
    (Cons (eq (internal.counts (internal.scalars "2x}")) (None))
    (Cons (eq (internal.counts (internal.scalars "2,x}")) (None))
    (Cons (eq (internal.counts (Nil)) (None)) (Nil))))))))))))))))
(def internal.counts : (-> (List (Pair Int Int)) (! [] (Option (Pair (Pair Int Int) (List (Pair Int Int)))))) (fn (cs)
  (match (internal.number cs)
    ((None) (None))
    ((Some (Pair m r)) (match r
      ((Cons (Pair _ c) r2) (cond
        ((eq c 125) (Some (Pair (Pair m m) r2)))                                          ; }
        ((eq c 44) (if (internal.next-is? 125 r2) (Some (Pair (Pair m -1) (drop 1 r2)))   ; ,
          (match (internal.number r2)
            ((Some (Pair k r3)) (if (internal.next-is? 125 r3) (Some (Pair (Pair m k) (drop 1 r3))) (None)))
            ((None) (None)))))
        (else (None))))
      ((Nil) (None)))))))

; A repetition operator at the head of cs: its offset, (min, max) and the rest.
(spec internal.rep-op : (-> (List (Pair Int Int)) (! [] (Option (Pair Int (Pair (Pair Int Int) (List (Pair Int Int)))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.rep-op (internal.tail-of "é*x" 1)) (Some (Pair 2 (Pair (Pair 0 -1) (internal.tail-of "é*x" 2)))))
    (Cons (eq (internal.rep-op (internal.tail-of "é+x" 1)) (Some (Pair 2 (Pair (Pair 1 -1) (internal.tail-of "é+x" 2)))))
    (Cons (eq (internal.rep-op (internal.tail-of "é?x" 1)) (Some (Pair 2 (Pair (Pair 0 1) (internal.tail-of "é?x" 2)))))
    (Cons (eq (internal.rep-op (internal.tail-of "é{3,4}x" 1)) (Some (Pair 2 (Pair (Pair 3 4) (internal.tail-of "é{3,4}x" 6)))))
    (Cons (eq (internal.rep-op (internal.scalars "{x")) (None))
    (Cons (eq (internal.rep-op (internal.scalars "x2}")) (None))
    (Cons (eq (internal.rep-op (Nil)) (None)) (Nil))))))))))))
(def internal.rep-op : (-> (List (Pair Int Int)) (! [] (Option (Pair Int (Pair (Pair Int Int) (List (Pair Int Int))))))) (fn (cs) (match cs
  ((Cons (Pair at c) r) (cond
    ((eq c 42) (Some (Pair at (Pair (Pair 0 -1) r))))     ; *
    ((eq c 43) (Some (Pair at (Pair (Pair 1 -1) r))))     ; +
    ((eq c 63) (Some (Pair at (Pair (Pair 0 1) r))))      ; ?
    ((eq c 123) (match (internal.counts r) ((Some (Pair b r2)) (Some (Pair at (Pair b r2)))) ((None) (None))))   ; {
    (else (None))))
  ((Nil) (None)))))

; The atom a parsed, with the state after it: a repeated by the operator that follows, if any.
(spec internal.parse-repeat : (-> internal.Ast internal.St (! [] (Result (Pair internal.Ast internal.St) RegexError)))
  (prop examples (fn () (let ((a (internal.lit false 97)) (ns (Cons (Pair "n" 1) (Nil))))
    (all (fn (b) b) (map (fn (c) (match c ((Pair src want)
        (eq (internal.parse-repeat a (St (internal.tail-of src 1) 3 ns true)) want))))
      (Cons (Pair "ab" (Ok (Pair a (St (internal.tail-of "ab" 1) 3 ns true))))
      (Cons (Pair "a*b" (Ok (Pair (ARep 0 -1 true a) (St (internal.tail-of "a*b" 2) 3 ns true))))
      (Cons (Pair "a*?b" (Ok (Pair (ARep 0 -1 false a) (St (internal.tail-of "a*?b" 3) 3 ns true))))
      (Cons (Pair "a+" (Ok (Pair (ARep 1 -1 true a) (St (Nil) 3 ns true))))
      (Cons (Pair "a??" (Ok (Pair (ARep 0 1 false a) (St (Nil) 3 ns true))))
      (Cons (Pair "a{2,3}b" (Ok (Pair (ARep 2 3 true a) (St (internal.tail-of "a{2,3}b" 6) 3 ns true))))
      (Cons (Pair "a{1000}" (Ok (Pair (ARep 1000 1000 true a) (St (Nil) 3 ns true))))
      (Cons (Pair "a{0,1000}" (Ok (Pair (ARep 0 1000 true a) (St (Nil) 3 ns true))))
      (Cons (Pair "a{2,2}" (Ok (Pair (ARep 2 2 true a) (St (Nil) 3 ns true))))
      (Cons (Pair "a{,3}" (Ok (Pair a (St (internal.tail-of "a{,3}" 1) 3 ns true))))
      (Cons (Pair "a{1001}" (Err (RegexError 1 "repetition count above 1000")))
      (Cons (Pair "a{2,1001}" (Err (RegexError 1 "repetition count above 1000")))
      (Cons (Pair "a{1001,}" (Err (RegexError 1 "repetition count above 1000")))
      (Cons (Pair "a{3,2}" (Err (RegexError 1 "bad repetition range: min above max")))
      (Cons (Pair "a{1,0}" (Err (RegexError 1 "bad repetition range: min above max")))
      (Cons (Pair "a{0,0}" (Ok (Pair (ARep 0 0 true a) (St (Nil) 3 ns true))))
      (Cons (Pair "a**" (Err (RegexError 2 "bad repetition operator: a repetition of a repetition")))
      (Cons (Pair "a*?+" (Err (RegexError 3 "bad repetition operator: a repetition of a repetition")))
      (Cons (Pair "a{2}{3}" (Err (RegexError 4 "bad repetition operator: a repetition of a repetition")))
      (Nil))))))))))))))))))))))))))
(def internal.parse-repeat : (-> internal.Ast internal.St (! [] (Result (Pair internal.Ast internal.St) RegexError))) (fn (a st)
  (match st ((St cs g names ci) (match (internal.rep-op cs)
    ((None) (Ok (Pair a st)))
    ((Some (Pair at (Pair (Pair lo hi) r)))
      (cond
        ((if (> lo 1000) true (> hi 1000)) (internal.err at "repetition count above 1000"))
        ((if (>= hi 0) (> lo hi) false) (internal.err at "bad repetition range: min above max"))
        (else (let ((lazy (internal.next-is? 63 r)) (r2 (if lazy (drop 1 r) r)))
          (match (internal.rep-op r2)
            ((Some (Pair at2 _)) (internal.err at2 "bad repetition operator: a repetition of a repetition"))
            ((None) (Ok (Pair (ARep lo hi (not lazy) a) (St r2 g names ci))))))))))))))

; \x{…} after the {, opened at offset at: 1 to 6 hex digits (v the value and k the digits so far)
; naming a scalar value, and the rest after }.
(spec internal.hex-braced : (-> Int (List (Pair Int Int)) Int Int (! [] (Result (Pair Int (List (Pair Int Int))) RegexError)))
  (prop reads (fn (x) (let ((v (internal.gen-scalar x)))
    (eq (internal.hex-braced 0 (internal.scalars (string-append (internal.hex v) "}")) 0 0) (Ok (Pair v (Nil)))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.hex-braced 5 (internal.scalars "41}x") 0 0) (Ok (Pair 65 (internal.tail-of "41}x" 3))))
    (Cons (eq (internal.hex-braced 5 (internal.scalars "10FFFF}") 0 0) (Ok (Pair 1114111 (Nil))))
    (Cons (eq (internal.hex-braced 5 (internal.scalars "Af}") 0 0) (Ok (Pair 175 (Nil))))
    (Cons (eq (internal.hex-braced 5 (internal.scalars "1}") 4 1) (Ok (Pair 65 (Nil))))
    (Cons (eq (internal.hex-braced 5 (internal.scalars "}") 0 0) (Err (RegexError 5 "bad \\x{…}: 1 to 6 hex digits")))
    (Cons (eq (internal.hex-braced 5 (internal.scalars "1234567}") 0 0) (Err (RegexError 5 "bad \\x{…}: 1 to 6 hex digits")))
    (Cons (eq (internal.hex-braced 5 (internal.scalars "4g}") 0 0) (Err (RegexError 5 "bad \\x{…}: 1 to 6 hex digits")))
    (Cons (eq (internal.hex-braced 5 (internal.scalars "110000}") 0 0) (Err (RegexError 5 "bad \\x{…}: not a Unicode scalar value")))
    (Cons (eq (internal.hex-braced 5 (internal.scalars "d800}") 0 0) (Err (RegexError 5 "bad \\x{…}: not a Unicode scalar value")))
    (Cons (eq (internal.hex-braced 5 (internal.scalars "41") 0 0) (Err (RegexError 5 "bad \\x{…}: missing }")))
    (Nil)))))))))))))))
(def internal.hex-braced : (-> Int (List (Pair Int Int)) Int Int (! [] (Result (Pair Int (List (Pair Int Int))) RegexError))) (fn (at cs v k) (match cs
  ((Cons (Pair _ c) r) (if (eq c 125)
      (cond
        ((eq k 0) (internal.err at "bad \\x{…}: 1 to 6 hex digits"))
        ((internal.scalar? v) (Ok (Pair v r)))
        (else (internal.err at "bad \\x{…}: not a Unicode scalar value")))
      (let ((h (internal.hexval c)))
        (if (if (>= h 0) (< k 6) false) (internal.hex-braced at r (+ (* v 16) h) (+ k 1))
            (internal.err at "bad \\x{…}: 1 to 6 hex digits")))))
  ((Nil) (internal.err at "bad \\x{…}: missing }")))))

; \x after the x, at offset at: two hex digits or {…}, and the rest.
(spec internal.hex-escape : (-> Int (List (Pair Int Int)) (! [] (Result (Pair Int (List (Pair Int Int))) RegexError)))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.hex-escape 3 (internal.scalars "41x")) (Ok (Pair 65 (internal.tail-of "41x" 2))))
    (Cons (eq (internal.hex-escape 3 (internal.scalars "fF")) (Ok (Pair 255 (Nil))))
    (Cons (eq (internal.hex-escape 3 (internal.scalars "0a")) (Ok (Pair 10 (Nil))))
    (Cons (eq (internal.hex-escape 3 (internal.scalars "40")) (Ok (Pair 64 (Nil))))
    (Cons (eq (internal.hex-escape 3 (internal.scalars "{e9}x")) (Ok (Pair 233 (internal.tail-of "{e9}x" 4))))
    (Cons (eq (internal.hex-escape 3 (internal.scalars "{}")) (Err (RegexError 3 "bad \\x{…}: 1 to 6 hex digits")))
    (Cons (eq (internal.hex-escape 3 (internal.scalars "4g")) (Err (RegexError 3 "bad \\x escape: two hex digits or {…}")))
    (Cons (eq (internal.hex-escape 3 (internal.scalars "g4")) (Err (RegexError 3 "bad \\x escape: two hex digits or {…}")))
    (Cons (eq (internal.hex-escape 3 (internal.scalars "4")) (Err (RegexError 3 "bad \\x escape: two hex digits or {…}")))
    (Cons (eq (internal.hex-escape 3 (Nil)) (Err (RegexError 3 "bad \\x escape: two hex digits or {…}")))
    (Nil)))))))))))))))
(def internal.hex-escape : (-> Int (List (Pair Int Int)) (! [] (Result (Pair Int (List (Pair Int Int))) RegexError))) (fn (at r) (match r
  ((Cons (Pair _ c) r2) (if (eq c 123) (internal.hex-braced at r2 0 0)
     (match r2
       ((Cons (Pair _ d) r3) (let ((h1 (internal.hexval c)) (h2 (internal.hexval d)))
          (if (if (>= h1 0) (>= h2 0) false) (Ok (Pair (+ (* h1 16) h2) r3))
              (internal.err at "bad \\x escape: two hex digits or {…}"))))
       ((Nil) (internal.err at "bad \\x escape: two hex digits or {…}")))))
  ((Nil) (internal.err at "bad \\x escape: two hex digits or {…}")))))

; The scalar an escape \c (at offset at) stands for, and the rest.
(spec internal.escaped-char : (-> Int Int (List (Pair Int Int)) (! [exn] (Result (Pair Int (List (Pair Int Int))) RegexError)))
  ; an escaped ASCII punctuation scalar (one of the 32, drawn from c) is itself
  (prop punct (fn (c s) (let ((r (internal.scalars s)))
    (match (nth (abs (% c 32)) (filter internal.punct? (range 33 127)))
      ((Some k) (eq (internal.escaped-char 0 k r) (Ok (Pair k r))))
      ((None) false)))))
  (prop examples (fn () (let ((r (internal.scalars "z")))
    (all (fn (b) b)
      (Cons (eq (map (fn (c) (internal.escaped-char 0 c r)) (Cons 110 (Cons 116 (Cons 114 (Cons 102 (Cons 118 (Cons 46 (Cons 92 (Nil)))))))))
                (map (fn (v) (Ok (Pair v r))) (Cons 10 (Cons 9 (Cons 13 (Cons 12 (Cons 11 (Cons 46 (Cons 92 (Nil))))))))))
      (Cons (eq (internal.escaped-char 4 120 (internal.scalars "41z")) (Ok (Pair 65 (internal.tail-of "41z" 2))))
      (Cons (eq (internal.escaped-char 4 120 (Nil)) (Err (RegexError 4 "bad \\x escape: two hex digits or {…}")))
      (Cons (eq (internal.escaped-char 4 113 r) (Err (RegexError 4 "unknown escape \\q")))
      (Cons (eq (internal.escaped-char 4 49 r) (Err (RegexError 4 "unknown escape \\1")))
      (Cons (eq (internal.escaped-char 4 233 r) (Err (RegexError 4 "unknown escape \\é")))
      (Nil))))))))))))
(def internal.escaped-char : (-> Int Int (List (Pair Int Int)) (! [exn] (Result (Pair Int (List (Pair Int Int))) RegexError))) (fn (at c r) (cond
  ((eq c 110) (Ok (Pair 10 r)))   ; n
  ((eq c 116) (Ok (Pair 9 r)))    ; t
  ((eq c 114) (Ok (Pair 13 r)))   ; r
  ((eq c 102) (Ok (Pair 12 r)))   ; f
  ((eq c 118) (Ok (Pair 11 r)))   ; v
  ((eq c 120) (internal.hex-escape at r))   ; x
  ((internal.punct? c) (Ok (Pair c r)))
  (else (internal.err at (string-append "unknown escape \\" (char->string (int->char c))))))))

; A class escape (\d \D \w \W \s \S): negated? and its ranges, else None.
(spec internal.class-escape : (-> Int (! [] (Option (Pair Bool (List (Pair Int Int))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.class-escape 100) (Some (Pair false internal.digit-ranges)))
    (Cons (eq (internal.class-escape 68) (Some (Pair true internal.digit-ranges)))
    (Cons (eq (internal.class-escape 119) (Some (Pair false internal.word-ranges)))
    (Cons (eq (internal.class-escape 87) (Some (Pair true internal.word-ranges)))
    (Cons (eq (internal.class-escape 115) (Some (Pair false internal.space-ranges)))
    (Cons (eq (internal.class-escape 83) (Some (Pair true internal.space-ranges)))
    (Cons (eq (internal.class-escape 98) (None)) (Nil))))))))))))
(def internal.class-escape : (-> Int (! [] (Option (Pair Bool (List (Pair Int Int)))))) (fn (c) (cond
  ((eq c 100) (Some (Pair false internal.digit-ranges)))
  ((eq c 68) (Some (Pair true internal.digit-ranges)))
  ((eq c 119) (Some (Pair false internal.word-ranges)))
  ((eq c 87) (Some (Pair true internal.word-ranges)))
  ((eq c 115) (Some (Pair false internal.space-ranges)))
  ((eq c 83) (Some (Pair true internal.space-ranges)))
  (else (None)))))

; \ at offset at, outside a class (r after the \; ci: (?i) is on): the atom and the rest.
(spec internal.escape : (-> Int (List (Pair Int Int)) Bool (! [exn] (Result (Pair internal.Ast (List (Pair Int Int))) RegexError)))
  (prop examples (fn () (all (fn (b) b)
      (Cons (eq (internal.escape 2 (Nil) false) (Err (RegexError 2 "trailing \\")))
      (Cons (eq (internal.escape 2 (internal.scalars "dz") false) (Ok (Pair (AClass false internal.digit-ranges) (internal.tail-of "dz" 1))))
      (Cons (eq (internal.escape 2 (internal.scalars "Wz") true) (Ok (Pair (AClass true internal.word-ranges) (internal.tail-of "Wz" 1))))
      (Cons (eq (internal.escape 2 (internal.scalars "bz") false) (Ok (Pair (AAssert 2) (internal.tail-of "bz" 1))))
      (Cons (eq (internal.escape 2 (internal.scalars "Dz") false) (Ok (Pair (AClass true internal.digit-ranges) (internal.tail-of "Dz" 1))))
      (Cons (eq (internal.escape 2 (internal.scalars "x41z") true) (Ok (Pair (internal.lit true 65) (internal.tail-of "x41z" 3))))
      (Cons (eq (internal.escape 2 (internal.scalars "x41z") false) (Ok (Pair (internal.lit false 65) (internal.tail-of "x41z" 3))))
      (Cons (eq (internal.escape 2 (internal.scalars ".z") false) (Ok (Pair (internal.lit false 46) (internal.tail-of ".z" 1))))
      (Cons (eq (internal.escape 2 (internal.scalars "q") false) (Err (RegexError 2 "unknown escape \\q")))
      (Nil))))))))))))))
(def internal.escape : (-> Int (List (Pair Int Int)) Bool (! [exn] (Result (Pair internal.Ast (List (Pair Int Int))) RegexError))) (fn (at r ci) (match r
  ((Nil) (internal.err at "trailing \\"))
  ((Cons (Pair _ c) r2) (match (internal.class-escape c)
    ((Some (Pair neg rs)) (Ok (Pair (AClass neg rs) r2)))
    ((None) (if (eq c 98) (Ok (Pair (AAssert 2) r2))   ; \b
      (match (internal.escaped-char at c r2)
        ((Err e) (Err e))
        ((Ok (Pair v r3)) (Ok (Pair (internal.lit ci v) r3)))))))))))

; One class item at offset at, starting with scalar c: (Some v) and v..v for a scalar, None and the
; ranges for a class escape; and the rest.
(spec internal.class-atom : (-> Int Int (List (Pair Int Int)) (! [exn] (Result (Pair (Pair (Option Int) (List (Pair Int Int))) (List (Pair Int Int))) RegexError)))
  (prop examples (fn () (let ((z (internal.scalars "z")))
    (all (fn (b) b)
      (Cons (eq (internal.class-atom 1 97 z) (Ok (Pair (Pair (Some 97) (Cons (Pair 97 97) (Nil))) z)))
      (Cons (eq (internal.class-atom 1 92 (internal.scalars "dz")) (Ok (Pair (Pair (None) internal.digit-ranges) (internal.tail-of "dz" 1))))
      (Cons (eq (internal.class-atom 1 92 (internal.scalars "Dz")) (Ok (Pair (Pair (None) (internal.complement internal.digit-ranges)) (internal.tail-of "Dz" 1))))
      (Cons (eq (internal.class-atom 1 92 (internal.scalars "nz")) (Ok (Pair (Pair (Some 10) (Cons (Pair 10 10) (Nil))) (internal.tail-of "nz" 1))))
      (Cons (eq (internal.class-atom 1 92 (internal.scalars "]z")) (Ok (Pair (Pair (Some 93) (Cons (Pair 93 93) (Nil))) (internal.tail-of "]z" 1))))
      (Cons (eq (internal.class-atom 1 92 (internal.scalars "x41z")) (Ok (Pair (Pair (Some 65) (Cons (Pair 65 65) (Nil))) (internal.tail-of "x41z" 3))))
      (Cons (eq (internal.class-atom 1 92 (Nil)) (Err (RegexError 1 "trailing \\")))
      (Cons (eq (internal.class-atom 1 92 (internal.scalars "q")) (Err (RegexError 1 "unknown escape \\q")))
      (Nil))))))))))))))
(def internal.class-atom : (-> Int Int (List (Pair Int Int)) (! [exn] (Result (Pair (Pair (Option Int) (List (Pair Int Int))) (List (Pair Int Int))) RegexError))) (fn (at c r)
  (if (eq c 92)
    (match r
      ((Nil) (internal.err at "trailing \\"))
      ((Cons (Pair _ e) r2) (match (internal.class-escape e)
        ((Some (Pair neg rs)) (Ok (Pair (Pair (None) (if neg (internal.complement rs) rs)) r2)))
        ((None) (match (internal.escaped-char at e r2)
          ((Err x) (Err x))
          ((Ok (Pair v r3)) (Ok (Pair (Pair (Some v) (Cons (Pair v v) (Nil))) r3))))))))
    (Ok (Pair (Pair (Some c) (Cons (Pair c c) (Nil))) r)))))

; When cs starts a range's end (a - and then an item that is not the closing ]): that item's
; offset, scalar and the rest.
(spec internal.range-end : (-> (List (Pair Int Int)) (! [] (Option (Pair Int (Pair Int (List (Pair Int Int)))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.range-end (internal.tail-of "é-zx" 1)) (Some (Pair 3 (Pair 122 (internal.tail-of "é-zx" 3)))))
    (Cons (eq (internal.range-end (internal.scalars "-]")) (None))
    (Cons (eq (internal.range-end (internal.scalars "-")) (None))
    (Cons (eq (internal.range-end (internal.scalars "z-")) (None))
    (Cons (eq (internal.range-end (Nil)) (None)) (Nil))))))))))
(def internal.range-end : (-> (List (Pair Int Int)) (! [] (Option (Pair Int (Pair Int (List (Pair Int Int))))))) (fn (cs) (match cs
  ((Cons (Pair _ c) r) (if (eq c 45)
    (match r ((Cons (Pair at d) r2) (if (eq d 93) (None) (Some (Pair at (Pair d r2))))) ((Nil) (None)))
    (None)))
  ((Nil) (None)))))

; The items of a class up to ], opened at offset at, onto acc: their ranges and the rest after ].
; A ] first is a literal.
(spec internal.class-items : (-> Int (List (Pair Int Int)) (List (Pair Int Int)) Bool (! [exn div] (Result (Pair (List (Pair Int Int)) (List (Pair Int Int))) RegexError)))
  (prop examples (fn () (let ((z (internal.scalars "z")) (one (fn (c) (Cons (Pair c c) (Nil)))))
    (all (fn (b) b)
      (Cons (eq (internal.class-items 0 (internal.scalars "a]z") (Nil) true) (Ok (Pair (one 97) (internal.tail-of "a]z" 2))))
      (Cons (eq (internal.class-items 0 (internal.scalars "]a]z") (Nil) true) (Ok (Pair (Cons (Pair 97 97) (one 93)) (internal.tail-of "]a]z" 3))))
      (Cons (eq (internal.class-items 0 (internal.scalars "]z") (one 5) false) (Ok (Pair (one 5) (internal.tail-of "]z" 1))))
      (Cons (eq (internal.class-items 0 (internal.scalars "a-c]z") (Nil) true) (Ok (Pair (Cons (Pair 97 99) (Nil)) (internal.tail-of "a-c]z" 4))))
      (Cons (eq (internal.class-items 0 (internal.scalars "a-a]") (Nil) true) (Ok (Pair (one 97) (Nil))))
      (Cons (eq (internal.class-items 0 (internal.scalars "a-]") (Nil) true) (Ok (Pair (Cons (Pair 45 45) (one 97)) (Nil))))
      (Cons (eq (internal.class-items 0 (internal.scalars "\\d\\x41-\\x{5a}]") (Nil) true) (Ok (Pair (Cons (Pair 65 90) internal.digit-ranges) (Nil))))
      (Cons (eq (internal.class-items 0 (internal.tail-of "[c-a]" 1) (Nil) true) (Err (RegexError 1 "bad class range: start above end")))
      (Cons (eq (internal.class-items 0 (internal.tail-of "[a-\\d]" 1) (Nil) true) (Err (RegexError 3 "bad class range: a class escape cannot end a range")))
      (Cons (eq (internal.class-items 0 (internal.tail-of "[a-\\q]" 1) (Nil) true) (Err (RegexError 3 "unknown escape \\q")))
      (Cons (eq (internal.class-items 0 (internal.tail-of "[\\q]" 1) (Nil) true) (Err (RegexError 1 "unknown escape \\q")))
      (Cons (eq (internal.class-items 0 (internal.tail-of "[\\d-z]" 1) (Nil) true) (Err (RegexError 3 "bad class range: a class escape cannot start a range")))
      (Cons (eq (internal.class-items 0 (internal.tail-of "[\\d-]" 1) (Nil) true) (Ok (Pair (Cons (Pair 45 45) internal.digit-ranges) (Nil))))
      (Cons (eq (internal.class-items 0 (internal.scalars "a-") (Nil) true) (Err (RegexError 0 "missing ]")))
      (Cons (eq (internal.class-items 0 (internal.scalars "a-\\x7a]") (Nil) true) (Ok (Pair (Cons (Pair 97 122) (Nil)) (Nil))))
      (Cons (eq (internal.class-items 0 (internal.scalars "\\nx]") (Nil) true) (Ok (Pair (Cons (Pair 120 120) (one 10)) (Nil))))
      (Cons (eq (internal.class-items 0 (internal.scalars "a\\d]") (Nil) true) (Ok (Pair (Cons (Pair 48 57) (one 97)) (Nil))))
      (Cons (eq (internal.class-items 0 (internal.scalars "\\d]x") (Nil) true) (Ok (Pair internal.digit-ranges (internal.tail-of "\\d]x" 3))))
      (Cons (eq (internal.class-items 0 (internal.tail-of "[a-c" 1) (Nil) true) (Err (RegexError 0 "missing ]")))
      (Cons (eq (internal.class-items 0 (internal.tail-of "[\\d" 1) (Nil) true) (Err (RegexError 0 "missing ]")))
      (Cons (eq (internal.class-items 0 (Nil) (Nil) false) (Err (RegexError 0 "missing ]")))
      (Nil)))))))))))))))))))))))))))
; total: every call that recurses consumes at least one scalar of the finite list cs (the item, and
; a - and the range's end).
(def internal.class-items : (-> Int (List (Pair Int Int)) (List (Pair Int Int)) Bool (! [exn div] (Result (Pair (List (Pair Int Int)) (List (Pair Int Int))) RegexError))) (fn (at cs acc first) (match cs
  ((Nil) (internal.err at "missing ]"))
  ((Cons (Pair at1 c) r) (if (if (eq c 93) (not first) false) (Ok (Pair acc r))
    (match (internal.class-atom at1 c r)
      ((Err e) (Err e))
      ((Ok (Pair (Pair (Some lo) rs) r2)) (match (internal.range-end r2)
        ((Some (Pair at2 (Pair c2 r3))) (match (internal.class-atom at2 c2 r3)
          ((Err e) (Err e))
          ((Ok (Pair (Pair (Some hi) _) r4)) (if (> lo hi) (internal.err at1 "bad class range: start above end")
                                                 (internal.class-items at r4 (Cons (Pair lo hi) acc) false)))
          ((Ok (Pair (Pair (None) _) _)) (internal.err at2 "bad class range: a class escape cannot end a range"))))
        ((None) (internal.class-items at r2 (append rs acc) false))))
      ((Ok (Pair (Pair (None) rs) r2)) (match (internal.range-end r2)
        ((Some (Pair at2 _)) (internal.err (- at2 1) "bad class range: a class escape cannot start a range"))   ; at the -
        ((None) (internal.class-items at r2 (append rs acc) false))))))))))
(assume-total internal.class-items)

; A class [ at offset at (r after the [): the class, folded under (?i) before any negation.
(spec internal.parse-class : (-> Int (List (Pair Int Int)) Int (List (Pair String Int)) Bool (! [exn] (Result (Pair internal.Ast internal.St) RegexError)))
  (prop examples (fn () (let ((ns (Cons (Pair "n" 1) (Nil))))
    (all (fn (b) b)
      (Cons (eq (internal.parse-class 0 (internal.scalars "c-ea]z") 3 ns false) (Ok (Pair (AClass false (Cons (Pair 97 97) (Cons (Pair 99 101) (Nil)))) (St (internal.tail-of "c-ea]z" 5) 3 ns false))))
      (Cons (eq (internal.parse-class 0 (internal.scalars "^k]z") 3 ns true) (Ok (Pair (AClass true (Cons (Pair 75 75) (Cons (Pair 107 107) (Nil)))) (St (internal.tail-of "^k]z" 3) 3 ns true))))
      (Cons (eq (internal.parse-class 0 (internal.scalars "^]]") 0 (Nil) false) (Ok (Pair (AClass true (Cons (Pair 93 93) (Nil))) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.parse-class 0 (internal.scalars "ba]") 0 (Nil) false) (Ok (Pair (AClass false (Cons (Pair 97 98) (Nil))) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.parse-class 0 (internal.scalars "^k]") 0 (Nil) false) (Ok (Pair (AClass true (Cons (Pair 107 107) (Nil))) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.parse-class 0 (internal.scalars "ba]") 0 (Nil) true) (Ok (Pair (AClass false (Cons (Pair 65 66) (Cons (Pair 97 98) (Nil)))) (St (Nil) 0 (Nil) true))))
      (Cons (eq (internal.parse-class 4 (internal.scalars "^") 0 (Nil) false) (Err (RegexError 4 "missing ]")))
      (Nil)))))))))))))
(def internal.parse-class : (-> Int (List (Pair Int Int)) Int (List (Pair String Int)) Bool (! [exn] (Result (Pair internal.Ast internal.St) RegexError))) (fn (at r g names ci)
  (let ((neg (internal.next-is? 94 r)))   ; ^
    (match (internal.class-items at (if neg (drop 1 r) r) (Nil) true)
      ((Err e) (Err e))
      ((Ok (Pair rs r2)) (Ok (Pair (AClass neg (if ci (internal.fold-case rs) (internal.normalize rs))) (St r2 g names ci))))))))

; A group name after (?< (the group opened at offset at; acc: its scalars so far, newest first):
; the name, and the rest after >.
(spec internal.name-go : (-> Int (List (Pair Int Int)) (List Int) (! [exn] (Result (Pair String (List (Pair Int Int))) RegexError)))
  (prop examples (fn () (all (fn (b) b)
      (Cons (eq (internal.name-go 0 (internal.scalars "_a9>z") (Nil)) (Ok (Pair "_a9" (internal.tail-of "_a9>z" 4))))
      (Cons (eq (internal.name-go 0 (internal.scalars "c>z") (Cons 98 (Cons 97 (Nil)))) (Ok (Pair "abc" (internal.tail-of "c>z" 2))))
      (Cons (eq (internal.name-go 0 (internal.scalars "ab>") (Nil)) (Ok (Pair "ab" (Nil))))
      (Cons (eq (internal.name-go 0 (internal.tail-of "(?<>" 3) (Nil)) (Err (RegexError 3 "empty group name")))
      (Cons (eq (internal.name-go 0 (internal.tail-of "(?<9a>" 3) (Nil)) (Err (RegexError 3 "a group name starts with a letter or _")))
      (Cons (eq (internal.name-go 0 (internal.tail-of "(?<a-b>" 3) (Nil)) (Err (RegexError 4 "a group name holds letters, digits and _ only")))
      (Cons (eq (internal.name-go 0 (internal.tail-of "(?<ab" 3) (Nil)) (Err (RegexError 0 "missing > after the group name")))
      (Nil))))))))))))
(def internal.name-go : (-> Int (List (Pair Int Int)) (List Int) (! [exn] (Result (Pair String (List (Pair Int Int))) RegexError))) (fn (at cs acc) (match cs
  ((Nil) (internal.err at "missing > after the group name"))
  ((Cons (Pair at1 c) r) (cond
    ((eq c 62) (match acc
      ((Nil) (internal.err at1 "empty group name"))
      ((Cons _ _) (Ok (Pair (from-chars (map int->char (reverse acc))) r)))))
    ((internal.word? c) (match acc
      ((Nil) (if (internal.digit? c) (internal.err at1 "a group name starts with a letter or _") (internal.name-go at r (Cons c acc))))
      ((Cons _ _) (internal.name-go at r (Cons c acc)))))
    (else (internal.err at1 "a group name holds letters, digits and _ only")))))))

; The body result of a group opened at offset at, closed by ): wrapped, with (?i) restored to ci.
(spec internal.close-group : (-> Int (Result (Pair internal.Ast internal.St) RegexError) Bool (-> internal.Ast (! [] internal.Ast)) (! [] (Result (Pair internal.Ast internal.St) RegexError)))
  (prop examples (fn () (let ((ns (Cons (Pair "n" 1) (Nil))) (wrap (fn (b) (AGroup 7 b))))
    (all (fn (b) b)
      (Cons (eq (internal.close-group 2 (Ok (Pair (AEmpty) (St (internal.scalars ")z") 3 ns true))) false wrap) (Ok (Pair (AGroup 7 (AEmpty)) (St (internal.tail-of ")z" 1) 3 ns false))))
      (Cons (eq (internal.close-group 2 (Ok (Pair (AEmpty) (St (internal.scalars ")") 3 ns false))) true wrap) (Ok (Pair (AGroup 7 (AEmpty)) (St (Nil) 3 ns true))))
      (Cons (eq (internal.close-group 2 (Ok (Pair (AEmpty) (St (internal.scalars "|)") 3 ns true))) false wrap) (Err (RegexError 2 "missing )")))
      (Cons (eq (internal.close-group 2 (Ok (Pair (AEmpty) (St (Nil) 3 ns true))) false wrap) (Err (RegexError 2 "missing )")))
      (Cons (eq (internal.close-group 2 (Err (RegexError 5 "x")) false wrap) (Err (RegexError 5 "x")))
      (Nil)))))))))))
(def internal.close-group : (-> Int (Result (Pair internal.Ast internal.St) RegexError) Bool (-> internal.Ast (! [] internal.Ast)) (! [] (Result (Pair internal.Ast internal.St) RegexError))) (fn (at res ci wrap) (match res
  ((Err e) (Err e))
  ((Ok (Pair body st)) (match st ((St cs g names _) (match cs
    ((Cons (Pair _ c) r) (if (eq c 41) (Ok (Pair (wrap body) (St r g names ci))) (internal.err at "missing )")))
    ((Nil) (internal.err at "missing )")))))))))

; A list of atoms as one node.
(spec internal.cat : (-> (List internal.Ast) (! [] internal.Ast))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.cat (Nil)) (AEmpty))
    (Cons (eq (internal.cat (Cons (AAssert 0) (Nil))) (AAssert 0))
    (Cons (eq (internal.cat (Cons (AAssert 0) (Cons (AAssert 1) (Nil)))) (ACat (Cons (AAssert 0) (Cons (AAssert 1) (Nil)))))
    (Nil))))))))
(def internal.cat : (-> (List internal.Ast) (! [] internal.Ast)) (fn (xs) (match xs
  ((Nil) (AEmpty))
  ((Cons x r) (match r ((Nil) x) ((Cons _ _) (ACat xs)))))))

; Whether cs starts with the flag group (?i).
(spec internal.flag-i? : (-> (List (Pair Int Int)) (! [] Bool))
  (prop examples (fn () (all (fn (b) b)
    (Cons (internal.flag-i? (internal.scalars "(?i)x")) (Cons (internal.flag-i? (internal.scalars "(?i)"))
    (Cons (not (internal.flag-i? (internal.scalars "(?i"))) (Cons (not (internal.flag-i? (internal.scalars "(?:)")))
    (Cons (not (internal.flag-i? (internal.scalars "(?ix)"))) (Cons (not (internal.flag-i? (internal.scalars "x?i)")))
    (Cons (not (internal.flag-i? (Nil))) (Nil))))))))))))
(def internal.flag-i? : (-> (List (Pair Int Int)) (! [] Bool)) (fn (cs) (match cs
  ((Cons (Pair _ c) r) (if (eq c 40) (eq (map (fn (p) (match p ((Pair _ d) d))) (take 3 r)) (Cons 63 (Cons 105 (Cons 41 (Nil))))) false))
  ((Nil) false))))

; An alternation up to the next unmatched ) or the end: its node and the state after it.
(spec internal.parse-alt : (-> internal.St (! [exn div] (Result (Pair internal.Ast internal.St) RegexError)))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.parse-alt (internal.st-of "a|b)c")) (Ok (Pair (AAlt (Cons (internal.lit false 97) (Cons (internal.lit false 98) (Nil)))) (St (internal.tail-of "a|b)c" 3) 0 (Nil) false))))
    (Cons (eq (internal.parse-alt (internal.st-of "ab")) (Ok (Pair (ACat (Cons (internal.lit false 97) (Cons (internal.lit false 98) (Nil)))) (St (Nil) 0 (Nil) false))))
    (Cons (eq (internal.parse-alt (internal.st-of "|(?i)a")) (Ok (Pair (AAlt (Cons (AEmpty) (Cons (internal.lit true 97) (Nil)))) (St (Nil) 0 (Nil) true))))
    (Cons (eq (internal.parse-alt (internal.st-of "a|*")) (Err (RegexError 2 "missing argument to repetition operator")))
    (Cons (eq (internal.parse-alt (internal.st-of "+")) (Err (RegexError 0 "missing argument to repetition operator")))
    (Nil))))))))))
; total (with alt-rest, parse-cat, parse-atom and parse-group, one group): every call either
; consumes at least one scalar of the finite pattern before recursing or returns.
(def internal.parse-alt : (-> internal.St (! [exn div] (Result (Pair internal.Ast internal.St) RegexError))) (fn (st)
  (match (internal.parse-cat st (Nil))
    ((Err e) (Err e))
    ((Ok (Pair xs st1)) (internal.alt-rest st1 (Cons (internal.cat xs) (Nil)))))))

; After the first alternative (acc: the alternatives so far, newest first): the rest of them.
(spec internal.alt-rest : (-> internal.St (List internal.Ast) (! [exn div] (Result (Pair internal.Ast internal.St) RegexError)))
  (prop examples (fn () (let ((a (internal.lit false 97)) (b (internal.lit false 98)) (ns (Cons (Pair "n" 1) (Nil))))
    (all (fn (x) x)
      (Cons (eq (internal.alt-rest (St (internal.scalars ")") 3 ns true) (Cons a (Nil))) (Ok (Pair a (St (internal.scalars ")") 3 ns true))))
      (Cons (eq (internal.alt-rest (St (internal.scalars "|b)") 3 ns true) (Cons a (Nil))) (Ok (Pair (AAlt (Cons a (Cons (internal.lit true 98) (Nil)))) (St (internal.tail-of "|b)" 2) 3 ns true))))
      (Cons (eq (internal.alt-rest (St (internal.scalars "|b|") 0 (Nil) false) (Cons a (Nil))) (Ok (Pair (AAlt (Cons a (Cons b (Cons (AEmpty) (Nil))))) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.alt-rest (St (internal.scalars "|b") 0 (Nil) false) (Cons b (Cons a (Nil)))) (Ok (Pair (AAlt (Cons a (Cons b (Cons b (Nil))))) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.alt-rest (St (internal.scalars "|?") 0 (Nil) false) (Cons a (Nil))) (Err (RegexError 1 "missing argument to repetition operator")))
      (Nil)))))))))))
(def internal.alt-rest : (-> internal.St (List internal.Ast) (! [exn div] (Result (Pair internal.Ast internal.St) RegexError))) (fn (st acc)
  (match st ((St cs g names ci)
    (if (internal.next-is? 124 cs)   ; |
      (match (internal.parse-cat (St (drop 1 cs) g names ci) (Nil))
        ((Err e) (Err e))
        ((Ok (Pair xs st2)) (internal.alt-rest st2 (Cons (internal.cat xs) acc))))
      (Ok (Pair (match acc ((Cons x (Nil)) x) (_ (AAlt (reverse acc)))) st)))))))

; A concatenation up to the next | or unmatched ) or the end (acc: its atoms so far, newest
; first): its atoms in order and the state after it. (?i) turns case folding on from there.
(spec internal.parse-cat : (-> internal.St (List internal.Ast) (! [exn div] (Result (Pair (List internal.Ast) internal.St) RegexError)))
  (prop examples (fn () (let ((a (internal.lit false 97)) (ns (Cons (Pair "n" 1) (Nil))))
    (all (fn (x) x)
      (Cons (eq (internal.parse-cat (St (internal.scalars "b*c|d") 3 ns false) (Cons a (Nil)))
                (Ok (Pair (Cons a (Cons (ARep 0 -1 true (internal.lit false 98)) (Cons (internal.lit false 99) (Nil)))) (St (internal.tail-of "b*c|d" 3) 3 ns false))))
      (Cons (eq (internal.parse-cat (St (internal.scalars "b)") 3 ns true) (Nil)) (Ok (Pair (Cons (internal.lit true 98) (Nil)) (St (internal.tail-of "b)" 1) 3 ns true))))
      (Cons (eq (internal.parse-cat (St (internal.scalars "b(?i)c") 3 ns false) (Nil)) (Ok (Pair (Cons (internal.lit false 98) (Cons (internal.lit true 99) (Nil))) (St (Nil) 3 ns true))))
      (Cons (eq (internal.parse-cat (St (Nil) 3 ns false) (Cons a (Nil))) (Ok (Pair (Cons a (Nil)) (St (Nil) 3 ns false))))
      (Cons (eq (internal.parse-cat (internal.st-of "a?") (Nil)) (Ok (Pair (Cons (ARep 0 1 true a) (Nil)) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.parse-cat (internal.st-of "a*+") (Nil)) (Err (RegexError 2 "bad repetition operator: a repetition of a repetition")))
      (Cons (eq (internal.parse-cat (internal.st-of "a\\") (Nil)) (Err (RegexError 1 "trailing \\")))
      (Cons (eq (internal.parse-cat (internal.st-of "é*") (Nil)) (Ok (Pair (Cons (ARep 0 -1 true (internal.lit false 233)) (Nil)) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.parse-cat (internal.st-of "é+") (Nil)) (Ok (Pair (Cons (ARep 1 -1 true (internal.lit false 233)) (Nil)) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.parse-cat (internal.st-of "(?i)*") (Nil)) (Err (RegexError 4 "missing argument to repetition operator")))
      (Cons (eq (internal.parse-cat (internal.st-of "a|+") (Nil)) (Ok (Pair (Cons (internal.lit false 97) (Nil)) (St (internal.tail-of "a|+" 1) 0 (Nil) false))))
      (Cons (eq (internal.parse-cat (internal.st-of "+") (Nil)) (Err (RegexError 0 "missing argument to repetition operator")))
      (Cons (eq (internal.parse-cat (internal.st-of "?") (Nil)) (Err (RegexError 0 "missing argument to repetition operator")))
      (Cons (eq (internal.parse-cat (internal.st-of "{2}") (Nil)) (Err (RegexError 0 "missing argument to repetition operator")))
      (Cons (eq (internal.parse-cat (internal.st-of "{2") (Nil)) (Ok (Pair (Cons (internal.lit false 123) (Cons (internal.lit false 50) (Nil))) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.parse-cat (internal.st-of "a2}") (Nil)) (Ok (Pair (Cons (internal.lit false 97) (Cons (internal.lit false 50) (Cons (internal.lit false 125) (Nil)))) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.parse-cat (internal.st-of "é{1,}") (Nil)) (Ok (Pair (Cons (ARep 1 -1 true (internal.lit false 233)) (Nil)) (St (Nil) 0 (Nil) false))))
      (Cons (eq (internal.parse-cat (internal.st-of "é?*") (Nil)) (Err (RegexError 3 "bad repetition operator: a repetition of a repetition")))
      (Nil))))))))))))))))))))))))
(def internal.parse-cat : (-> internal.St (List internal.Ast) (! [exn div] (Result (Pair (List internal.Ast) internal.St) RegexError))) (fn (st acc)
  (match st ((St cs g names ci) (match cs
    ((Nil) (Ok (Pair (reverse acc) st)))
    ((Cons (Pair at c) r) (cond
      ((if (eq c 124) true (eq c 41)) (Ok (Pair (reverse acc) st)))   ; | or )
      ((internal.flag-i? cs) (internal.parse-cat (St (drop 4 cs) g names true) acc))
      ((if (eq c 42) true (if (eq c 43) true (if (eq c 63) true (if (eq c 123) (is-some (internal.counts r)) false))))
        (internal.err at "missing argument to repetition operator"))
      (else (match (internal.parse-atom at c r g names ci)
        ((Err e) (Err e))
        ((Ok (Pair a st2)) (match (internal.parse-repeat a st2)
          ((Err e) (Err e))
          ((Ok (Pair a2 st3)) (internal.parse-cat st3 (Cons a2 acc))))))))))))))

; One atom, scalar c at offset at (r after it; g groups so far, names, ci: (?i) is on): the
; atom and the state after it.
(spec internal.parse-atom : (-> Int Int (List (Pair Int Int)) Int (List (Pair String Int)) Bool (! [exn div] (Result (Pair internal.Ast internal.St) RegexError)))
  (prop examples (fn () (let ((ns (Cons (Pair "n" 1) (Nil))) (z (internal.scalars "z")))
    (all (fn (b) b)
      (Cons (eq (internal.parse-atom 2 40 (internal.scalars "a)z") 3 ns true) (Ok (Pair (AGroup 4 (internal.lit true 97)) (St (internal.tail-of "a)z" 2) 4 ns true))))
      (Cons (eq (internal.parse-atom 2 91 (internal.scalars "a]z") 3 ns true) (Ok (Pair (internal.lit true 97) (St (internal.tail-of "a]z" 2) 3 ns true))))
      (Cons (eq (internal.parse-atom 2 92 (internal.scalars "x61z") 3 ns true) (Ok (Pair (internal.lit true 97) (St (internal.tail-of "x61z" 3) 3 ns true))))
      (Cons (eq (internal.parse-atom 2 92 (internal.scalars "qz") 3 ns true) (Err (RegexError 2 "unknown escape \\q")))
      (Cons (eq (internal.parse-atom 2 40 (internal.scalars "a") 3 ns true) (Err (RegexError 2 "missing )")))
      (Cons (eq (internal.parse-atom 2 91 (internal.scalars "a") 3 ns true) (Err (RegexError 2 "missing ]")))
      (Cons (eq (internal.parse-atom 2 46 z 3 ns true) (Ok (Pair (AClass true (Cons (Pair 10 10) (Nil))) (St z 3 ns true))))
      (Cons (eq (internal.parse-atom 2 94 z 3 ns true) (Ok (Pair (AAssert 0) (St z 3 ns true))))
      (Cons (eq (internal.parse-atom 2 36 z 3 ns true) (Ok (Pair (AAssert 1) (St z 3 ns true))))
      (Cons (eq (internal.parse-atom 2 107 z 3 ns true) (Ok (Pair (internal.lit true 107) (St z 3 ns true))))
      (Cons (eq (internal.parse-atom 2 107 z 3 ns false) (Ok (Pair (internal.lit false 107) (St z 3 ns false))))
      (Nil)))))))))))))))))
(def internal.parse-atom : (-> Int Int (List (Pair Int Int)) Int (List (Pair String Int)) Bool (! [exn div] (Result (Pair internal.Ast internal.St) RegexError))) (fn (at c r g names ci)
  (cond
    ((eq c 40) (internal.parse-group at r g names ci))    ; (
    ((eq c 91) (internal.parse-class at r g names ci))    ; [
    ((eq c 92) (match (internal.escape at r ci)           ; \
      ((Err e) (Err e))
      ((Ok (Pair a r2)) (Ok (Pair a (St r2 g names ci))))))
    ((eq c 46) (Ok (Pair (AClass true (Cons (Pair 10 10) (Nil))) (St r g names ci))))   ; .
    ((eq c 94) (Ok (Pair (AAssert 0) (St r g names ci))))   ; ^
    ((eq c 36) (Ok (Pair (AAssert 1) (St r g names ci))))   ; $
    (else (Ok (Pair (internal.lit ci c) (St r g names ci)))))))

; A group opened at offset at (r after the (; g groups so far, names, ci): the group and the state
; after its ). (?i) inside it ends at the ).
(spec internal.parse-group : (-> Int (List (Pair Int Int)) Int (List (Pair String Int)) Bool (! [exn div] (Result (Pair internal.Ast internal.St) RegexError)))
  (prop examples (fn () (let ((ns (Cons (Pair "n" 1) (Nil))) (a (internal.lit false 97)))
    (all (fn (b) b)
      (Cons (eq (internal.parse-group 2 (internal.scalars "a)z") 3 ns false) (Ok (Pair (AGroup 4 a) (St (internal.tail-of "a)z" 2) 4 ns false))))
      (Cons (eq (internal.parse-group 2 (internal.scalars "(?i)a)a") 3 ns false) (Ok (Pair (AGroup 4 (internal.lit true 97)) (St (internal.tail-of "(?i)a)a" 6) 4 ns false))))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?:a)z") 3 ns true) (Ok (Pair (internal.lit true 97) (St (internal.tail-of "?:a)z" 4) 3 ns true))))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?<m>a)z") 3 ns false) (Ok (Pair (AGroup 4 a) (St (internal.tail-of "?<m>a)z" 6) 4 (Cons (Pair "m" 4) ns) false))))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?<m>(a))z") 3 ns false) (Ok (Pair (AGroup 4 (AGroup 5 a)) (St (internal.tail-of "?<m>(a))z" 8) 5 (Cons (Pair "m" 4) ns) false))))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?<n>a)") 3 ns false) (Err (RegexError 2 "duplicate group name n")))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?<1>a)") 3 ns false) (Err (RegexError 2 "a group name starts with a letter or _")))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?P<m>a)") 3 ns false) (Err (RegexError 2 "unsupported group: (?:…), (?<name>…) and (?i) are supported")))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?") 3 ns false) (Err (RegexError 2 "unsupported group: (?:…), (?<name>…) and (?i) are supported")))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?i") 3 ns false) (Err (RegexError 2 "missing )")))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?<ab") 3 ns false) (Err (RegexError 2 "missing > after the group name")))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?ix") 3 ns false) (Err (RegexError 2 "unsupported group: (?:…), (?<name>…) and (?i) are supported")))
      (Cons (eq (internal.parse-group 2 (internal.scalars "a") 3 ns false) (Err (RegexError 2 "missing )")))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?:a") 3 ns false) (Err (RegexError 2 "missing )")))
      (Cons (eq (internal.parse-group 2 (internal.scalars "?<m>a") 3 ns false) (Err (RegexError 2 "missing )")))
      (Nil)))))))))))))))))))))
(def internal.parse-group : (-> Int (List (Pair Int Int)) Int (List (Pair String Int)) Bool (! [exn div] (Result (Pair internal.Ast internal.St) RegexError))) (fn (at r g names ci)
  (if (internal.next-is? 63 r)   ; (?
    (let ((r2 (drop 1 r)))
      (cond
        ((internal.next-is? 58 r2)   ; (?:
          (internal.close-group at (internal.parse-alt (St (drop 1 r2) g names ci)) ci (fn (b) b)))
        ((internal.next-is? 60 r2)   ; (?<
          (match (internal.name-go at (drop 1 r2) (Nil))
            ((Err e) (Err e))
            ((Ok (Pair name r3))
              (if (any (fn (p) (match p ((Pair m _) (eq m name)))) names)
                  (internal.err at (string-append "duplicate group name " name))
                  (let ((k (+ g 1)))
                    (internal.close-group at (internal.parse-alt (St r3 k (Cons (Pair name k) names) ci)) ci (fn (b) (AGroup k b))))))))
        ((eq (map (fn (p) (match p ((Pair _ c) c))) r2) (Cons 105 (Nil))) (internal.err at "missing )"))   ; (?i at the end
        (else (internal.err at "unsupported group: (?:…), (?<name>…) and (?i) are supported"))))
    (let ((k (+ g 1)))
      (internal.close-group at (internal.parse-alt (St r k names ci)) ci (fn (b) (AGroup k b)))))))
(assume-total internal.parse-alt)
(assume-total internal.alt-rest)
(assume-total internal.parse-cat)
(assume-total internal.parse-atom)
(assume-total internal.parse-group)

; The pattern src as an AST, its group count and names (in group order), or the error.
(spec internal.parse : (-> String (! [exn] (Result (Pair internal.Ast (Pair Int (List (Pair String Int)))) RegexError)))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.parse "ab") (Ok (Pair (ACat (Cons (internal.lit false 97) (Cons (internal.lit false 98) (Nil)))) (Pair 0 (Nil)))))
    (Cons (eq (internal.parse "a|b*?") (Ok (Pair (AAlt (Cons (internal.lit false 97) (Cons (ARep 0 -1 false (internal.lit false 98)) (Nil)))) (Pair 0 (Nil)))))
    (Cons (eq (internal.parse "(?<x>a)(b)") (Ok (Pair (ACat (Cons (AGroup 1 (internal.lit false 97)) (Cons (AGroup 2 (internal.lit false 98)) (Nil)))) (Pair 2 (Cons (Pair "x" 1) (Nil))))))
    (Cons (eq (internal.parse "(?<x>a)(?<y>b)") (Ok (Pair (ACat (Cons (AGroup 1 (internal.lit false 97)) (Cons (AGroup 2 (internal.lit false 98)) (Nil)))) (Pair 2 (Cons (Pair "x" 1) (Cons (Pair "y" 2) (Nil)))))))
    (Cons (eq (internal.parse "(?i)k") (Ok (Pair (AClass false (Cons (Pair 75 75) (Cons (Pair 107 107) (Nil)))) (Pair 0 (Nil)))))
    (Cons (eq (internal.parse "k") (Ok (Pair (AClass false (Cons (Pair 107 107) (Nil))) (Pair 0 (Nil)))))
    (Cons (eq (internal.parse "[^a-c\\d]") (Ok (Pair (AClass true (Cons (Pair 48 57) (Cons (Pair 97 99) (Nil)))) (Pair 0 (Nil)))))
    (Cons (eq (internal.parse "a{2,3}") (Ok (Pair (ARep 2 3 true (internal.lit false 97)) (Pair 0 (Nil)))))
    (Cons (eq (internal.parse "a{,3}") (Ok (Pair (ACat (Cons (internal.lit false 97) (Cons (internal.lit false 123) (Cons (internal.lit false 44) (Cons (internal.lit false 51) (Cons (internal.lit false 125) (Nil))))))) (Pair 0 (Nil)))))
    (Cons (eq (internal.parse "é.") (Ok (Pair (ACat (Cons (internal.lit false 233) (Cons (AClass true (Cons (Pair 10 10) (Nil))) (Nil)))) (Pair 0 (Nil)))))
    (Cons (eq (internal.parse "") (Ok (Pair (AEmpty) (Pair 0 (Nil)))))
    (Cons (eq (internal.parse "{x") (Ok (Pair (ACat (Cons (internal.lit false 123) (Cons (internal.lit false 120) (Nil)))) (Pair 0 (Nil)))))
    (Nil))))))))))))))))
  (prop errors (fn () (all (fn (b) b) (map (fn (c) (match c ((Pair src (Pair at why))
      (eq (internal.parse src) (Err (RegexError at why))))))
    (Cons (Pair "(a" (Pair 0 "missing )"))
    (Cons (Pair "a)" (Pair 1 "unmatched )"))
    (Cons (Pair "é)" (Pair 2 "unmatched )"))
    (Cons (Pair "*a" (Pair 0 "missing argument to repetition operator"))
    (Cons (Pair "{2}" (Pair 0 "missing argument to repetition operator"))
    (Cons (Pair "a|{1,}" (Pair 2 "missing argument to repetition operator"))
    (Cons (Pair "({0,3})" (Pair 1 "missing argument to repetition operator"))
    (Cons (Pair "a**" (Pair 2 "bad repetition operator: a repetition of a repetition"))
    (Cons (Pair "a{1001}" (Pair 1 "repetition count above 1000"))
    (Cons (Pair "a{3,2}" (Pair 1 "bad repetition range: min above max"))
    (Cons (Pair "[a" (Pair 0 "missing ]"))
    (Cons (Pair "[z-a]" (Pair 1 "bad class range: start above end"))
    (Cons (Pair "[é\\w-z]" (Pair 5 "bad class range: a class escape cannot start a range"))
    (Cons (Pair "(?<x>a)(?<9>b)" (Pair 10 "a group name starts with a letter or _"))
    (Cons (Pair "a(?i" (Pair 1 "missing )"))
    (Cons (Pair "\\q" (Pair 0 "unknown escape \\q"))
    (Cons (Pair "é\\" (Pair 2 "trailing \\"))
    (Cons (Pair "(?P<x>a)" (Pair 0 "unsupported group: (?:…), (?<name>…) and (?i) are supported"))
    (Cons (Pair "(?<x>a)(?<x>b)" (Pair 7 "duplicate group name x"))
    (Cons (Pair "\\x{110000}" (Pair 0 "bad \\x{…}: not a Unicode scalar value"))
    (Nil))))))))))))))))))))))))))
(def internal.parse : (-> String (! [exn] (Result (Pair internal.Ast (Pair Int (List (Pair String Int)))) RegexError))) (fn (src)
  (match (internal.parse-alt (St (internal.scalars src) 0 (Nil) false))
    ((Err e) (Err e))
    ((Ok (Pair ast st)) (match st ((St cs g names _) (match cs
      ((Cons (Pair at _) _) (internal.err at "unmatched )"))
      ((Nil) (Ok (Pair ast (Pair g (reverse names))))))))))))

; ---------------------------------------------------------------- printing (the corpus model)

; c (0..0xFFFFFF) as 6 lowercase hex digits.
(spec internal.hex : (-> Int (! [exn] String))
  (prop reads (fn (x) (let ((v (internal.gen-scalar x)))
    (eq (fold (fn (acc ch) (+ (* acc 16) (internal.hexval (char->int ch)))) 0 (chars (internal.hex v))) v))))
  (prop examples (fn () (eq (map internal.hex (Cons 0 (Cons 1 (Cons 16 (Cons 31 (Cons 256 (Cons 511 (Cons 4096 (Cons 8191 (Cons 65536 (Cons 131071 (Cons 1048576 (Cons 2097151 (Cons 11259375 (Nil)))))))))))))))
    (Cons "000000" (Cons "000001" (Cons "000010" (Cons "00001f" (Cons "000100" (Cons "0001ff" (Cons "001000" (Cons "001fff" (Cons "010000" (Cons "01ffff" (Cons "100000" (Cons "1fffff" (Cons "abcdef" (Nil))))))))))))))))))
(def internal.hex : (-> Int (! [exn] String)) (fn (c)
  (from-chars (map (fn (p) (string-char-at (% (/ c p) 16) "0123456789abcdef"))
                   (Cons 1048576 (Cons 65536 (Cons 4096 (Cons 256 (Cons 16 (Cons 1 (Nil)))))))))))

; Scalar c as pattern text, in or out of a class: itself, or \x{…} for punctuation and controls.
(spec internal.class-char : (-> Int (! [exn] String))
  (prop parses (fn (x) (let ((v (internal.gen-scalar x)))
    (eq (internal.parse (internal.class-char v)) (Ok (Pair (internal.lit false v) (Pair 0 (Nil))))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.class-char 97) "a") (Cons (eq (internal.class-char 233) "é") (Cons (eq (internal.class-char 32) " ")
    (Cons (eq (internal.class-char 42) "\\x{00002a}") (Cons (eq (internal.class-char 31) "\\x{00001f}") (Nil))))))))))
(def internal.class-char : (-> Int (! [exn] String)) (fn (c)
  (if (if (internal.punct? c) true (< c 32)) (string-append "\\x{" (string-append (internal.hex c) "}")) (internal.text-of c))))

; A class as a bracket expression.
(spec internal.bracket : (-> Bool (List (Pair Int Int)) (! [exn] String))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.bracket false (Cons (Pair 97 99) (Cons (Pair 120 120) (Nil)))) "[a-cx]")
    (Cons (eq (internal.bracket true (Cons (Pair 45 45) (Nil))) "[^\\x{00002d}]")
    (Cons (eq (internal.bracket true (Cons (Pair 48 57) (Nil))) "[^0-9]") (Nil))))))))
(def internal.bracket : (-> Bool (List (Pair Int Int)) (! [exn] String)) (fn (neg rs)
  (string-append (if neg "[^" "[") (string-append
    (join "" (map (fn (p) (match p ((Pair a b)
      (string-append (internal.class-char a) (if (eq a b) "" (string-append "-" (internal.class-char b))))))) rs)) "]"))))

; A class (non-empty ranges) as pattern text: a single scalar, ., or a bracket expression.
(spec internal.print-class : (-> Bool (List (Pair Int Int)) (! [exn] String))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.print-class false (Cons (Pair 97 97) (Nil))) "a")
    (Cons (eq (internal.print-class true (Cons (Pair 97 97) (Nil))) "[^a]")
    (Cons (eq (internal.print-class false (Cons (Pair 97 98) (Nil))) "[a-b]")
    (Cons (eq (internal.print-class true (Cons (Pair 10 10) (Nil))) ".")
    (Cons (eq (internal.print-class false (Cons (Pair 10 10) (Nil))) "\\x{00000a}")
    (Cons (eq (internal.print-class true (Cons (Pair 10 11) (Nil))) "[^\\x{00000a}-\\x{00000b}]")
    (Cons (eq (internal.print-class true (Cons (Pair 9 10) (Nil))) "[^\\x{000009}-\\x{00000a}]")
    (Cons (eq (internal.print-class false (Cons (Pair 97 97) (Cons (Pair 99 99) (Nil)))) "[ac]")
    (Nil)))))))))))))
(def internal.print-class : (-> Bool (List (Pair Int Int)) (! [exn] String)) (fn (neg rs)
  (match rs
    ((Cons (Pair a _) (Nil)) (cond
      ((not (eq rs (Cons (Pair a a) (Nil)))) (internal.bracket neg rs))
      ((not neg) (internal.class-char a))
      ((eq a 10) ".")
      (else (internal.bracket neg rs))))
    (_ (internal.bracket neg rs)))))

; A repetition's operator: *, +, ?, {m}, {m,} or {m,n}, then ? when lazy.
(spec internal.print-op : (-> Int Int Bool (! [] String))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.print-op 0 -1 true) "*") (Cons (eq (internal.print-op 1 -1 true) "+") (Cons (eq (internal.print-op 0 1 true) "?")
    (Cons (eq (internal.print-op 2 -1 true) "{2,}") (Cons (eq (internal.print-op 0 -1 false) "*?") (Cons (eq (internal.print-op 1 1 true) "{1}")
    (Cons (eq (internal.print-op 0 0 false) "{0}?") (Cons (eq (internal.print-op 0 2 true) "{0,2}") (Cons (eq (internal.print-op 1 2 true) "{1,2}")
    (Cons (eq (internal.print-op 2 1 true) "{2,1}") (Nil)))))))))))))))
(def internal.print-op : (-> Int Int Bool (! [] String)) (fn (lo hi greedy)
  (string-append (cond
      ((if (eq lo 0) (eq hi -1) false) "*")
      ((if (eq lo 1) (eq hi -1) false) "+")
      ((if (eq lo 0) (eq hi 1) false) "?")
      ((eq hi -1) (string-append "{" (string-append (show lo) ",}")))
      (else (string-append "{" (string-append (show lo) (if (eq lo hi) "}" (string-append "," (string-append (show hi) "}")))))))
    (if greedy "" "?"))))

; A parsed pattern as pattern text that parses back to it (classes non-empty, a concatenation of
; two or more nodes none of which is a concatenation or empty, an alternation of two or more).
(spec internal.print-ast : (-> internal.Ast (! [exn] String))
  ; a few shapes parse back
  (prop parses (fn (x y) (let ((a (internal.lit false (internal.gen-scalar x))) (b (AClass true (Cons (Pair 48 (+ 48 (abs (% y 9)))) (Nil))))
                               (ast (ACat (Cons (AGroup 1 (AAlt (Cons a (Cons (ARep 0 -1 false b) (Nil))))) (Cons (ARep 2 (+ 2 (abs (% y 3))) true (ACat (Cons a (Cons (AAssert 2) (Nil))))) (Nil))))))
    (eq (internal.parse (internal.print-ast ast)) (Ok (Pair ast (Pair 1 (Nil))))))))
  (prop examples (fn () (let ((a (internal.lit false 97)) (b (internal.lit false 98)))
    (all (fn (x) x)
      (Cons (eq (internal.print-ast (AEmpty)) "(?:)")
      (Cons (eq (internal.print-ast (AAssert 0)) "^") (Cons (eq (internal.print-ast (AAssert 1)) "$") (Cons (eq (internal.print-ast (AAssert 2)) "\\b")
      (Cons (eq (internal.print-ast (ACat (Cons a (Cons (AAlt (Cons a (Cons b (Nil)))) (Cons b (Nil)))))) "a(?:a|b)b")
      (Cons (eq (internal.print-ast (AAlt (Cons a (Cons (ACat (Cons a (Cons b (Nil)))) (Cons (AEmpty) (Nil)))))) "a|ab|(?:)")
      (Cons (eq (internal.print-ast (ARep 0 -1 true a)) "a*")
      (Cons (eq (internal.print-ast (ARep 1 -1 false (AGroup 1 a))) "(a)+?")
      (Cons (eq (internal.print-ast (ARep 0 1 true (ACat (Cons a (Cons b (Nil)))))) "(?:ab)?")
      (Cons (eq (internal.print-ast (ARep 2 3 true (AAssert 0))) "(?:^){2,3}")
      (Cons (eq (internal.print-ast (AGroup 1 (AAlt (Cons a (Cons b (Nil)))))) "(a|b)")
      (Nil)))))))))))))))))
(def internal.print-ast : (-> internal.Ast (! [exn] String)) (fn (a) (match a
  ((AEmpty) "(?:)")
  ((AClass neg rs) (internal.print-class neg rs))
  ((AAssert k) (cond ((eq k 0) "^") ((eq k 1) "$") (else "\\b")))
  ((ACat xs) (internal.print-items "" xs))
  ((AAlt xs) (internal.print-items "|" xs))
  ((ARep lo hi greedy x) (string-append
    (match x
      ((AClass _ _) (internal.print-ast x))
      ((AGroup _ _) (internal.print-ast x))
      (_ (string-append "(?:" (string-append (internal.print-ast x) ")"))))
    (internal.print-op lo hi greedy)))
  ((AGroup _ x) (string-append "(" (string-append (internal.print-ast x) ")"))))))
; The nodes of a concatenation (sep "") or an alternation (sep "|"), joined by sep; inside a
; concatenation an alternation is bracketed.
(spec internal.print-items : (-> String (List internal.Ast) (! [exn] String))
  (prop examples (fn () (let ((a (internal.lit false 97)) (b (internal.lit false 98)))
    (all (fn (x) x)
      (Cons (eq (internal.print-items "" (Cons (AAlt (Cons a (Cons b (Nil)))) (Cons a (Nil)))) "(?:a|b)a")
      (Cons (eq (internal.print-items "|" (Cons a (Cons b (Cons a (Nil))))) "a|b|a")
      (Cons (eq (internal.print-items "|" (Cons (AAlt (Cons a (Cons b (Nil)))) (Nil))) "a|b")
      (Cons (eq (internal.print-items "" (Nil)) "")
      (Nil))))))))))
(def internal.print-items : (-> String (List internal.Ast) (! [exn] String)) (fn (sep xs) (match xs
  ((Nil) "")
  ((Cons x r) (string-append
    (match x ((AAlt _) (if (eq sep "") (string-append "(?:" (string-append (internal.print-ast x) ")")) (internal.print-ast x))) (_ (internal.print-ast x)))
    (match r ((Nil) "") ((Cons _ _) (string-append sep (internal.print-items sep r)))))))))

; ---------------------------------------------------------------- the program

; IClass consumes one scalar in (or, negated, outside) its ranges; ISplit tries its first target
; first; ISave records the position in a slot (2g and 2g+1 are group g's start and end); IAssert
; as AAssert.
(data internal.Inst
  (IClass Bool (List (Pair Int Int)))
  (ISplit Int Int)
  (IJmp Int)
  (ISave Int)
  (IAssert Int)
  (IMatch))
; A balanced binary tree of the values at 0..k-1: a TNode holds the first index of its right
; half. The program (pc -> instruction) and the VM's visited set (62 pcs a word) are trees: a
; pure lookup in log steps, with Int comparisons only.
(data (internal.Tree a) (TLeaf a) (TNode Int (internal.Tree a) (internal.Tree a)))

; A compiled pattern: its source, group count, names (group order), program (pc -> instruction),
; an empty visited set sized for it, and whether it is anchored at the start (^ first). Opaque
; (L1): eq and show see the source.
(data Regex (opaque) (canonical-via regex-source)
  (RegexOf String Int (List (Pair String Int)) (internal.Tree internal.Inst) (internal.Tree Int) Bool))
; A match: the subject, its start and end, every group's (start end) from group 0 (None when the
; group did not take part), and the names.
(data Match (opaque) (MatchOf String Int Int (List (Option (Pair Int Int))) (List (Pair String Int))))

(def internal.max-states : Int 10000)

; Sizes saturate here, so (x{1000}){1000}… cannot overflow while being measured.
(spec internal.cap : (-> Int (! [] Int))
  (prop examples (fn () (eq (map internal.cap (Cons 0 (Cons 7 (Cons 1000000 (Cons 1000001 (Cons 4611686018427387903 (Nil)))))))
                            (Cons 0 (Cons 7 (Cons 1000000 (Cons 1000000 (Cons 1000000 (Nil))))))))))
(def internal.cap : (-> Int (! [] Int)) (fn (s) (min s 1000000)))

; The number of instructions a node compiles to. (The parser builds an AAlt of two or more
; alternatives, hence the -2: each alternative but the last adds a split and a jump.)
(spec internal.size : (-> internal.Ast (! [] Int))
  ; as many as emit gives, for a few shapes
  (prop emits (fn (x y z) (let ((a (internal.lit false (internal.gen-scalar x))) (lo (abs (% y 4))) (k (abs (% z 3)))
      (ast (ACat (Cons (ARep lo (+ lo k) (eq (% y 2) 0) (AAlt (Cons a (Cons (AGroup 1 (ARep 0 -1 (eq k 1) a)) (Cons (AEmpty) (Nil))))))
                 (Cons (AAssert 0) (Cons (ARep k -1 false (ACat (Cons a (Cons a (Nil))))) (Nil)))))))
    (eq (length (internal.emit 0 ast (Nil))) (internal.size ast)))))
  (prop examples (fn () (let ((a (internal.lit false 97)))
    (let ((big (ARep 1000 1000 true (ARep 1000 1000 true (ARep 2 2 true a)))))
      (eq (map internal.size
            (Cons (AEmpty) (Cons a (Cons (AAssert 2) (Cons (ACat (Nil)) (Cons (ACat (Cons a (Cons (AAssert 0) (Nil))))
            (Cons (AAlt (Cons a (Cons a (Nil)))) (Cons (AAlt (Cons a (Cons (AEmpty) (Cons a (Nil)))))
            (Cons (ARep 0 -1 true a) (Cons (ARep 1 -1 true a) (Cons (ARep 0 1 true a) (Cons (ARep 2 4 true a) (Cons (ARep 3 -1 true a) (Cons (ARep 0 -1 true (AEmpty))
            (Cons (ARep 0 0 true a) (Cons (ARep 3 3 true a) (Cons (AGroup 1 a)
            (Cons (ARep 1000 1000 true (ARep 1000 1000 true a)) (Cons big (Cons (AGroup 1 big)
            (Cons (ACat (Cons big (Cons a (Nil)))) (Cons (AAlt (Cons big (Cons a (Nil)))) (Nil)))))))))))))))))))))))
          (Cons 0 (Cons 1 (Cons 1 (Cons 0 (Cons 2 (Cons 4 (Cons 6 (Cons 3 (Cons 2 (Cons 2 (Cons 6 (Cons 4 (Cons 2 (Cons 0 (Cons 3 (Cons 3
            (Cons 1000000 (Cons 1000000 (Cons 1000000 (Cons 1000000 (Cons 1000000 (Nil))))))))))))))))))))))))))))
(def internal.size : (-> internal.Ast (! [] Int)) (fn (a) (match a
  ((AEmpty) 0)
  ((AClass _ _) 1)
  ((AAssert _) 1)
  ((ACat xs) (internal.cap (internal.size-all 0 xs)))
  ((AAlt xs) (internal.cap (- (internal.size-all 2 xs) 2)))
  ((ARep lo hi _ x) (let ((s (internal.size x)))
    (internal.cap (+ (* lo s) (if (< hi 0) (if (> lo 0) 1 (+ s 2)) (* (- hi lo) (+ s 1)))))))
  ((AGroup _ x) (internal.cap (+ 2 (internal.size x)))))))
; The sizes of xs, each plus k (an alternative's split and jump).
(spec internal.size-all : (-> Int (List internal.Ast) (! [] Int))
  (prop examples (fn () (let ((a (internal.lit false 97)) (big (ARep 1000 1000 true (ARep 1000 1000 true (internal.lit false 97)))))
    (eq (map (fn (p) (match p ((Pair k xs) (internal.size-all k xs))))
          (Cons (Pair 2 (Nil)) (Cons (Pair 0 (Cons a (Cons (AGroup 1 a) (Nil)))) (Cons (Pair 2 (Cons a (Cons (AGroup 1 a) (Nil))))
          (Cons (Pair 0 (Cons big (Cons big (Cons big (Nil))))) (Nil))))))
        (Cons 0 (Cons 4 (Cons 8 (Cons 3000000 (Nil))))))))))
(def internal.size-all : (-> Int (List internal.Ast) (! [] Int)) (fn (k xs) (match xs
  ((Nil) 0)
  ((Cons x r) (+ (+ k (internal.size x)) (internal.size-all k r))))))

(spec internal.split : (-> Bool Int Int (! [] internal.Inst))
  (prop examples (fn () (if (eq (internal.split true 1 2) (ISplit 1 2)) (eq (internal.split false 1 2) (ISplit 2 1)) false))))
(def internal.split : (-> Bool Int Int (! [] internal.Inst)) (fn (greedy a b) (if greedy (ISplit a b) (ISplit b a))))

; Program fragments for the specs: the class of scalar c.
(def internal.ic : (-> Int (! [] internal.Inst)) (fn (c) (IClass false (Cons (Pair c c) (Nil)))))

; The instructions of a placed at pc (jump targets are absolute), consed onto acc in reverse (the
; program is built backwards and reversed once).
(spec internal.emit : (-> Int internal.Ast (List internal.Inst) (! [div] (List internal.Inst)))
  (prop examples (fn () (let ((a (internal.lit false 97)) (b (internal.lit false 98)) (c (internal.lit false 99))
                              (ia (internal.ic 97)) (ib (internal.ic 98)) (ic (internal.ic 99)) (e (fn (pc x) (reverse (internal.emit pc x (Nil))))))
    (all (fn (x) x)
      (Cons (eq (e 3 (AEmpty)) (Nil))
      (Cons (eq (e 3 a) (Cons ia (Nil)))
      (Cons (eq (internal.emit 3 a (Cons (IMatch) (Nil))) (Cons ia (Cons (IMatch) (Nil))))
      (Cons (eq (e 3 (AAssert 1)) (Cons (IAssert 1) (Nil)))
      (Cons (eq (e 3 (ACat (Cons a (Cons b (Nil))))) (Cons ia (Cons ib (Nil))))
      (Cons (eq (e 1 (AAlt (Cons a (Cons b (Nil))))) (Cons (ISplit 2 4) (Cons ia (Cons (IJmp 5) (Cons ib (Nil))))))
      (Cons (eq (e 0 (AAlt (Cons a (Cons b (Cons c (Nil))))))
                (Cons (ISplit 1 3) (Cons ia (Cons (IJmp 7) (Cons (ISplit 4 6) (Cons ib (Cons (IJmp 7) (Cons ic (Nil)))))))))
      (Cons (eq (e 2 (ARep 0 -1 true a)) (Cons (ISplit 3 5) (Cons ia (Cons (IJmp 2) (Nil)))))
      (Cons (eq (e 2 (ARep 0 -1 false a)) (Cons (ISplit 5 3) (Cons ia (Cons (IJmp 2) (Nil)))))
      (Cons (eq (e 0 (ARep 1 -1 true a)) (Cons ia (Cons (ISplit 0 2) (Nil))))
      (Cons (eq (e 0 (ARep 2 4 true a)) (Cons ia (Cons ia (Cons (ISplit 3 6) (Cons ia (Cons (ISplit 5 6) (Cons ia (Nil))))))))
      (Cons (eq (e 0 (ARep 0 2 false a)) (Cons (ISplit 4 1) (Cons ia (Cons (ISplit 4 3) (Cons ia (Nil))))))
      (Cons (eq (e 0 (ARep 0 0 true a)) (Nil))
      (Cons (eq (e 0 (ARep 2 2 true (ACat (Cons a (Cons b (Nil)))))) (Cons ia (Cons ib (Cons ia (Cons ib (Nil))))))
      (Cons (eq (e 4 (AGroup 2 (ACat (Cons a (Cons b (Nil)))))) (Cons (ISave 4) (Cons ia (Cons ib (Cons (ISave 5) (Nil))))))
      (Cons (eq (e 4 (AGroup 1 (ARep 0 -1 true a))) (Cons (ISave 2) (Cons (ISplit 6 8) (Cons ia (Cons (IJmp 5) (Cons (ISave 3) (Nil)))))))
      (Cons (eq (e 0 (ACat (Cons (ARep 0 1 true a) (Cons (AAlt (Cons b (Cons c (Nil)))) (Nil)))))
                (Cons (ISplit 1 2) (Cons ia (Cons (ISplit 3 5) (Cons ib (Cons (IJmp 6) (Cons ic (Nil))))))))
      (Nil)))))))))))))))))))))))
(def internal.emit : (-> Int internal.Ast (List internal.Inst) (! [div] (List internal.Inst))) (fn (pc a acc) (match a
  ((AEmpty) acc)
  ((AClass neg rs) (Cons (IClass neg rs) acc))
  ((AAssert k) (Cons (IAssert k) acc))
  ((ACat xs) (internal.emit-cat pc xs acc))
  ((AAlt xs) (internal.emit-alt pc xs acc))
  ((ARep lo hi greedy x) (internal.emit-rep pc lo hi greedy x acc))
  ((AGroup g x) (Cons (ISave (+ 1 (* 2 g))) (internal.emit (+ pc 1) x (Cons (ISave (* 2 g)) acc)))))))

(spec internal.emit-cat : (-> Int (List internal.Ast) (List internal.Inst) (! [div] (List internal.Inst)))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.emit-cat 5 (Nil) (Cons (IMatch) (Nil))) (Cons (IMatch) (Nil)))
    (Cons (eq (reverse (internal.emit-cat 5 (Cons (ARep 0 -1 true (internal.lit false 97)) (Cons (ARep 0 1 true (internal.lit false 98)) (Nil))) (Nil)))
              (Cons (ISplit 6 8) (Cons (internal.ic 97) (Cons (IJmp 5) (Cons (ISplit 9 10) (Cons (internal.ic 98) (Nil)))))))
    (Nil)))))))
(def internal.emit-cat : (-> Int (List internal.Ast) (List internal.Inst) (! [div] (List internal.Inst))) (fn (pc xs acc) (match xs
  ((Nil) acc)
  ((Cons x r) (internal.emit-cat (+ pc (internal.size x)) r (internal.emit pc x acc))))))

; a|b|c: split a (rest); a; jmp end; then the rest the same way, the last alternative bare (an
; AAlt holds two or more alternatives).
(spec internal.emit-alt : (-> Int (List internal.Ast) (List internal.Inst) (! [div] (List internal.Inst)))
  (prop examples (fn () (let ((a (AGroup 1 (internal.lit false 97))) (b (internal.lit false 98)))
    (all (fn (x) x)
      (Cons (eq (internal.emit-alt 5 (Nil) (Cons (IMatch) (Nil))) (Cons (IMatch) (Nil)))
      (Cons (eq (internal.emit-alt 5 (Cons b (Nil)) (Cons (IMatch) (Nil))) (Cons (internal.ic 98) (Cons (IMatch) (Nil))))
      (Cons (eq (reverse (internal.emit-alt 0 (Cons (ARep 0 -1 true b) (Cons b (Nil))) (Nil)))
                (Cons (ISplit 1 5) (Cons (ISplit 2 4) (Cons (internal.ic 98) (Cons (IJmp 1) (Cons (IJmp 6) (Cons (internal.ic 98) (Nil))))))))
      (Cons (eq (reverse (internal.emit-alt 5 (Cons a (Cons (AEmpty) (Cons b (Nil)))) (Nil)))
                (Cons (ISplit 6 10) (Cons (ISave 2) (Cons (internal.ic 97) (Cons (ISave 3) (Cons (IJmp 13)
                (Cons (ISplit 11 12) (Cons (IJmp 13) (Cons (internal.ic 98) (Nil))))))))))
      (Nil))))))))))
(def internal.emit-alt : (-> Int (List internal.Ast) (List internal.Inst) (! [div] (List internal.Inst))) (fn (pc xs acc) (match xs
  ((Nil) acc)
  ((Cons x r) (match r
    ((Nil) (internal.emit pc x acc))
    ((Cons _ _) (let ((sx (internal.size x)) (end (+ pc (internal.size (AAlt xs)))))
      (internal.emit-alt (+ pc (+ 2 sx)) r
        (Cons (IJmp end) (internal.emit (+ pc 1) x (Cons (ISplit (+ pc 1) (+ pc (+ 2 sx))) acc)))))))))))

; Whether a can match the empty string.
(spec internal.nullable? : (-> internal.Ast (! [] Bool))
  (prop examples (fn () (let ((a (internal.lit false 97)))
    (eq (map internal.nullable?
          (Cons (AEmpty) (Cons a (Cons (AAssert 0) (Cons (ACat (Cons (AAssert 1) (Cons (AEmpty) (Nil)))) (Cons (ACat (Cons (AEmpty) (Cons a (Nil))))
          (Cons (AAlt (Cons a (Cons (AEmpty) (Nil)))) (Cons (AAlt (Cons a (Cons a (Nil)))) (Cons (ARep 0 3 true a) (Cons (ARep 1 -1 true a)
          (Cons (ARep 2 -1 true (AAssert 2)) (Cons (AGroup 1 a) (Cons (AGroup 1 (AEmpty)) (Nil))))))))))))))
        (Cons true (Cons false (Cons true (Cons true (Cons false (Cons true (Cons false (Cons true (Cons false (Cons true (Cons false (Cons true (Nil))))))))))))))))))
(def internal.nullable? : (-> internal.Ast (! [] Bool)) (fn (a) (match a
  ((AEmpty) true)
  ((AClass _ _) false)
  ((AAssert _) true)
  ((ACat xs) (internal.all-nullable? xs))
  ((AAlt xs) (internal.any-nullable? xs))
  ((ARep lo _ _ x) (if (eq lo 0) true (internal.nullable? x)))
  ((AGroup _ x) (internal.nullable? x)))))
; Whether every node of xs can match the empty string.
(spec internal.all-nullable? : (-> (List internal.Ast) (! [] Bool))
  (prop examples (fn () (let ((a (internal.lit false 97)))
    (eq (map internal.all-nullable? (Cons (Nil) (Cons (Cons (AEmpty) (Cons (AEmpty) (Nil))) (Cons (Cons a (Cons (AEmpty) (Nil))) (Cons (Cons (AEmpty) (Cons a (Nil))) (Nil))))))
        (Cons true (Cons true (Cons false (Cons false (Nil))))))))))
(def internal.all-nullable? : (-> (List internal.Ast) (! [] Bool)) (fn (xs) (match xs
  ((Nil) true)
  ((Cons x r) (if (internal.nullable? x) (internal.all-nullable? r) false)))))
; Whether some node of xs can match the empty string.
(spec internal.any-nullable? : (-> (List internal.Ast) (! [] Bool))
  (prop examples (fn () (let ((a (internal.lit false 97)))
    (eq (map internal.any-nullable? (Cons (Nil) (Cons (Cons a (Cons a (Nil))) (Cons (Cons a (Cons (AEmpty) (Nil))) (Cons (Cons (AEmpty) (Cons a (Nil))) (Nil))))))
        (Cons false (Cons false (Cons true (Cons true (Nil))))))))))
(def internal.any-nullable? : (-> (List internal.Ast) (! [] Bool)) (fn (xs) (match xs
  ((Nil) false)
  ((Cons x r) (if (internal.nullable? x) true (internal.any-nullable? r))))))

; x{lo,hi}, as Go compiles it (Go's simplify, then its compiler): bounded, lo copies and hi - lo
; nested optionals that all skip to the same end (x{2,4} is xx(?:x(?:x)?)?); unbounded, lo - 1
; copies and then x+ (x; split back to x or out), or for lo = 0 x* (L: split body out; body;
; jmp L), or (?:x+)? when x can match the empty string (Go issue 46123). So an iteration that
; matches the empty string is taken once and ends the loop: the split's way back finds x's
; first instruction already visited at that position.
(spec internal.emit-rep : (-> Int Int Int Bool internal.Ast (List internal.Inst) (! [div] (List internal.Inst)))
  (prop examples (fn () (let ((a (ACat (Cons (internal.lit false 97) (Cons (internal.lit false 98) (Nil))))) (ia (internal.ic 97)) (ib (internal.ic 98))
                              (alt (AAlt (Cons (internal.lit false 97) (Cons (internal.lit false 98) (Nil)))))
                              (opt (ARep 0 1 true (internal.lit false 97))) (ia2 (internal.ic 97)))
    (all (fn (x) x)
      (Cons (eq (internal.emit-rep 3 0 0 true a (Cons (IMatch) (Nil))) (Cons (IMatch) (Nil)))
      (Cons (eq (reverse (internal.emit-rep 2 0 -1 true (internal.lit false 97) (Nil))) (Cons (ISplit 3 5) (Cons ia (Cons (IJmp 2) (Nil)))))
      (Cons (eq (reverse (internal.emit-rep 3 2 -1 false a (Nil))) (Cons ia (Cons ib (Cons ia (Cons ib (Cons (ISplit 8 5) (Nil)))))))
      (Cons (eq (reverse (internal.emit-rep 3 0 -1 true opt (Nil))) (Cons (ISplit 4 7) (Cons (ISplit 5 6) (Cons ia2 (Cons (ISplit 4 7) (Nil))))))
      (Cons (eq (reverse (internal.emit-rep 3 0 -1 false opt (Nil))) (Cons (ISplit 7 4) (Cons (ISplit 5 6) (Cons ia2 (Cons (ISplit 7 4) (Nil))))))
      (Cons (eq (reverse (internal.emit-rep 3 3 -1 true (internal.lit false 97) (Nil))) (Cons ia2 (Cons ia2 (Cons ia2 (Cons (ISplit 5 7) (Nil))))))
      (Cons (eq (reverse (internal.emit-rep 5 2 -1 true alt (Nil)))
                (Cons (ISplit 6 8) (Cons ia (Cons (IJmp 9) (Cons ib (Cons (ISplit 10 12) (Cons ia (Cons (IJmp 13) (Cons ib (Cons (ISplit 9 14) (Nil)))))))))))
      (Cons (eq (reverse (internal.emit-rep 3 0 -1 true alt (Nil)))
                (Cons (ISplit 4 9) (Cons (ISplit 5 7) (Cons ia (Cons (IJmp 8) (Cons ib (Cons (IJmp 3) (Nil))))))))
      (Cons (eq (reverse (internal.emit-rep 3 1 3 true a (Nil)))
                (Cons ia (Cons ib (Cons (ISplit 6 11) (Cons ia (Cons ib (Cons (ISplit 9 11) (Cons ia (Cons ib (Nil))))))))))
      (Cons (eq (reverse (internal.emit-rep 3 2 3 true alt (Nil)))
                (Cons (ISplit 4 6) (Cons ia (Cons (IJmp 7) (Cons ib (Cons (ISplit 8 10) (Cons ia (Cons (IJmp 11) (Cons ib
                (Cons (ISplit 12 16) (Cons (ISplit 13 15) (Cons ia (Cons (IJmp 16) (Cons ib (Nil)))))))))))))))
      (Cons (eq (reverse (internal.emit-rep 3 1 -1 false alt (Nil)))
                (Cons (ISplit 4 6) (Cons ia (Cons (IJmp 7) (Cons ib (Cons (ISplit 8 3) (Nil)))))))
      (Nil)))))))))))))))))
(def internal.emit-rep : (-> Int Int Int Bool internal.Ast (List internal.Inst) (! [div] (List internal.Inst))) (fn (pc lo hi greedy x acc)
  (let ((sx (internal.size x)))
    (cond
      ((>= hi 0) (if (> lo 0) (internal.emit-rep (+ pc sx) (- lo 1) (- hi 1) greedy x (internal.emit pc x acc))
                     (internal.emit-opt pc hi greedy x (+ pc (* hi (+ sx 1))) acc)))
      ((> lo 1) (internal.emit-rep (+ pc sx) (- lo 1) hi greedy x (internal.emit pc x acc)))
      ((eq lo 1) (Cons (internal.split greedy pc (+ pc (+ sx 1))) (internal.emit pc x acc)))
      ((internal.nullable? x) (let ((loop (internal.split greedy (+ pc 1) (+ pc (+ sx 2)))))
        (Cons loop (internal.emit (+ pc 1) x (Cons loop acc)))))
      (else (Cons (IJmp pc) (internal.emit (+ pc 1) x (Cons (internal.split greedy (+ pc 1) (+ pc (+ sx 2))) acc))))))))

; k nested optionals of x at pc, each skipping to end.
(spec internal.emit-opt : (-> Int Int Bool internal.Ast Int (List internal.Inst) (! [div] (List internal.Inst)))
  (prop examples (fn () (let ((a (internal.lit false 97)) (ia (internal.ic 97)) (m (Cons (IMatch) (Nil))))
    (all (fn (x) x)
      (Cons (eq (internal.emit-opt 3 0 true a 9 m) m)
      (Cons (eq (internal.emit-opt 3 -1 true a 9 m) m)
      (Cons (eq (internal.emit-opt 3 1 true a 9 m) (Cons ia (Cons (ISplit 4 9) m)))
      (Cons (eq (reverse (internal.emit-opt 3 2 false (AGroup 1 a) 11 (Nil)))
                (Cons (ISplit 11 4) (Cons (ISave 2) (Cons ia (Cons (ISave 3) (Cons (ISplit 11 8) (Cons (ISave 2) (Cons ia (Cons (ISave 3) (Nil))))))))))
      (Cons (eq (reverse (internal.emit-opt 3 2 true (ARep 0 -1 true a) 11 (Nil)))
                (Cons (ISplit 4 11) (Cons (ISplit 5 7) (Cons ia (Cons (IJmp 4) (Cons (ISplit 8 11) (Cons (ISplit 9 11) (Cons ia (Cons (IJmp 8) (Nil))))))))))
      (Nil)))))))))))
(def internal.emit-opt : (-> Int Int Bool internal.Ast Int (List internal.Inst) (! [div] (List internal.Inst))) (fn (pc k greedy x end acc)
  (if (<= k 0) acc
    (internal.emit-opt (+ pc (+ 1 (internal.size x))) (- k 1) greedy x end
      (internal.emit (+ pc 1) x (Cons (internal.split greedy (+ pc 1) end) acc))))))
; total (emit, emit-cat, emit-alt, emit-rep, emit-opt, one group): emit recurses into strict
; subtrees; emit-rep and emit-opt count lo and k down to 0 over the same subtree.
(assume-total internal.emit)
(assume-total internal.emit-cat)
(assume-total internal.emit-alt)
(assume-total internal.emit-rep)
(assume-total internal.emit-opt)

; The whole program: slot 0 and 1 are the match's span.
(spec internal.program : (-> internal.Ast (! [] (List internal.Inst)))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.program (internal.lit false 97)) (Cons (ISave 0) (Cons (internal.ic 97) (Cons (ISave 1) (Cons (IMatch) (Nil))))))
    (Cons (eq (internal.program (AEmpty)) (Cons (ISave 0) (Cons (ISave 1) (Cons (IMatch) (Nil)))))
    (Cons (eq (internal.program (ARep 0 -1 true (internal.lit false 97)))
              (Cons (ISave 0) (Cons (ISplit 2 4) (Cons (internal.ic 97) (Cons (IJmp 1) (Cons (ISave 1) (Cons (IMatch) (Nil))))))))
    (Cons (eq (internal.program (AGroup 1 (internal.lit false 97))) (Cons (ISave 0) (Cons (ISave 2) (Cons (internal.ic 97) (Cons (ISave 3) (Cons (ISave 1) (Cons (IMatch) (Nil))))))))
    (Nil)))))))))
(def internal.program : (-> internal.Ast (! [] (List internal.Inst))) (fn (ast)
  (reverse (Cons (IMatch) (Cons (ISave 1) (internal.emit 1 ast (Cons (ISave 0) (Nil))))))))

; ---------------------------------------------------------------- the Pike VM

; The tree of the first k (at least 1) of xs at indexes lo.., d filling in past the end of xs,
; and the rest of xs.
(spec internal.build : (forall (a) (-> Int Int a (List a) (! [exn div] (Pair (internal.Tree a) (List a)))))
  (prop reads (fn (k xs) (let ((n (+ 1 (abs (% k 40)))))
    (match (internal.build 0 n -1 xs) ((Pair t r)
      (if (eq r (drop n xs))
          (eq (map (fn (i) (internal.get i t)) (range 0 n)) (map (fn (i) (unwrap-or -1 (nth i xs))) (range 0 n)))
          false))))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.build 0 1 0 (Cons 5 (Cons 6 (Nil)))) (Pair (TLeaf 5) (Cons 6 (Nil))))
    (Cons (eq (internal.build 0 1 0 (Nil)) (Pair (TLeaf 0) (Nil)))
    (Cons (eq (internal.build 4 3 0 (Cons 5 (Cons 6 (Cons 7 (Nil))))) (Pair (TNode 5 (TLeaf 5) (TNode 6 (TLeaf 6) (TLeaf 7))) (Nil)))
    (Cons (eq (internal.build 0 4 9 (Cons 5 (Nil))) (Pair (TNode 2 (TNode 1 (TLeaf 5) (TLeaf 9)) (TNode 3 (TLeaf 9) (TLeaf 9))) (Nil)))
    (Nil)))))))))
; total: k falls on every call (to k/2 and k - k/2, both below k for k >= 2), and k <= 1 returns.
(def internal.build : (forall (a) (-> Int Int a (List a) (! [exn div] (Pair (internal.Tree a) (List a))))) (fn (lo k d xs)
  (if (<= k 1)
      (match xs ((Cons x r) (Pair (TLeaf x) r)) ((Nil) (Pair (TLeaf d) xs)))
      (let ((h (/ k 2)))
        (match (internal.build lo h d xs) ((Pair l r1)
          (match (internal.build (+ lo h) (- k h) d r1) ((Pair r r2)
            (Pair (TNode (+ lo h) l r) r2)))))))))
(assume-total internal.build)

; The value at index i (i in range; else the nearest end's).
(spec internal.get : (forall (a) (-> Int (internal.Tree a) (! [] a)))
  (prop examples (fn () (let ((t (TNode 2 (TNode 1 (TLeaf 10) (TLeaf 11)) (TNode 3 (TLeaf 12) (TLeaf 13)))))
    (eq (map (fn (i) (internal.get i t)) (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Nil))))))
        (Cons 10 (Cons 11 (Cons 12 (Cons 13 (Nil))))))))))
(def internal.get : (forall (a) (-> Int (internal.Tree a) (! [] a))) (fn (i t) (match t
  ((TLeaf x) x)
  ((TNode mid l r) (if (< i mid) (internal.get i l) (internal.get i r))))))

; t with the value at index i replaced by x.
(spec internal.put : (forall (a) (-> Int a (internal.Tree a) (! [] (internal.Tree a))))
  ; the value at i is x, and every other index keeps its value
  (prop replaces (fn (k i x) (let ((n (+ 1 (abs (% k 40)))))
    (let ((at (abs (% i n))) (t (match (internal.build 0 n 0 (range 0 n)) ((Pair t _) t))))
      (eq (map (fn (j) (internal.get j (internal.put at x t))) (range 0 n)) (map (fn (j) (if (eq j at) x j)) (range 0 n)))))))
  (prop examples (fn () (let ((t (TNode 2 (TNode 1 (TLeaf 10) (TLeaf 11)) (TNode 3 (TLeaf 12) (TLeaf 13)))))
    (all (fn (x) x)
      (Cons (eq (internal.put 1 7 t) (TNode 2 (TNode 1 (TLeaf 10) (TLeaf 7)) (TNode 3 (TLeaf 12) (TLeaf 13))))
      (Cons (eq (internal.put 2 7 t) (TNode 2 (TNode 1 (TLeaf 10) (TLeaf 11)) (TNode 3 (TLeaf 7) (TLeaf 13))))
      (Cons (eq (internal.put 0 7 t) (TNode 2 (TNode 1 (TLeaf 7) (TLeaf 11)) (TNode 3 (TLeaf 12) (TLeaf 13))))
      (Cons (eq (internal.put 3 7 t) (TNode 2 (TNode 1 (TLeaf 10) (TLeaf 11)) (TNode 3 (TLeaf 12) (TLeaf 7))))
      (Cons (eq (internal.put 0 7 (TLeaf 1)) (TLeaf 7))
      (Nil)))))))))))
(def internal.put : (forall (a) (-> Int a (internal.Tree a) (! [] (internal.Tree a)))) (fn (i x t) (match t
  ((TLeaf _) (TLeaf x))
  ((TNode mid l r) (if (< i mid) (TNode mid (internal.put i x l) r) (TNode mid l (internal.put i x r)))))))

; An empty visited set for a program of size pcs (62 a word).
(spec internal.no-pcs : (-> Int (! [exn] (internal.Tree Int)))
  ; a visited pc is the only one seen
  (prop marks (fn (k p q) (let ((size (+ 3 (abs (% k 300)))) (a (abs (% p size))) (b (abs (% q size))))
    (match (internal.visit a (internal.no-pcs size))
      ((Some t) (eq (is-some (internal.visit b t)) (not (eq a b))))
      ((None) false)))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.no-pcs 3) (TLeaf 0))
    (Cons (eq (internal.no-pcs 62) (TLeaf 0))
    (Cons (eq (internal.no-pcs 63) (TNode 1 (TLeaf 0) (TLeaf 0)))
    (Cons (eq (internal.no-pcs 124) (TNode 1 (TLeaf 0) (TLeaf 0)))
    (Cons (eq (internal.no-pcs 125) (TNode 1 (TLeaf 0) (TNode 2 (TLeaf 0) (TLeaf 0))))
    (Nil))))))))))
(def internal.no-pcs : (-> Int (! [exn] (internal.Tree Int))) (fn (size)
  (match (internal.build 0 (/ (+ size 61) 62) 0 (Nil)) ((Pair t _) t))))

; The visited set with pc added, or None when pc is already in it (one test-and-set).
(spec internal.visit : (-> Int (internal.Tree Int) (! [exn] (Option (internal.Tree Int))))
  (prop examples (fn () (let ((t (TNode 1 (TLeaf 5) (TLeaf 1))))
    (all (fn (x) x)
      (Cons (eq (internal.visit 0 t) (None))
      (Cons (eq (internal.visit 1 t) (Some (TNode 1 (TLeaf 7) (TLeaf 1))))
      (Cons (eq (internal.visit 2 t) (None))
      (Cons (eq (internal.visit 60 t) (Some (TNode 1 (TLeaf 1152921504606846981) (TLeaf 1))))
      (Cons (eq (internal.visit 61 t) (Some (TNode 1 (TLeaf 2305843009213693957) (TLeaf 1))))
      (Cons (eq (internal.visit 62 t) (None))
      (Cons (eq (internal.visit 63 t) (Some (TNode 1 (TLeaf 5) (TLeaf 3))))
      (Cons (eq (internal.visit 123 t) (Some (TNode 1 (TLeaf 5) (TLeaf 2305843009213693953))))
      (Cons (eq (internal.visit 61 (TLeaf 2305843009213693952)) (None))
      (Cons (eq (internal.visit 62 (TNode 1 (TLeaf 1) (TLeaf 0))) (Some (TNode 1 (TLeaf 1) (TLeaf 1))))
      (Nil))))))))))))))))
(def internal.visit : (-> Int (internal.Tree Int) (! [exn] (Option (internal.Tree Int)))) (fn (pc t)
  (let ((w (/ pc 62)) (b (% pc 62)))
    (let ((x (internal.get w t)))
      (if (eq (% (shift-right-logical b x) 2) 1) (None)
          (Some (internal.put w (bit-or x (shift-left b 1)) t)))))))

; Threads (pc, slots), lowest priority first (consing appends), and the pcs already reached at
; this position.
(data internal.Run (Run (List (Pair Int (List Int))) (internal.Tree Int)))

; caps with slot k set to v (unchanged when k is out of range).
(spec internal.set-slot : (-> Int Int (List Int) (! [] (List Int)))
  (prop examples (fn () (let ((cs (Cons 1 (Cons 2 (Cons 3 (Nil))))))
    (all (fn (x) x)
      (Cons (eq (internal.set-slot 0 9 cs) (Cons 9 (Cons 2 (Cons 3 (Nil)))))
      (Cons (eq (internal.set-slot 2 9 cs) (Cons 1 (Cons 2 (Cons 9 (Nil)))))
      (Cons (eq (internal.set-slot 3 9 cs) cs)
      (Cons (eq (internal.set-slot 0 9 (Nil)) (Nil))
      (Nil))))))))))
(def internal.set-slot : (-> Int Int (List Int) (! [] (List Int))) (fn (k v caps) (match caps
  ((Nil) (Nil))
  ((Cons c r) (if (eq k 0) (Cons v r) (Cons c (internal.set-slot (- k 1) v r)))))))

; Whether assertion k holds at byte i of n, between a scalar before it (pw: whether that is a
; word scalar) and the scalar next (-1 at the end). Only \b reads pw and next.
(spec internal.holds : (-> Int Int Int Bool Int (! [] Bool))
  (prop examples (fn () (eq (map (fn (c) (match c ((Pair k (Pair i (Pair pw next))) (internal.holds k i 3 pw next))))
      (Cons (Pair 0 (Pair 0 (Pair false 32))) (Cons (Pair 0 (Pair 1 (Pair true 97)))
      (Cons (Pair 1 (Pair 3 (Pair false 32))) (Cons (Pair 1 (Pair 2 (Pair true -1)))
      (Cons (Pair 2 (Pair 1 (Pair true 32))) (Cons (Pair 2 (Pair 1 (Pair false 97))) (Cons (Pair 2 (Pair 3 (Pair true -1)))
      (Cons (Pair 2 (Pair 1 (Pair true 98))) (Cons (Pair 2 (Pair 1 (Pair false 32))) (Cons (Pair 2 (Pair 0 (Pair false -1))) (Nil))))))))))))
      (Cons true (Cons false (Cons true (Cons false (Cons true (Cons true (Cons true (Cons false (Cons false (Cons false (Nil)))))))))))))))
(def internal.holds : (-> Int Int Int Bool Int (! [] Bool)) (fn (k i n pw next) (cond
  ((eq k 0) (eq i 0))
  ((eq k 1) (eq i n))
  (else (if pw (not (internal.word? next)) (internal.word? next))))))

; A pattern's program, its empty visited set (as a Run), its anchoring, and a visited set holding
; pcs, for the specs.
(def internal.prog-of : (-> String (! [exn] (internal.Tree internal.Inst))) (fn (src) (match (internal.re src) ((RegexOf _ _ _ prog _ _) prog))))
(def internal.none-of : (-> String (! [exn] internal.Run)) (fn (src) (match (internal.re src) ((RegexOf _ _ _ _ none _) (Run (Nil) none)))))
(def internal.pcs : (-> String (List Int) (! [exn] (internal.Tree Int))) (fn (src pcs)
  (match (internal.re src) ((RegexOf _ _ _ _ none _) (fold (fn (t pc) (unwrap-or t (internal.visit pc t))) none pcs)))))

; Pike's addthread: thread (pc, caps) at byte i of n (pw: the scalar before i is a word scalar;
; next: the scalar at i), following jumps, splits (first target first), saves and assertions to
; the consuming instructions and IMatch, each pc once per position.
(spec internal.add : (-> (internal.Tree internal.Inst) Int Int Bool Int internal.Run Int (List Int) (! [exn div] internal.Run))
  (prop examples (fn () (let ((c2 (Cons -1 (Cons -1 (Nil)))) (c0 (Cons 0 (Cons -1 (Nil))))
                              (t (fn (pc a b) (Pair pc (Cons a (Cons b (Nil))))))
                              (go (fn (p i n pw next pc caps) (internal.add (internal.prog-of p) i n pw next (internal.none-of p) pc caps)))
                              (seen (fn (p pcs ts) (Run ts (internal.pcs p pcs)))))
    (all (fn (x) x)
      ; a|b: 0 save, 1 split 2 4, 2 a, 3 jmp 5, 4 b, 5 save, 6 match
      (Cons (eq (go "a|b" 2 5 false 32 0 c2) (seen "a|b" (Cons 0 (Cons 1 (Cons 2 (Cons 4 (Nil))))) (Cons (t 4 2 -1) (Cons (t 2 2 -1) (Nil)))))
      (Cons (eq (internal.add (internal.prog-of "a|b") 2 5 false 32 (Run (Nil) (internal.pcs "a|b" (Cons 4 (Nil)))) 0 c2)
                (seen "a|b" (Cons 0 (Cons 1 (Cons 2 (Cons 4 (Nil))))) (Cons (t 2 2 -1) (Nil))))
      (Cons (eq (internal.add (internal.prog-of "a|b") 2 5 false 32 (Run (Nil) (internal.pcs "a|b" (Cons 0 (Nil)))) 0 c2)
                (seen "a|b" (Cons 0 (Nil)) (Nil)))
      (Cons (eq (go "a|b" 1 5 false 32 5 c0) (seen "a|b" (Cons 5 (Cons 6 (Nil))) (Cons (t 6 0 1) (Nil))))
      ; (?:a|b*)\b$: 0 save, 1 split 2 4, 2 a, 3 jmp 7, 4 split 5 7, 5 b, 6 jmp 4, 7 \b, 8 $, 9 save, 10 match
      (Cons (eq (go "(?:a|b*)\\b$" 1 1 false 97 3 c0) (seen "(?:a|b*)\\b$" (Cons 3 (Cons 7 (Cons 8 (Cons 9 (Cons 10 (Nil)))))) (Cons (t 10 0 1) (Nil))))
      (Cons (eq (go "(?:a|b*)\\b$" 1 2 false 97 3 c0) (seen "(?:a|b*)\\b$" (Cons 3 (Cons 7 (Cons 8 (Nil)))) (Nil)))
      (Cons (eq (go "(?:a|b*)\\b$" 1 1 true 97 3 c0) (seen "(?:a|b*)\\b$" (Cons 3 (Cons 7 (Nil))) (Nil)))
      (Cons (eq (go "(?:a|b*)\\b$" 1 2 false 97 4 c0) (seen "(?:a|b*)\\b$" (Cons 4 (Cons 5 (Cons 7 (Cons 8 (Nil))))) (Cons (t 5 0 -1) (Nil))))
      (Cons (eq (go "(?:a|b*)\\b$" 1 1 false 97 4 c0) (seen "(?:a|b*)\\b$" (Cons 4 (Cons 5 (Cons 7 (Cons 8 (Cons 9 (Cons 10 (Nil)))))))
                                                          (Cons (t 10 0 1) (Cons (t 5 0 -1) (Nil)))))
      ; (?:$|\b): 0 save, 1 split 2 4, 2 $, 3 jmp 5, 4 \b, 5 save, 6 match
      (Cons (eq (go "(?:$|\\b)" 3 3 false 32 1 c0) (seen "(?:$|\\b)" (Cons 1 (Cons 2 (Cons 3 (Cons 5 (Cons 6 (Cons 4 (Nil))))))) (Cons (t 6 0 3) (Nil))))
      (Cons (eq (go "(?:$|\\b)" 2 3 true 32 1 c0) (seen "(?:$|\\b)" (Cons 1 (Cons 2 (Cons 4 (Cons 5 (Cons 6 (Nil)))))) (Cons (t 6 0 2) (Nil))))
      ; ()|a: 0 save, 1 split 2 5, 2 save 2, 3 save 3, 4 jmp 6, 5 a, 6 save, 7 match
      (Cons (eq (go "()|a" 2 5 false 32 1 (Cons 0 (Cons -1 (Cons -1 (Cons -1 (Nil))))))
                (seen "()|a" (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 6 (Cons 7 (Cons 5 (Nil))))))))
                  (Cons (Pair 5 (Cons 0 (Cons -1 (Cons -1 (Cons -1 (Nil)))))) (Cons (Pair 7 (Cons 0 (Cons 2 (Cons 2 (Cons 2 (Nil)))))) (Nil)))))
      ; $: 0 save, 1 $, 2 save, 3 match; ^ the same with ^
      (Cons (eq (go "$" 3 3 false -1 0 c2) (seen "$" (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Nil))))) (Cons (t 3 3 3) (Nil))))
      (Cons (eq (go "$" 2 3 false -1 0 c2) (seen "$" (Cons 0 (Cons 1 (Nil))) (Nil)))
      (Cons (eq (go "^" 0 3 false 97 0 c2) (seen "^" (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Nil))))) (Cons (t 3 0 0) (Nil))))
      (Cons (eq (go "^" 1 3 false 97 0 c2) (seen "^" (Cons 0 (Cons 1 (Nil))) (Nil)))
      ; \b after a save, a split's first way and an assertion reads the scalar next
      (Cons (eq (go "()\\b" 0 3 false 97 0 (Cons -1 (Cons -1 (Cons -1 (Cons -1 (Nil))))))
                (seen "()\\b" (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Nil))))))) (Cons (Pair 5 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil)))))) (Nil))))
      (Cons (eq (go "(?:\\b|x)" 0 3 false 97 1 c0) (seen "(?:\\b|x)" (Cons 1 (Cons 2 (Cons 3 (Cons 5 (Cons 6 (Cons 4 (Nil))))))) (Cons (t 4 0 -1) (Cons (t 6 0 0) (Nil)))))
      (Cons (eq (go "^\\b" 0 3 false 97 0 c2) (seen "^\\b" (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Nil)))))) (Cons (t 4 0 0) (Nil))))
      (Nil)))))))))))))))))))))))))
; total: each call either returns or marks a new pc as seen before recursing, and a program has
; finitely many pcs.
(def internal.add : (-> (internal.Tree internal.Inst) Int Int Bool Int internal.Run Int (List Int) (! [exn div] internal.Run))
  (fn (prog i n pw next run pc caps) (match run ((Run ts seen)
    (match (internal.visit pc seen)
      ((None) run)
      ((Some seen2) (let ((run2 (Run ts seen2)))
        (match (internal.get pc prog)
          ((IJmp x) (internal.add prog i n pw next run2 x caps))
          ((ISplit x y) (internal.add prog i n pw next (internal.add prog i n pw next run2 x caps) y caps))
          ((ISave k) (internal.add prog i n pw next run2 (+ pc 1) (internal.set-slot k i caps)))
          ((IAssert k) (if (internal.holds k i n pw next) (internal.add prog i n pw next run2 (+ pc 1) caps) run2))
          (_ (Run (Cons (Pair pc caps) ts) seen2))))))))))
(assume-total internal.add)

; One step: ts (highest priority first) on scalar c (cw: whether it is a word scalar); next
; collects the threads at byte j of n, after c, where the scalar is c2. An IMatch records its
; slots and cuts the threads after it. (Threads stand only on IClass and IMatch.)
(spec internal.step : (-> (internal.Tree internal.Inst) Int Int Int Bool Int (List (Pair Int (List Int))) internal.Run (Option (List Int)) (! [exn] (Pair internal.Run (Option (List Int)))))
  (prop examples (fn () (let ((c0 (Cons 0 (Cons -1 (Nil)))) (c1 (Cons 0 (Cons 1 (Nil)))) (old (Some (Cons 7 (Nil))))
                              (go (fn (p n j c cw c2 ts m) (internal.step (internal.prog-of p) n j c cw c2 ts (internal.none-of p) m)))
                              (seen (fn (p pcs ts) (Run ts (internal.pcs p pcs)))))
    (all (fn (x) x)
      ; a$|a\b: 0 save, 1 split 2 5, 2 a, 3 $, 4 jmp 7, 5 a, 6 \b, 7 save, 8 match
      (Cons (eq (go "a$|a\\b" 1 1 97 true -1 (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil))) (None))
                (Pair (seen "a$|a\\b" (Cons 3 (Cons 4 (Cons 7 (Cons 8 (Cons 6 (Nil)))))) (Cons (Pair 8 c1) (Nil))) (None)))
      (Cons (eq (go "a$|a\\b" 2 1 97 true -1 (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil))) (None))
                (Pair (seen "a$|a\\b" (Cons 3 (Cons 6 (Cons 7 (Cons 8 (Nil))))) (Cons (Pair 8 c1) (Nil))) (None)))
      (Cons (eq (go "a$|a\\b" 2 1 97 true 98 (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil))) (None))
                (Pair (seen "a$|a\\b" (Cons 3 (Cons 6 (Nil))) (Nil)) (None)))
      ; a\b|a$: 0 save, 1 split 2 5, 2 a, 3 \b, 4 jmp 7, 5 a, 6 $, 7 save, 8 match
      (Cons (eq (go "a\\b|a$" 1 1 97 true 98 (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil))) (None))
                (Pair (seen "a\\b|a$" (Cons 3 (Cons 6 (Cons 7 (Cons 8 (Nil))))) (Cons (Pair 8 c1) (Nil))) (None)))
      (Cons (eq (go "a\\b|a$" 2 1 97 true 98 (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil))) (None))
                (Pair (seen "a\\b|a$" (Cons 3 (Cons 6 (Nil))) (Nil)) (None)))
      (Cons (eq (go "[^a]" 1 1 0 false 32 (Cons (Pair 1 c0) (Nil)) (None))
                (Pair (seen "[^a]" (Cons 2 (Cons 3 (Nil))) (Cons (Pair 3 c1) (Nil))) (None)))
      ; b|a\b: 0 save, 1 split 2 4, 2 b, 3 jmp 6, 4 a, 5 \b, 6 save, 7 match
      (Cons (eq (go "b|a\\b" 5 1 97 true -1 (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil))) (None))
                (Pair (seen "b|a\\b" (Cons 5 (Cons 6 (Cons 7 (Nil)))) (Cons (Pair 7 c1) (Nil))) (None)))
      (Cons (eq (go "b|a\\b" 5 1 97 false 98 (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil))) (None))
                (Pair (seen "b|a\\b" (Cons 5 (Cons 6 (Cons 7 (Nil)))) (Cons (Pair 7 c1) (Nil))) (None)))
      ; b|a$: 0 save, 1 split 2 4, 2 b, 3 jmp 6, 4 a, 5 $, 6 save, 7 match
      (Cons (eq (go "b|a$" 1 1 97 true 98 (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil))) (None))
                (Pair (seen "b|a$" (Cons 5 (Cons 6 (Cons 7 (Nil)))) (Cons (Pair 7 c1) (Nil))) (None)))
      (Cons (eq (go "b|a$" 2 1 97 true 98 (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil))) (None))
                (Pair (seen "b|a$" (Cons 5 (Nil)) (Nil)) (None)))
      (Cons (eq (go "b|a$" 2 1 99 true 98 (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil))) old) (Pair (internal.none-of "b|a$") old))
      (Cons (eq (go "b|a$" 2 1 98 true 98 (Cons (Pair 7 c0) (Cons (Pair 2 c0) (Nil))) old) (Pair (internal.none-of "b|a$") (Some c0)))
      (Cons (eq (go "b|a$" 2 1 98 true 98 (Cons (Pair 2 c0) (Cons (Pair 7 c1) (Cons (Pair 4 c0) (Nil)))) (None))
                (Pair (seen "b|a$" (Cons 3 (Cons 6 (Cons 7 (Nil)))) (Cons (Pair 7 c1) (Nil))) (Some c1)))
      (Cons (eq (go "b|a$" 2 1 98 true 98 (Nil) old) (Pair (internal.none-of "b|a$") old))
      (Cons (eq (go "[^a]" 0 0 -1 false -1 (Cons (Pair 1 c0) (Nil)) (None)) (Pair (internal.none-of "[^a]") (None)))
      (Nil)))))))))))))))))))))
(def internal.step : (-> (internal.Tree internal.Inst) Int Int Int Bool Int (List (Pair Int (List Int))) internal.Run (Option (List Int)) (! [exn] (Pair internal.Run (Option (List Int)))))
  (fn (prog n j c cw c2 ts next matched) (match ts
    ((Nil) (Pair next matched))
    ((Cons (Pair pc caps) r) (match (internal.get pc prog)
      ((IClass neg rs)
        (if (if (>= c 0) (internal.in-class? neg rs c) false)
            (internal.step prog n j c cw c2 r (internal.add prog j n cw c2 next (+ pc 1) caps) matched)
            (internal.step prog n j c cw c2 r next matched)))
      (_ (Pair next (Some caps))))))))

; The search from byte i, where the scalar is c (pw: whether the scalar before i is a word
; scalar; none: an empty visited set; anch: the pattern is anchored at the start). While more
; holds, a new thread starts at each position at the lowest priority; more ends once a match is
; recorded, or after the first position of an anchored pattern. It stops at the end, or when no
; thread is left and none can start (so a match early in a long text, or an anchored pattern
; that fails early, costs no more than the bytes it reads). The best match's slots, or None.
(spec internal.search : (-> (internal.Tree internal.Inst) (internal.Tree Int) (List Int) String Int Bool Int Bool Int Bool internal.Run (Option (List Int)) (! [exn div] (Option (List Int))))
  (prop examples (fn () (let ((caps (Cons -1 (Cons -1 (Nil))))
                              (sp (fn (a b) (Some (Cons a (Cons b (Nil))))))
                              (go (fn (p s i prev m) (match (internal.re p) ((RegexOf _ _ _ prog none anch)
                                (internal.search prog none caps s (string-length s) anch i (internal.word? prev) (internal.at s (string-length s) i)
                                                 (is-none m) (Run (Nil) none) m)))))
                              ; 65,536 x's, built in 12 doublings
                              (big (let ((x1 (string-append "xxxxxxxxxxxxxxxx" "xxxxxxxxxxxxxxxx")) (x2 (string-append x1 x1)) (x3 (string-append x2 x2))
                                         (x4 (string-append x3 x3)) (x5 (string-append x4 x4)) (x6 (string-append x5 x5)) (x7 (string-append x6 x6))
                                         (x8 (string-append x7 x7)) (x9 (string-append x8 x8)) (x10 (string-append x9 x9)) (x11 (string-append x10 x10)))
                                     x11)))
    (all (fn (x) x)
      (Cons (eq (go "ab" "xab" 0 -1 (None)) (sp 1 3))
      (Cons (eq (go "ab" "xab" 2 97 (None)) (None))
      (Cons (eq (go "b*" "abb" 1 97 (None)) (sp 1 3))
      (Cons (eq (go "\\b" "ab" 1 97 (None)) (sp 2 2))
      (Cons (eq (go "\\b" "ab" 1 32 (None)) (sp 1 1))
      (Cons (eq (go "x" "ab" 0 -1 (Some (Cons 5 (Nil)))) (Some (Cons 5 (Nil))))
      (Cons (eq (go "a+" "baab" 0 -1 (None)) (sp 1 3))
      (Cons (eq (go "é$" "éé" 0 -1 (None)) (sp 2 4))
      (Cons (eq (go "$" "ab" 0 -1 (None)) (sp 2 2))
      (Cons (eq (go "a(?:bc)?" "abd" 0 -1 (None)) (sp 0 1))
      (Cons (eq (go "a\\b" "ab" 0 -1 (None)) (None))
      (Cons (eq (go "a\\b" "a b" 0 -1 (None)) (sp 0 1))
      (Cons (eq (go "a" (string-append (internal.text-of 0) "a") 0 -1 (None)) (sp 1 2))
      (Cons (eq (go "\\bb" "ab" 0 -1 (None)) (None))
      (Cons (eq (go "b" "aaab" 0 -1 (None)) (sp 3 4))
      (Cons (eq (go " \\b" " a" 0 -1 (None)) (sp 0 1))
      (Cons (eq (go "\\ba" " a" 0 -1 (None)) (sp 1 2))
      (Cons (eq (go "^a" "aa" 0 -1 (None)) (sp 0 1))
      (Cons (eq (go "^a" "ba" 0 -1 (None)) (None))
      (Cons (eq (go "^a*" "aab" 0 -1 (None)) (sp 0 2))
      ; a thread that starts after a match is recorded could only lose to it
      (Cons (eq (go "a(?:bcd)?|b" "abcb" 0 -1 (None)) (sp 0 1))
      ; it stops once nothing can beat the match, or an anchored pattern has failed: scanning the
      ; 65,536 bytes after either would cost tens of millions of steps
      (Cons (eq (go "a" (string-append "a" big) 0 -1 (None)) (sp 0 1))
      (Cons (eq (go "^b" (string-append "a" big) 0 -1 (None)) (None))
      (Cons (eq (go "^ab" (string-append "a" big) 0 -1 (None)) (None))
      (Nil))))))))))))))))))))))))))))))
; total: i rises by the width of a scalar (at least 1) on every call that recurses and stops at n.
(def internal.search : (-> (internal.Tree internal.Inst) (internal.Tree Int) (List Int) String Int Bool Int Bool Int Bool internal.Run (Option (List Int)) (! [exn div] (Option (List Int))))
  (fn (prog none init s n anch i pw c more run matched)
    (match run ((Run ts _)
      (if (if (eq ts (Nil)) (not more) false) matched
        (let ((j (+ i (internal.width c))) (cw (internal.word? c)))
          (let ((c2 (internal.at s n j)) (run1 (if more (internal.add prog i n pw c run 0 init) run)))
            (match run1 ((Run rts _)
              (match (internal.step prog n j c cw c2 (reverse rts) (Run (Nil) none) matched)
                ((Pair next m2) (if (< c 0) m2
                  (internal.search prog none init s n anch j cw c2 (if anch false (is-none m2)) next m2)))))))))))))
(assume-total internal.search)

; Whether a pattern can match only at the start of the text: it begins with ^ (through the first
; node of a concatenation and through groups).
(spec internal.anchored? : (-> internal.Ast (! [] Bool))
  (prop examples (fn () (eq (map (fn (p) (match (internal.parse p) ((Ok (Pair a _)) (internal.anchored? a)) ((Err _) false)))
      (Cons "^a" (Cons "(^a)b" (Cons "(?:^)b" (Cons "^" (Cons "a^" (Cons "^a|b" (Cons "" (Cons "$" (Cons "\\b" (Cons "a" (Nil))))))))))))
      (Cons true (Cons true (Cons true (Cons true (Cons false (Cons false (Cons false (Cons false (Cons false (Cons false (Nil))))))))))))))
  (prop empty (fn () (not (internal.anchored? (ACat (Nil)))))))
(def internal.anchored? : (-> internal.Ast (! [] Bool)) (fn (a) (match a
  ((AAssert k) (eq k 0))
  ((ACat xs) (match xs ((Cons x _) (internal.anchored? x)) ((Nil) false)))
  ((AGroup _ x) (internal.anchored? x))
  (_ false))))

; The leftmost-first match of re in s starting the search at byte start (a char boundary; None
; past the end), where pw says whether the scalar before start is a word scalar (false at 0):
; its slots.
(spec internal.find-at : (-> Regex String Int Bool (! [exn] (Option (List Int))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.find-at (internal.re "a") "aba" 1 false) (Some (Cons 2 (Cons 3 (Nil)))))
    (Cons (eq (internal.find-at (internal.re "a") "aba" 3 false) (None))
    (Cons (eq (internal.find-at (internal.re "") "aba" 3 false) (Some (Cons 3 (Cons 3 (Nil)))))
    (Cons (eq (internal.find-at (internal.re "") "aba" 4 false) (None))
    (Cons (eq (internal.find-at (internal.re "^a") "aa" 1 true) (None))
    (Cons (eq (internal.find-at (internal.re "b") "aab" 1 true) (Some (Cons 2 (Cons 3 (Nil)))))
    (Cons (eq (internal.find-at (internal.re "\\bb") "ab" 1 true) (None))
    (Cons (eq (internal.find-at (internal.re "\\bb") "éb" 2 false) (Some (Cons 2 (Cons 3 (Nil)))))
    (Cons (eq (internal.find-at (internal.re "\\bb") "ab" 1 false) (Some (Cons 1 (Cons 2 (Nil)))))
    (Cons (eq (internal.find-at (internal.re "(a)|b") "xb" 0 false) (Some (Cons 1 (Cons 2 (Cons -1 (Cons -1 (Nil)))))))
    (Cons (eq (internal.find-at (internal.re "(a)(b)?") "xa" 0 false) (Some (Cons 1 (Cons 2 (Cons 1 (Cons 2 (Cons -1 (Cons -1 (Nil)))))))))
    (Nil)))))))))))))))
  ; an iteration of an unbounded repetition that matches the empty string is taken once and ends
  ; the loop, as in Go (spans and groups as Go 1.26's FindStringSubmatchIndex gives them)
  (prop empty-iterations (fn () (all (fn (b) b) (map (fn (c) (match c ((Pair p (Pair s want)) (eq (internal.find-at (internal.re p) s 0 false) want))))
    (Cons (Pair "(a*?)+" (Pair "aa" (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
    (Cons (Pair "([a-b]|é??)*" (Pair "é ba aé " (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
    (Cons (Pair "(a*)*" (Pair "b" (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
    (Cons (Pair "(|a)+" (Pair "a" (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
    (Cons (Pair "()*" (Pair "a " (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
    (Cons (Pair "(a|b*)+c" (Pair "bbc" (Some (Cons 0 (Cons 3 (Cons 0 (Cons 2 (Nil))))))))
    (Cons (Pair "(a*)+$" (Pair "ab" (Some (Cons 2 (Cons 2 (Cons 2 (Cons 2 (Nil))))))))
    (Cons (Pair "(a*)*b" (Pair "aab" (Some (Cons 0 (Cons 3 (Cons 0 (Cons 2 (Nil))))))))
    (Cons (Pair "(?:(a)|b)*" (Pair "ab" (Some (Cons 0 (Cons 2 (Cons 0 (Cons 1 (Nil))))))))
    (Nil)))))))))))))))
(def internal.find-at : (-> Regex String Int Bool (! [exn] (Option (List Int)))) (fn (re s start pw) (match re ((RegexOf _ g _ prog none anch)
  (let ((n (string-length s)))
    (if (> start n) (None)
      (internal.search prog none (map (fn (_) -1) (range 0 (* 2 (+ g 1)))) s n anch start pw
                       (internal.at s n start) true (Run (Nil) none) (None))))))))

; Slots as (start end) pairs, None for a group that did not take part (its start unset).
(spec internal.pairs : (-> (List Int) (! [] (List (Option (Pair Int Int)))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.pairs (Cons 0 (Cons 2 (Cons -1 (Cons -1 (Cons -1 (Cons 4 (Cons 3 (Cons -1 (Nil))))))))))
              (Cons (Some (Pair 0 2)) (Cons (None) (Cons (None) (Cons (Some (Pair 3 -1)) (Nil))))))
    (Cons (eq (internal.pairs (Cons 1 (Nil))) (Nil))
    (Cons (eq (internal.pairs (Nil)) (Nil))
    (Nil))))))))
(def internal.pairs : (-> (List Int) (! [] (List (Option (Pair Int Int))))) (fn (caps) (match caps
  ((Cons a (Cons b r)) (Cons (if (< a 0) (None) (Some (Pair a b))) (internal.pairs r)))
  (_ (Nil)))))

; The match of s with these slots (group 0 first).
(spec internal.to-match : (-> String (List (Pair String Int)) (List Int) (! [] (Option Match)))
  (prop examples (fn () (let ((ns (Cons (Pair "x" 1) (Nil))))
    (all (fn (x) x)
      (Cons (eq (internal.to-match "abc" ns (Cons 1 (Cons 3 (Cons 2 (Cons 3 (Nil))))))
                (Some (MatchOf "abc" 1 3 (Cons (Some (Pair 1 3)) (Cons (Some (Pair 2 3)) (Nil))) ns)))
      (Cons (eq (internal.to-match "abc" ns (Cons 0 (Cons 0 (Nil)))) (Some (MatchOf "abc" 0 0 (Cons (Some (Pair 0 0)) (Nil)) ns)))
      (Cons (eq (internal.to-match "abc" ns (Nil)) (None))
      (Nil)))))))))
(def internal.to-match : (-> String (List (Pair String Int)) (List Int) (! [] (Option Match))) (fn (s names caps)
  (match caps
    ((Cons a (Cons b _)) (Some (MatchOf s a b (internal.pairs caps) names)))
    (_ (None)))))

; ---------------------------------------------------------------- compile, match, find

; The program size of a pattern (its nodes, the two saves of the whole match and IMatch), or the
; error when it is above the limit.
(spec internal.states : (-> internal.Ast (! [] (Result Int RegexError)))
  (prop examples (fn () (let ((a (internal.lit false 97)))
    (all (fn (x) x)
      (Cons (eq (internal.states a) (Ok 4))
      (Cons (eq (internal.states (AEmpty)) (Ok 3))
      (Cons (eq (internal.states (ARep 9997 9997 true a)) (Ok 10000))
      (Cons (eq (internal.states (ARep 9998 9998 true a)) (Err (RegexError 0 "pattern too large: 10001 states (the limit is 10000)")))
      (Cons (eq (internal.states (ARep 1000 1000 true (ARep 1000 1000 true (ARep 1000 1000 true a)))) (Err (RegexError 0 "pattern too large: 1000003 states (the limit is 10000)")))
      (Nil)))))))))))
(def internal.states : (-> internal.Ast (! [] (Result Int RegexError))) (fn (ast)
  (let ((size (+ 3 (internal.size ast))))
    (if (> size internal.max-states)
        (Err (RegexError 0 (string-append "pattern too large: " (string-append (show size)
               (string-append " states (the limit is " (string-append (show internal.max-states) ")"))))))
        (Ok size)))))

(spec regex-compile : (-> String (! [exn] (Result Regex RegexError)))
  ; any text compiles to a regex with that source, or an error at an offset within it
  (prop total (fn (s) (match (regex-compile s)
    ((Ok re) (eq (regex-source re) s))
    ((Err (RegexError i _)) (if (>= i 0) (<= i (string-length s)) false)))))
  (prop source (fn () (match (regex-compile "a(b|c)*") ((Ok re) (eq (regex-source re) "a(b|c)*")) ((Err _) false))))
  (prop errors-are-parse-errors (fn () (eq (regex-compile "a)") (Err (RegexError 1 "unmatched )")))))
  (prop too-large (fn () (all (fn (p) (match (regex-compile p) ((Err (RegexError 0 why)) (starts-with "pattern too large" why)) (_ false)))
    (Cons "(?:a{1000}){1000}" (Cons "((a{100}){100}){100}" (Cons "(?:a{1000}){11}" (Nil)))))))
  (prop limit (fn () (all (fn (x) x)
    (Cons (eq (regex-compile "(?:a{1000}){10}") (Err (RegexError 0 "pattern too large: 10003 states (the limit is 10000)")))
    (Cons (eq (regex-compile "a{1000}{1000}") (Err (RegexError 7 "bad repetition operator: a repetition of a repetition")))
    (Nil))))))
  ; the compiled program runs: slots for every group, and a program past one visited-set word
  (prop runs (fn () (let ((go (fn (p s) (match (regex-compile p) ((Ok re) (internal.find-at re s 0 false)) ((Err _) (None))))))
    (all (fn (x) x)
      (Cons (eq (go "(a)|b" "xb") (Some (Cons 1 (Cons 2 (Cons -1 (Cons -1 (Nil)))))))
      (Cons (eq (go "x(a|b)*" "xab") (Some (Cons 0 (Cons 3 (Cons 2 (Cons 3 (Nil)))))))
      (Cons (eq (go "a{61}b|c" (string-append (repeat 60 "a") "c")) (Some (Cons 60 (Cons 61 (Nil)))))
      (Cons (eq (go "^b" (string-append "a" (repeat 20 "b"))) (None))
      (Nil)))))))))
  (prop fits (fn () (match (regex-compile "a{1000}b{1000}(?:cd){1000}x{999}") ((Ok _) true) ((Err _) false)))))
(def regex-compile : (-> String (! [exn] (Result Regex RegexError))) (fn (src)
  (match (internal.parse src)
    ((Err e) (Err e))
    ((Ok (Pair ast (Pair g names))) (match (internal.states ast)
      ((Err e) (Err e))
      ((Ok size) (match (internal.build 0 size (IMatch) (internal.program ast)) ((Pair prog _)
        (Ok (RegexOf src g names prog (internal.no-pcs size) (internal.anchored? ast)))))))))))

(spec regex-source : (-> Regex (! [] String))
  (prop example (fn () (match (regex-compile "x+") ((Ok re) (eq (regex-source re) "x+")) ((Err _) false)))))
(def regex-source : (-> Regex (! [] String)) (fn (re) (match re ((RegexOf src _ _ _ _ _) src))))

; A compiled pattern for the specs (they cannot take a Regex: it has no generate-via).
(def internal.re : (-> String (! [exn] Regex)) (fn (src) (match (regex-compile src)
  ((Ok re) re)
  ((Err (RegexError i why)) (panic (string-append why (string-append " at " (show i))))))))
; (start end) of a match, for the specs.
(def internal.span : (-> (Option Match) (! [] (Option (Pair Int Int)))) (fn (m) (option-map (fn (x) (Pair (match-start x) (match-end x))) m)))

(spec regex-find : (-> Regex String (! [exn] (Option Match)))
  (prop examples (fn () (all (fn (b) b) (map (fn (c) (match c ((Pair p (Pair s want)) (eq (internal.span (regex-find (internal.re p) s)) want))))
    (Cons (Pair "b+" (Pair "aabbbc" (Some (Pair 2 5))))
    (Cons (Pair "a|ab" (Pair "ab" (Some (Pair 0 1))))           ; leftmost-first, not longest
    (Cons (Pair "ab|a" (Pair "ab" (Some (Pair 0 2))))
    (Cons (Pair "a+?" (Pair "aaa" (Some (Pair 0 1))))
    (Cons (Pair "a*" (Pair "baa" (Some (Pair 0 0))))
    (Cons (Pair "x" (Pair "abc" (None)))
    (Cons (Pair "^b" (Pair "ab" (None)))
    (Cons (Pair "a$" (Pair "aba" (Some (Pair 2 3))))
    (Cons (Pair "\\bfoo\\b" (Pair "a foo." (Some (Pair 2 5))))
    (Cons (Pair "é+" (Pair "aééb" (Some (Pair 1 5))))
    (Cons (Pair "." (Pair "\né" (Some (Pair 1 3))))
    (Cons (Pair "(?i)K[a-c]" (Pair "xkB" (Some (Pair 1 3))))
    (Cons (Pair "a{2,3}" (Pair "aaaa" (Some (Pair 0 3))))
    (Cons (Pair "a{2,3}?" (Pair "aaaa" (Some (Pair 0 2))))
    (Cons (Pair "(a*)*b" (Pair "aab" (Some (Pair 0 3))))
    (Cons (Pair "a[^b]" (Pair "a" (None)))
    (Cons (Pair "" (Pair "" (Some (Pair 0 0))))
    (Cons (Pair "\\ba" (Pair "a" (Some (Pair 0 1))))
    (Nil)))))))))))))))))))))))
  (prop groups (fn () (match (regex-find (internal.re "(?<y>\\d{4})-(\\d\\d)(x)?") "on 2026-12-02")
    ((Some m) (all (fn (b) b) (Cons (eq (match-group 0 m) (Some "2026-12"))
      (Cons (eq (match-group 1 m) (Some "2026")) (Cons (eq (match-group 2 m) (Some "12"))
      (Cons (eq (match-group 3 m) (None)) (Cons (eq (match-group 4 m) (None))
      (Cons (eq (match-named "y" m) (Some "2026")) (Cons (eq (match-named "z" m) (None)) (Nil))))))))))
    ((None) false))))
  ; a pathological pattern for backtracking (2^300 paths) stays cheap: 300 a's with no b
  (prop linear (fn () (eq (regex-find (internal.re "(a|a)*b") (repeat 300 "a")) (None)))))
(def regex-find : (-> Regex String (! [exn] (Option Match))) (fn (re s) (match re ((RegexOf _ _ names _ _ _)
  (match (internal.find-at re s 0 false)
    ((Some caps) (internal.to-match s names caps))
    ((None) (None)))))))

(spec regex-match : (-> Regex String (! [exn] Bool))
  (prop is-find (fn (s) (let ((re (internal.re "a(b|é)*"))) (eq (regex-match re s) (is-some (regex-find re s))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (regex-match (internal.re "b") "abc") (Cons (not (regex-match (internal.re "^b") "abc")) (Cons (regex-match (internal.re "\\ba") "a") (Nil))))))))
(def regex-match : (-> Regex String (! [exn] Bool)) (fn (re s) (is-some (internal.find-at re s 0 false))))

(spec match-start : (-> Match (! [] Int))
  (prop example (fn () (match (regex-find (internal.re "b+") "abbc") ((Some m) (eq (match-start m) 1)) ((None) false)))))
(def match-start : (-> Match (! [] Int)) (fn (m) (match m ((MatchOf _ a _ _ _) a))))
(spec match-end : (-> Match (! [] Int))
  (prop example (fn () (match (regex-find (internal.re "b+") "abbc") ((Some m) (eq (match-end m) 3)) ((None) false)))))
(def match-end : (-> Match (! [] Int)) (fn (m) (match m ((MatchOf _ _ b _ _) b))))
(spec match-text : (-> Match (! [exn] String))
  (prop example (fn () (match (regex-find (internal.re "é+") "aééb") ((Some m) (eq (match-text m) "éé")) ((None) false)))))
(def match-text : (-> Match (! [exn] String)) (fn (m) (match m ((MatchOf s a b _ _) (substring a b s)))))
(spec match-group : (-> Int Match (! [exn] (Option String)))
  (prop out-of-range (fn (i) (match (regex-find (internal.re "(a)") "a")
    ((Some m) (if (if (>= i 0) (<= i 1) false) true (eq (match-group i m) (None))))
    ((None) false))))
  (prop examples (fn () (match (regex-find (internal.re "(a)|b") "xb")
    ((Some m) (eq (map (fn (i) (match-group i m)) (Cons 0 (Cons 1 (Cons 2 (Cons -1 (Cons 2305843009213693952 (Cons 4611686018427387903 (Cons -4611686018427387904 (Nil)))))))))
                  (Cons (Some "b") (Cons (None) (Cons (None) (Cons (None) (Cons (None) (Cons (None) (Cons (None) (Nil))))))))))
    ((None) false))))
  (prop at-zero (fn () (match (regex-find (internal.re "(a)(b*)") "ac")
    ((Some m) (eq (map (fn (i) (match-group i m)) (Cons 0 (Cons 1 (Cons 2 (Nil))))) (Cons (Some "a") (Cons (Some "a") (Cons (Some "") (Nil))))))
    ((None) false)))))
(def match-group : (-> Int Match (! [exn] (Option String))) (fn (i m) (match m ((MatchOf s _ _ groups _)
  (match (nth i groups)
    ((Some (Some (Pair a b))) (Some (substring a b s)))
    (_ (None)))))))
(spec match-named : (-> String Match (! [exn] (Option String)))
  (prop example (fn () (match (regex-find (internal.re "(?<k>\\w+)=(?<v>\\w*)") "x a=1")
    ((Some m) (if (eq (match-named "k" m) (Some "a")) (eq (match-named "v" m) (Some "1")) false))
    ((None) false)))))
(def match-named : (-> String Match (! [exn] (Option String))) (fn (name m) (match m ((MatchOf _ _ _ _ names)
  (match (find (fn (p) (match p ((Pair k _) (eq k name)))) names)
    ((Some (Pair _ g)) (match-group g m))
    ((None) (None)))))))

; ---------------------------------------------------------------- all matches

; The byte after the scalar at i of s (length n), a char boundary; i + 1 at or past the end.
(spec internal.after : (-> String Int Int (! [exn] Int))
  (prop examples (fn () (eq (map (fn (i) (internal.after "aé😀" 7 i)) (Cons 0 (Cons 1 (Cons 3 (Cons 7 (Cons 8 (Nil)))))))
                            (Cons 1 (Cons 3 (Cons 7 (Cons 8 (Cons 9 (Nil))))))))))
(def internal.after : (-> String Int Int (! [exn] Int)) (fn (s n i) (+ i (internal.width (internal.at s n i)))))

; The matches of re in s (length n, bytes b) from byte start on (pw: whether the scalar before
; start is a word scalar), oldest first, after acc (newest first): successive leftmost-first
; matches, each search starting where the last match ended, except that an empty match where the
; search starts moves the next search one scalar on, and is skipped when the previous match ended
; there too (adjacent) (Go's rule).
(spec internal.all : (-> Regex String Bytes Int Int Bool Bool (List Match) (! [exn div] (List Match)))
  (prop examples (fn () (all (fn (b) b) (map (fn (c) (match c ((Pair p (Pair s (Pair start (Pair adjacent want))))
      (eq (map (fn (m) (Pair (match-start m) (match-end m)))
               (internal.all (internal.re p) s (string->bytes s) (string-length s) start (internal.word? (internal.prev-scalar s start)) adjacent (Nil)))
          want))))
    (Cons (Pair "a*" (Pair "baac" (Pair 0 (Pair false (Cons (Pair 0 0) (Cons (Pair 1 3) (Cons (Pair 4 4) (Nil))))))))
    (Cons (Pair "a*" (Pair "baac" (Pair 1 (Pair true (Cons (Pair 1 3) (Cons (Pair 4 4) (Nil)))))))
    (Cons (Pair "a*" (Pair "baac" (Pair 3 (Pair true (Cons (Pair 4 4) (Nil))))))
    (Cons (Pair "a*" (Pair "baac" (Pair 3 (Pair false (Cons (Pair 3 3) (Cons (Pair 4 4) (Nil)))))))
    (Cons (Pair "a*" (Pair "baac" (Pair 4 (Pair true (Nil)))))
    (Cons (Pair "a*" (Pair "baac" (Pair 4 (Pair false (Cons (Pair 4 4) (Nil))))))
    (Cons (Pair "" (Pair "éa" (Pair 0 (Pair false (Cons (Pair 0 0) (Cons (Pair 2 2) (Cons (Pair 3 3) (Nil))))))))
    (Cons (Pair "é|" (Pair "éé" (Pair 0 (Pair false (Cons (Pair 0 2) (Cons (Pair 2 4) (Nil)))))))
    (Cons (Pair "x*" (Pair "éx" (Pair 0 (Pair false (Cons (Pair 0 0) (Cons (Pair 2 3) (Nil)))))))
    (Cons (Pair "ab" (Pair "abab" (Pair 0 (Pair false (Cons (Pair 0 2) (Cons (Pair 2 4) (Nil)))))))
    (Cons (Pair "\\b" (Pair "ab c" (Pair 0 (Pair false (Cons (Pair 0 0) (Cons (Pair 2 2) (Cons (Pair 3 3) (Cons (Pair 4 4) (Nil)))))))))
    (Cons (Pair "\\b" (Pair "ab c" (Pair 1 (Pair false (Cons (Pair 2 2) (Cons (Pair 3 3) (Cons (Pair 4 4) (Nil))))))))
    (Cons (Pair "\\bb|a" (Pair "ab" (Pair 0 (Pair false (Cons (Pair 0 1) (Nil))))))
    (Cons (Pair "é|\\bb" (Pair "éb" (Pair 0 (Pair false (Cons (Pair 0 2) (Cons (Pair 2 3) (Nil)))))))
    (Cons (Pair "\\bé|b" (Pair "bé" (Pair 0 (Pair false (Cons (Pair 0 1) (Cons (Pair 1 3) (Nil)))))))
    (Cons (Pair "x" (Pair "abc" (Pair 0 (Pair false (Nil)))))
    (Nil)))))))))))))))))))))
  ; acc (newest first) comes first, in order
  (prop keeps (fn () (eq (map match-text (internal.all (internal.re "b") "ab" (string->bytes "ab") 2 0 false false (reverse (regex-find-all (internal.re ".") "xy"))))
                         (Cons "x" (Cons "y" (Cons "b" (Nil))))))))
; total: start rises on every call that recurses (to the end of a match that ends past start, or
; one scalar past start after an empty match there), and find-at finds nothing past n.
(def internal.all : (-> Regex String Bytes Int Int Bool Bool (List Match) (! [exn div] (List Match))) (fn (re s b n start pw adjacent acc)
  (match (match re ((RegexOf _ _ names _ _ _) (option-bind (fn (caps) (internal.to-match s names caps)) (internal.find-at re s start pw))))
    ((None) (reverse acc))
    ((Some m) (if (eq (match-end m) start)
      (let ((c (internal.at s n start)))
        (internal.all re s b n (+ start (internal.width c)) (internal.word? c) false (if adjacent acc (Cons m acc))))
      ; the scalar before the end is a word scalar exactly when its last byte is one (ASCII)
      (internal.all re s b n (match-end m) (internal.word? (bytes-get (- (match-end m) 1) b)) true (Cons m acc)))))))
(assume-total internal.all)

; Whether xs never falls (for the specs).
(def internal.ascending : (-> (List Int) (! [] Bool)) (fn (xs) (match xs
  ((Nil) true)
  ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= x y) (internal.ascending r) false)))))))

(spec regex-find-all : (-> Regex String (! [exn] (List Match)))
  (prop examples (fn () (all (fn (b) b) (map (fn (c) (match c ((Pair p (Pair s want))
      (eq (map match-text (regex-find-all (internal.re p) s)) want))))
    (Cons (Pair "\\d+" (Pair "a1b22c333" (Cons "1" (Cons "22" (Cons "333" (Nil))))))
    (Cons (Pair "a*" (Pair "baac" (Cons "" (Cons "aa" (Cons "" (Nil))))))   ; the empty match after "aa" is skipped
    (Cons (Pair "" (Pair "é" (Cons "" (Cons "" (Nil)))))
    (Cons (Pair "é" (Pair "aéé" (Cons "é" (Cons "é" (Nil)))))
    (Cons (Pair "x" (Pair "abc" (Nil)))
    (Cons (Pair "\\ba" (Pair "a" (Cons "a" (Nil))))
    (Cons (Pair "\\b\\w" (Pair "ab cé d" (Cons "a" (Cons "c" (Cons "d" (Nil))))))   ; \b after each match sees the scalar before it
    (Nil))))))))))))
  (prop spans (fn () (eq (map (fn (m) (Pair (match-start m) (match-end m))) (regex-find-all (internal.re "b*") "abbé"))
                         (Cons (Pair 0 0) (Cons (Pair 1 3) (Cons (Pair 5 5) (Nil)))))))
  (prop groups (fn () (eq (map (fn (m) (match-group 1 m)) (regex-find-all (internal.re "(a)|b") "ab"))
                          (Cons (Some "a") (Cons (None) (Nil))))))
  ; successive matches do not overlap, each found by a search from where the last one ended
  (prop disjoint (fn (s) (let ((ms (regex-find-all (internal.re "a|b*") s)))
    (internal.ascending (concat (map (fn (m) (Cons (match-start m) (Cons (match-end m) (Nil)))) ms))))))
  (prop first (fn (s) (let ((re (internal.re "a|é+")))
    (eq (internal.span (match (regex-find-all re s) ((Cons m _) (Some m)) ((Nil) (None)))) (internal.span (regex-find re s)))))))
(def regex-find-all : (-> Regex String (! [exn] (List Match))) (fn (re s) (internal.all re s (string->bytes s) (string-length s) 0 false false (Nil))))

; ---------------------------------------------------------------- replace, split

; A replacement's pieces: literal text, a group by number ($1, ${1}) and a group by name
; (${name}).
(data internal.Piece (PText String) (PGroup Int) (PName String))

; The text of scalars cs.
(def internal.text : (-> (List Int) (! [exn] String)) (fn (cs) (from-chars (map int->char cs))))

; The ASCII digits at the head of cs and the rest.
(spec internal.digit-run : (-> (List Int) (List Int) (! [] (Pair (List Int) (List Int))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.digit-run (Cons 49 (Cons 50 (Cons 97 (Nil)))) (Nil)) (Pair (Cons 49 (Cons 50 (Nil))) (Cons 97 (Nil))))
    (Cons (eq (internal.digit-run (Cons 48 (Cons 57 (Nil))) (Nil)) (Pair (Cons 48 (Cons 57 (Nil))) (Nil)))
    (Cons (eq (internal.digit-run (Cons 97 (Nil)) (Nil)) (Pair (Nil) (Cons 97 (Nil))))
    (Nil))))))))
(def internal.digit-run : (-> (List Int) (List Int) (! [] (Pair (List Int) (List Int)))) (fn (cs acc) (match cs
  ((Cons c r) (if (internal.digit? c) (internal.digit-run r (Cons c acc)) (Pair (reverse acc) cs)))
  ((Nil) (Pair (reverse acc) cs)))))

; After ${: the name up to } (non-empty, ASCII word scalars only) and the rest after the }, else
; None.
(spec internal.upto-brace : (-> (List Int) (List Int) (! [exn] (Option (Pair String (List Int)))))
  (prop examples (fn () (let ((go (fn (t) (internal.upto-brace (map char->int (chars t)) (Nil)))) (cs (fn (t) (map char->int (chars t)))))
    (all (fn (b) b)
      (Cons (eq (go "ab_1}x") (Some (Pair "ab_1" (cs "x"))))
      (Cons (eq (go "12}") (Some (Pair "12" (Nil))))
      (Cons (eq (go "Z}") (Some (Pair "Z" (Nil))))
      (Cons (eq (go "}x") (None))
      (Cons (eq (go "a b}") (None))
      (Cons (eq (go "aé}") (None))
      (Cons (eq (go "ab") (None))
      (Cons (eq (go "") (None))
      (Nil))))))))))))))
(def internal.upto-brace : (-> (List Int) (List Int) (! [exn] (Option (Pair String (List Int))))) (fn (cs acc) (match cs
  ((Cons c r) (cond
    ((eq c 125) (match acc ((Nil) (None)) ((Cons _ _) (Some (Pair (internal.text (reverse acc)) r)))))
    ((internal.word? c) (internal.upto-brace r (Cons c acc)))
    (else (None))))
  ((Nil) (None)))))

; After a $: a group reference (digits, or ${…}) and the rest after it, else None.
(spec internal.reference : (-> (List Int) (! [exn] (Option (Pair String (List Int)))))
  (prop examples (fn () (let ((go (fn (t) (internal.reference (map char->int (chars t))))) (cs (fn (t) (map char->int (chars t)))))
    (all (fn (b) b)
      (Cons (eq (go "12x") (Some (Pair "12" (cs "x"))))
      (Cons (eq (go "0") (Some (Pair "0" (Nil))))
      (Cons (eq (go "{n}x") (Some (Pair "n" (cs "x"))))
      (Cons (eq (go "{n") (None))
      (Cons (eq (go "x1") (None))
      (Cons (eq (go "xy}z") (None))
      (Cons (eq (go "$") (None))
      (Cons (eq (go "") (None))
      (Nil))))))))))))))
(def internal.reference : (-> (List Int) (! [exn] (Option (Pair String (List Int))))) (fn (cs) (match cs
  ((Cons c r) (cond
    ((internal.digit? c) (match (internal.digit-run cs (Nil)) ((Pair ds rest) (Some (Pair (internal.text ds) rest)))))
    ((eq c 123) (internal.upto-brace r (Nil)))
    (else (None))))
  ((Nil) (None)))))

; The pieces of a replacement's scalars cs, after acc (newest first); lit holds the literal
; scalars since the last reference, newest first. $$ is a $, and a $ that starts no reference is
; literal. A reference that reads as a number is a group number (leading zeros allowed); one too
; large for an Int stays a name, which no group has.
(spec internal.pieces : (-> (List Int) (List Int) (List internal.Piece) (! [exn div] (List internal.Piece)))
  (prop examples (fn () (let ((go (fn (t) (internal.pieces (map char->int (chars t)) (Nil) (Nil)))))
    (all (fn (b) b)
      (Cons (eq (go "") (Cons (PText "") (Nil)))
      (Cons (eq (go "ab") (Cons (PText "ab") (Nil)))
      (Cons (eq (go "a$1b") (Cons (PText "a") (Cons (PGroup 1) (Cons (PText "b") (Nil)))))
      (Cons (eq (go "$012$x") (Cons (PText "") (Cons (PGroup 12) (Cons (PText "$x") (Nil)))))
      (Cons (eq (go "${n}${1}") (Cons (PText "") (Cons (PName "n") (Cons (PText "") (Cons (PGroup 1) (Cons (PText "") (Nil)))))))
      (Cons (eq (go "$99999999999999999999") (Cons (PText "") (Cons (PName "99999999999999999999") (Cons (PText "") (Nil)))))
      (Cons (eq (go "é$$$") (Cons (PText "é$$") (Nil)))
      (Cons (eq (go "$$1") (Cons (PText "$1") (Nil)))
      (Cons (eq (go "${x$") (Cons (PText "${x$") (Nil)))
      (Nil)))))))))))))))
; total: every call that recurses passes on a strict tail of the finite list cs (at least the $ or
; the literal scalar at its head is consumed).
(def internal.pieces : (-> (List Int) (List Int) (List internal.Piece) (! [exn div] (List internal.Piece))) (fn (cs lit acc)
  (match cs
    ((Nil) (reverse (Cons (PText (internal.text (reverse lit))) acc)))
    ((Cons c r) (if (eq c 36)
      (match r
        ((Cons 36 r2) (internal.pieces r2 (Cons 36 lit) acc))
        (_ (match (internal.reference r)
          ((Some (Pair name r2)) (internal.pieces r2 (Nil)
            (Cons (match (to-int name) ((Some g) (PGroup g)) ((None) (PName name))) (Cons (PText (internal.text (reverse lit))) acc))))
          ((None) (internal.pieces r (Cons 36 lit) acc)))))
      (internal.pieces r (Cons c lit) acc))))))
(assume-total internal.pieces)

; The replacement for match m: the pieces with each reference replaced by its group's text (empty
; when the group did not take part or does not exist).
(spec internal.expand : (-> (List internal.Piece) Match (! [exn] String))
  (prop examples (fn () (match (regex-find (internal.re "(?<k>a)(b)?") "xa")
    ((Some m) (all (fn (b) b)
      (Cons (eq (internal.expand (Cons (PText "<") (Cons (PGroup 1) (Cons (PText ">") (Nil)))) m) "<a>")
      (Cons (eq (internal.expand (Cons (PGroup 0) (Cons (PName "k") (Cons (PGroup 2) (Cons (PGroup 3) (Cons (PName "j") (Nil)))))) m) "aa")
      (Cons (eq (internal.expand (Cons (PGroup -1) (Cons (PName "99999999999999999999") (Nil))) m) "")
      (Cons (eq (internal.expand (Nil) m) "")
      (Nil)))))))
    ((None) false)))))
(def internal.expand : (-> (List internal.Piece) Match (! [exn] String)) (fn (ps m)
  (join "" (map (fn (p) (match p
    ((PText t) t)
    ((PGroup g) (unwrap-or "" (match-group g m)))
    ((PName k) (unwrap-or "" (match-named k m))))) ps))))

(spec regex-replace : (-> Regex String String (! [exn] String))
  (prop examples (fn () (all (fn (b) b) (map (fn (c) (match c ((Pair p (Pair rep (Pair s want)))
      (eq (regex-replace (internal.re p) rep s) want))))
    (Cons (Pair "(\\w+)@(\\w+)" (Pair "$2 at $1" (Pair "me@host, you@there" "host at me, there at you")))
    (Cons (Pair "(?<n>\\d)" (Pair "<${n}>" (Pair "a1b2" "a<1>b<2>")))
    (Cons (Pair "a" (Pair "$$" (Pair "banana" "b$n$n$")))
    (Cons (Pair "a" (Pair "${1}x$9$" (Pair "ba" "bx$")))
    (Cons (Pair "x*" (Pair "-" (Pair "abc" "-a-b-c-")))
    (Cons (Pair "a*" (Pair "-" (Pair "baac" "-b-c-")))
    (Cons (Pair "é" (Pair "e" (Pair "café" "cafe")))
    (Cons (Pair "é+" (Pair "[$0]" (Pair "éaéé" "[é]a[éé]")))
    (Cons (Pair "b" (Pair "é" (Pair "abba" "aééa")))
    (Cons (Pair "(a)(b)?" (Pair "$2$1" (Pair "ab a" "ba a")))
    (Cons (Pair "(a)" (Pair "$01${01}" (Pair "a" "aa")))
    (Cons (Pair "x" (Pair "y" (Pair "" "")))
    (Nil)))))))))))))))))
  (prop identity (fn (s) (eq (regex-replace (internal.re "b+|é") "$0" s) s)))
  ; with no match, the text is unchanged whatever the replacement
  (prop none (fn (s t) (let ((u (from-chars (filter (fn (c) (not (eq c #\x))) (chars s)))))
    (eq (regex-replace (internal.re "x") t u) u)))))
(def regex-replace : (-> Regex String String (! [exn] String)) (fn (re rep s)
  (let ((ps (internal.pieces (map char->int (chars rep)) (Nil) (Nil))))
    (match (fold (fn (acc m) (match acc ((Pair at out)
              (Pair (match-end m) (Cons (internal.expand ps m) (Cons (substring at (match-start m) s) out))))))
            (Pair 0 (Nil)) (regex-find-all re s))
      ((Pair at out) (join "" (reverse (Cons (substring at (string-length s) s) out))))))))

; parts joined with the separators between them (one fewer separator than parts) (for the specs).
(def internal.interleave : (-> (List String) (List String) (! [] String)) (fn (parts seps) (match parts
  ((Nil) "")
  ((Cons p r) (match seps
    ((Nil) (join "" parts))
    ((Cons x rest) (string-append p (string-append x (internal.interleave r rest)))))))))

(spec regex-split : (-> Regex String (! [exn] (List String)))
  ; joining the parts with the matched separators gives s back
  (prop inverse (fn (s) (let ((re (internal.re ",|;+| |é*")))
    (eq (internal.interleave (regex-split re s) (map match-text (regex-find-all re s))) s))))
  (prop count (fn (s) (let ((re (internal.re "a")))
    (eq (length (regex-split re s)) (+ 1 (length (regex-find-all re s)))))))
  (prop examples (fn () (all (fn (b) b) (map (fn (c) (match c ((Pair p (Pair s want)) (eq (regex-split (internal.re p) s) want))))
    (Cons (Pair "," (Pair "a,b,,c" (Cons "a" (Cons "b" (Cons "" (Cons "c" (Nil)))))))
    (Cons (Pair "\\s+" (Pair " a  b " (Cons "" (Cons "a" (Cons "b" (Cons "" (Nil)))))))
    (Cons (Pair "" (Pair "ab" (Cons "" (Cons "a" (Cons "b" (Cons "" (Nil)))))))
    (Cons (Pair "x" (Pair "" (Cons "" (Nil))))
    (Cons (Pair "é" (Pair "aéb" (Cons "a" (Cons "b" (Nil)))))
    (Cons (Pair "x*" (Pair "éxé" (Cons "" (Cons "é" (Cons "é" (Cons "" (Nil)))))))
    (Nil))))))))))))
(def regex-split : (-> Regex String (! [exn] (List String))) (fn (re s)
  (match (fold (fn (acc m) (match acc ((Pair at out) (Pair (match-end m) (Cons (substring at (match-start m) s) out)))))
               (Pair 0 (Nil)) (regex-find-all re s))
    ((Pair at out) (reverse (Cons (substring at (string-length s) s) out))))))

; ---------------------------------------------------------------- the reference model

; A backtracking matcher over the AST, in continuation-passing style, with B15's rules stated
; directly: alternatives and repetitions try their options in priority order, and an unbounded
; repetition's empty iterations follow Go (see bt-loop). Exponential in general, so it
; runs on fuel: every node visited costs one, and with none left it gives up. A result is the fuel
; left (negative: it gave up) and the slots of the match, if any. (k f i caps) continues after a
; node matched up to byte i.
(def internal.bt : (-> String Int internal.Ast Int Int (List Int) (-> Int Int (List Int) (! [exn div] (Pair Int (Option (List Int))))) (! [exn div] (Pair Int (Option (List Int)))))
  (fn (s n a fuel i caps k) (if (<= fuel 0) (Pair -1 (None)) (let ((f (- fuel 1))) (match a
    ((AEmpty) (k f i caps))
    ((AClass neg rs) (let ((c (internal.at s n i)))
      (if (if (>= c 0) (internal.in-class? neg rs c) false) (k f (+ i (internal.width c)) caps) (Pair f (None)))))
    ((AAssert t) (if (internal.holds t i n (internal.word? (internal.prev-scalar s i)) (internal.at s n i)) (k f i caps) (Pair f (None))))
    ((ACat xs) (match xs
      ((Nil) (k f i caps))
      ((Cons x r) (internal.bt s n x f i caps (fn (f2 j cs) (internal.bt s n (ACat r) f2 j cs k))))))
    ((AAlt xs) (match xs
      ((Nil) (Pair f (None)))
      ((Cons x r) (match (internal.bt s n x f i caps k)
        ((Pair f2 (None)) (internal.bt s n (AAlt r) f2 i caps k))
        (found found)))))
    ((AGroup g x) (internal.bt s n x f i (internal.set-slot (* 2 g) i caps) (fn (f2 j cs) (k f2 j (internal.set-slot (+ 1 (* 2 g)) j cs)))))
    ((ARep lo hi greedy x) (internal.bt-rep s n lo hi greedy x f i caps k)))))))
; x repeated lo..hi times (hi < 0: unbounded), as Go compiles it: lo copies of x (lo - 1 before
; an unbounded loop), then nested optional copies up to hi, or the loop.
(def internal.bt-rep : (-> String Int Int Int Bool internal.Ast Int Int (List Int) (-> Int Int (List Int) (! [exn div] (Pair Int (Option (List Int))))) (! [exn div] (Pair Int (Option (List Int)))))
  (fn (s n lo hi greedy x f i caps k)
    (cond
      ((> lo (if (< hi 0) 1 0))
        (internal.bt s n x f i caps (fn (f2 j cs) (internal.bt-rep s n (- lo 1) (if (< hi 0) hi (- hi 1)) greedy x f2 j cs k))))
      ((eq hi 0) (k f i caps))
      (else (let ((more (fn (f1) (if (< hi 0) (internal.bt-loop s n true greedy x f1 i caps k)
                                    (internal.bt s n x f1 i caps (fn (f2 j cs) (internal.bt-rep s n 0 (- hi 1) greedy x f2 j cs k))))))
                  (stop (fn (f1) (k f1 i caps))))
        (if (eq lo 1) (more f)
          (match (if greedy (more f) (stop f))
            ((Pair f2 (None)) (if greedy (stop f2) (more f2)))
            (found found))))))))
; An unbounded loop's iterations from byte i, at least one (B15, Go's rule): the first may match
; the empty string, and then the loop ends; a later one that matches the empty string fails; after
; one that consumed input, another iteration or the end, in priority order.
(def internal.bt-loop : (-> String Int Bool Bool internal.Ast Int Int (List Int) (-> Int Int (List Int) (! [exn div] (Pair Int (Option (List Int))))) (! [exn div] (Pair Int (Option (List Int)))))
  (fn (s n first greedy x f i caps k)
    (internal.bt s n x f i caps (fn (f2 j cs)
      (if (eq j i) (if first (k f2 j cs) (Pair f2 (None)))
        (let ((again (fn (f3) (internal.bt-loop s n false greedy x f3 j cs k))) (stop (fn (f3) (k f3 j cs))))
          (match (if greedy (again f2) (stop f2))
            ((Pair f3 (None)) (if greedy (stop f3) (again f3)))
            (found found))))))))
; The model's leftmost-first match: the first start (a char boundary, from byte i) where bt
; succeeds, with slots for g groups.
; total: i rises by at least one byte on every call and the scan stops past n; bt, bt-rep and
; bt-loop run on fuel: every call to bt spends one unit, and the other two call only bt or their
; continuation.
(def internal.bt-find : (-> String internal.Ast Int Int Int (! [exn div] (Pair Int (Option (List Int))))) (fn (s ast g fuel i)
  (let ((n (string-length s)))
    (if (> i n) (Pair fuel (None))
      (match (internal.bt s n (AGroup 0 ast) fuel i (map (fn (_) -1) (range 0 (* 2 (+ g 1)))) (fn (f j cs) (Pair f (Some cs))))
        ((Pair f (None)) (internal.bt-find s ast g f (internal.after s n i)))
        (found found))))))
(assume-total internal.bt-find)

; ---------------------------------------------------------------- the corpus

; Whether a holds an unbounded repetition (for the corpus).
(def internal.loops? : (-> internal.Ast (! [] Bool)) (fn (a) (match a
  ((ACat xs) (internal.loops-in? xs))
  ((AAlt xs) (internal.loops-in? xs))
  ((ARep _ hi _ x) (if (< hi 0) true (internal.loops? x)))
  ((AGroup _ x) (internal.loops? x))
  (_ false))))
(def internal.loops-in? : (-> (List internal.Ast) (! [] Bool)) (fn (xs) (match xs
  ((Nil) false)
  ((Cons x r) (if (internal.loops? x) true (internal.loops-in? r))))))
; A small AST over a, b, é and space from xs (each Int picks a node; fuel bounds the depth), and
; the rest of xs; group numbers are not assigned here: printing and parsing number them. When
; strict, the body of an unbounded repetition that holds another one cannot match the empty string
; (a nullable one gets an a or é after it): there the Pike VM's visited set (Go's too) can end an
; iteration where no rule over the AST does (on "abb", Go's (?:a+?|b*?)+ matches "ab": the next
; iteration's b*? was already visited at that position; the rule would take "abb"). Literals a, b
; and é appear only as leaves at the depth limit (fuel 0); above it a leaf is a class, . or an
; assertion. x's sign picks one more bit of each node: whether a repetition is greedy, whether
; [a-b] is negated, and the literal after a nullable loop body.
; total: fuel falls on every call that recurses.
(def internal.gen-ast : (-> Int Bool (List Int) (! [exn div] (Pair internal.Ast (List Int)))) (fn (fuel strict xs) (match xs
  ((Nil) (Pair (internal.lit false 97) (Nil)))
  ((Cons x r) (let ((pick (if (<= fuel 0) (abs (% x 6)) (+ 3 (abs (% x 10))))) (sign (>= x 0))
                    (sub (fn (u) (internal.gen-ast (- fuel 1) strict r)))
                    (body (fn (a) (if (if strict (if (internal.nullable? a) (internal.loops? a) false) false)
                                      (ACat (Cons a (Cons (internal.lit false (if sign 97 233)) (Nil)))) a))))
    (cond
      ((eq pick 0) (Pair (internal.lit false 97) r))
      ((eq pick 1) (Pair (internal.lit false 98) r))
      ((eq pick 2) (Pair (internal.lit false 233) r))
      ((eq pick 3) (Pair (AClass sign (Cons (Pair 97 98) (Nil))) r))
      ((eq pick 4) (Pair (AClass true (Cons (Pair 10 10) (Nil))) r))
      ((eq pick 5) (Pair (AAssert (abs (% (/ x 13) 3))) r))
      ((eq pick 6) (match (sub unit) ((Pair a r2) (match (internal.gen-ast (- fuel 1) strict r2) ((Pair b r3) (Pair (ACat (Cons a (Cons b (Nil)))) r3))))))
      ((eq pick 7) (match (sub unit) ((Pair a r2) (match (internal.gen-ast (- fuel 1) strict r2) ((Pair b r3) (Pair (AAlt (Cons a (Cons b (Nil)))) r3))))))
      ((eq pick 8) (match (sub unit) ((Pair a r2) (Pair (ARep 0 -1 sign (body a)) r2))))
      ((eq pick 9) (match (sub unit) ((Pair a r2) (Pair (ARep 1 -1 sign (body a)) r2))))
      ((eq pick 10) (match (sub unit) ((Pair a r2) (Pair (ARep 0 1 sign a) r2))))
      ((eq pick 11) (match (sub unit) ((Pair a r2) (let ((lo (abs (% (/ x 13) 3)))) (Pair (ARep lo (+ lo (abs (% (/ x 39) 3))) sign a) r2)))))
      (else (match (sub unit) ((Pair a r2) (Pair (AGroup 1 a) r2))))))))))
(assume-total internal.gen-ast)
; A pattern printed from a generated AST (for the laws).
(def internal.gen-pattern : (-> Int Bool (List Int) (! [exn] String)) (fn (fuel strict xs)
  (match (internal.gen-ast fuel strict xs) ((Pair a _) (internal.print-ast a)))))
; An input of at most 8 scalars over a, b, é and space.
(def internal.gen-input : (-> (List Int) (! [exn] String)) (fn (ys)
  (join "" (map (fn (y) (let ((k (abs (% y 4)))) (cond ((eq k 0) "a") ((eq k 1) "b") ((eq k 2) "é") (else " ")))) (take 8 ys)))))

; Printing a generated AST gives a pattern that parses, and printing the parse gives the same text.
(law internal.print-parses (fn (xs) (let ((p (internal.gen-pattern 4 false xs)))
  (match (internal.parse p)
    ((Ok (Pair ast _)) (eq (internal.print-ast ast) p))
    ((Err _) false)))))
; The model's fuel per trial: the corpus used at most 911 of these 5,000 (measured, 32,000 trials).
(def internal.bt-fuel : Int 5000)
; The Pike VM agrees with backtracking: same match, same groups (spec §3.1). (A trial on which
; the model runs out of fuel passes.)
(law internal.agrees-with-backtracking (fn (xs ys) (let ((p (internal.gen-pattern 4 true xs)) (s (internal.gen-input ys)))
  (match (internal.parse p)
    ((Ok (Pair ast (Pair g _))) (match (regex-compile p)
      ((Ok re) (match (internal.bt-find s ast g internal.bt-fuel 0)
        ((Pair f want) (if (< f 0) true (eq (internal.find-at re s 0 false) want)))))
      ((Err _) false)))
    ((Err _) false)))))
; Splitting inverts joining with the separators, on generated patterns.
(law internal.split-inverts (fn (xs ys) (let ((p (internal.gen-pattern 3 false xs)) (s (internal.gen-input ys)))
  (match (regex-compile p)
    ((Ok re) (eq (internal.interleave (regex-split re s) (map match-text (regex-find-all re s))) s))
    ((Err _) false)))))
