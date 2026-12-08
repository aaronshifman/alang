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
  (prop examples (fn () (eq (map internal.word? (Cons 47 (Cons 48 (Cons 57 (Cons 58 (Cons 64 (Cons 65 (Cons 90 (Cons 91 (Cons 94 (Cons 95 (Cons 96 (Cons 97 (Cons 122 (Cons 123 (Cons 233 (Nil)))))))))))))))))
    (Cons false (Cons true (Cons true (Cons false (Cons false (Cons true (Cons true (Cons false (Cons false (Cons true (Cons false (Cons true (Cons true (Cons false (Cons false (Nil))))))))))))))))))))
(def internal.word? : (-> Int (! [] Bool)) (fn (c) (internal.in-class? false internal.word-ranges c)))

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
