; std.fmt: formatting beyond show. Integers zero-padded, in hex and binary, and with thousands
; separators; strings padded with spaces; Floats fixed, scientific and as percentages (the
; shortest decimal show prints, rounded half away from zero; N5b Q3); and templates whose {} holes
; take arguments in order. For a template written in source, #f"…{EXPR}…" is shorter; fmt-template
; is for templates that are data. Subject last (S1): widths, digits and templates first.
(namespace std.fmt)
(use std.list)
(use std.string)
(use std.option)
(use std.int)

; A template fmt-template refuses: the byte offset in the template and why.
(data FmtError (FmtError Int String))

; ---------------------------------------------------------------- integers

; The digits of |n|: show's text without its sign, so -2^62 (whose negation wraps) works too.
(spec internal.magnitude : (-> Int (! [exn] String))
  (prop signed (fn (n) (eq (string-append (if (< n 0) "-" "") (internal.magnitude n)) (show n))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.magnitude 42) "42") (Cons (eq (internal.magnitude -42) "42")
    (Cons (eq (internal.magnitude 0) "0")
    (Cons (eq (internal.magnitude -4611686018427387904) "4611686018427387904") (Nil)))))))))
(def internal.magnitude : (-> Int (! [exn] String)) (fn (n)
  (let ((s (show n))) (if (< n 0) (substring 1 (string-length s) s) s))))

(spec fmt-int-pad : (-> Int Int (! [exn] String))
  (prop value (fn (w n) (eq (to-int (fmt-int-pad (% w 30) n)) (Some n))))
  (prop width (fn (w n) (let ((k (% (abs w) 30)) (s (show n)))
    (if (> k (string-length s)) (eq (string-length (fmt-int-pad k n)) k) (eq (fmt-int-pad k n) s)))))
  (prop sign (fn (w n) (eq (starts-with "-" (fmt-int-pad (% w 30) n)) (< n 0))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (fmt-int-pad 5 42) "00042")
    (Cons (eq (fmt-int-pad 5 -42) "-0042")
    (Cons (eq (fmt-int-pad 2 1234) "1234")
    (Cons (eq (fmt-int-pad 0 0) "0")
    (Cons (eq (fmt-int-pad -3 7) "7")
    (Cons (eq (fmt-int-pad 3 -1) "-01")
    (Cons (eq (fmt-int-pad 21 -4611686018427387904) "-04611686018427387904")
    (Cons (eq (fmt-int-pad -4611686018427387904 -3) "-3")
    (Nil)))))))))))))
; Below width 1 a negative n is just its text, and (- width 1) cannot wrap at the most negative
; width.
(def fmt-int-pad : (-> Int Int (! [exn] String)) (fn (width n)
  (if (< n 0)
      (if (< width 1) (show n) (string-append "-" (pad-left (- width 1) #\0 (internal.magnitude n))))
      (pad-left width #\0 (show n)))))

(def internal.hex-chars : String "0123456789abcdef")
; The digits of ds from the first non-zero one ((Cons 0 (Nil)) when all are zero).
(spec internal.drop-zeros : (-> (List Int) (! [] (List Int)))
  ; k zeros (k folded into 0..7) before a non-zero digit h are dropped, and nothing after h.
  (prop strips (fn (k d xs) (let ((h (if (eq d 0) 1 d)))
    (eq (internal.drop-zeros (append (map (fn (_) 0) (range 0 (bit-and k 7))) (Cons h xs))) (Cons h xs)))))
  (prop all-zero (fn (k) (eq (internal.drop-zeros (map (fn (_) 0) (range 0 (bit-and k 7)))) (Cons 0 (Nil)))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.drop-zeros (Cons 0 (Cons 0 (Cons 1 (Cons 0 (Nil)))))) (Cons 1 (Cons 0 (Nil))))
    (Cons (eq (internal.drop-zeros (Cons 1 (Cons 0 (Nil)))) (Cons 1 (Cons 0 (Nil))))
    (Cons (eq (internal.drop-zeros (Cons 0 (Cons 0 (Nil)))) (Cons 0 (Nil)))
    (Cons (eq (internal.drop-zeros (Nil)) (Cons 0 (Nil))) (Nil)))))))))
(def internal.drop-zeros : (-> (List Int) (! [] (List Int))) (fn (ds) (match ds
  ((Nil) (Cons 0 (Nil)))
  ((Cons d r) (if (eq d 0) (internal.drop-zeros r) ds)))))
; u's 63-bit pattern read unsigned, in base 2^bits with count digits (most significant first),
; without leading zeros. Read unsigned, -2^62 is 2^62: the magnitude of the most negative Int.
(spec internal.radix : (-> Int Int Int (! [exn] String))
  ; read back in base 16 or 2, wrapping as Int arithmetic does, the digits give u again.
  (prop value (fn (hex u) (let ((s (if hex (internal.radix 4 16 u) (internal.radix 1 63 u))))
    (eq (internal.digits-value (if hex 16 2) s) u))))
  (prop no-leading-zero (fn (hex u) (let ((s (if hex (internal.radix 4 16 u) (internal.radix 1 63 u))))
    (if (eq s "0") (eq u 0) (not (starts-with "0" s))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.radix 4 16 255) "ff") (Cons (eq (internal.radix 4 16 0) "0")
    (Cons (eq (internal.radix 4 16 -1) "7fffffffffffffff") (Cons (eq (internal.radix 1 63 -1) (repeat 63 "1"))
    (Cons (eq (internal.radix 4 16 -4611686018427387904) "4000000000000000")
    (Cons (eq (internal.radix 3 21 8) "10") (Nil)))))))))))
(def internal.radix : (-> Int Int Int (! [exn] String)) (fn (bits count u)
  (let ((mask (- (shift-left bits 1) 1)))
    (from-chars (map (fn (d) (string-char-at d internal.hex-chars))
                     (internal.drop-zeros (map (fn (i) (bit-and (shift-right-logical (* bits i) u) mask))
                                               (reverse (range 0 count)))))))))
; n's sign, then the digits of |n| in base 2^bits (count digits are enough for 2^62).
(spec internal.signed : (-> Int Int Int (! [exn] String))
  (prop value (fn (hex n) (let ((s (if hex (internal.signed 4 16 n) (internal.signed 1 63 n))) (base (if hex 16 2)))
    (if (< n 0)
        (if (starts-with "-" s) (eq (internal.digits-value base (internal.magnitude-text s)) (- 0 n)) false)
        (eq (internal.digits-value base s) n)))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (internal.signed 4 16 -255) "-ff") (Cons (eq (internal.signed 4 16 255) "ff")
    (Cons (eq (internal.signed 4 16 0) "0") (Cons (eq (internal.signed 1 63 -1) "-1")
    (Cons (eq (internal.signed 4 16 -4611686018427387904) "-4000000000000000") (Nil))))))))))
(def internal.signed : (-> Int Int Int (! [exn] String)) (fn (bits count n)
  (if (< n 0) (string-append "-" (internal.radix bits count (- 0 n))) (internal.radix bits count n))))
; The value of lowercase hex or binary digits (the model for the specs). A non-digit reads as 99,
; so the value comes out wrong and the props fail.
(def internal.digits-value : (-> Int String (! [exn] Int)) (fn (base s)
  (fold (fn (acc c) (+ (* acc base) (match (string-find (char->string c) internal.hex-chars) ((Some i) i) ((None) 99))))
        0 (chars s))))
; s without a leading "-" (for the specs).
(def internal.magnitude-text : (-> String (! [exn] String)) (fn (s)
  (if (starts-with "-" s) (substring 1 (string-length s) s) s)))

(spec fmt-hex : (-> Int (! [exn] String))
  (prop value (fn (n) (let ((s (fmt-hex n)))
    (if (< n 0)
        (if (starts-with "-" s) (eq (internal.digits-value 16 (internal.magnitude-text s)) (- 0 n)) false)
        (eq (internal.digits-value 16 s) n)))))
  (prop no-leading-zero (fn (n) (let ((s (internal.magnitude-text (fmt-hex n))))
    (if (eq s "0") (eq n 0) (not (starts-with "0" s))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (fmt-hex 255) "ff") (Cons (eq (fmt-hex -255) "-ff") (Cons (eq (fmt-hex 0) "0")
    (Cons (eq (fmt-hex 4611686018427387903) "3fffffffffffffff")
    (Cons (eq (fmt-hex -4611686018427387904) "-4000000000000000") (Nil))))))))))
(def fmt-hex : (-> Int (! [exn] String)) (fn (n) (internal.signed 4 16 n)))

(spec fmt-bin : (-> Int (! [exn] String))
  (prop value (fn (n) (let ((s (fmt-bin n)))
    (if (< n 0)
        (if (starts-with "-" s) (eq (internal.digits-value 2 (internal.magnitude-text s)) (- 0 n)) false)
        (eq (internal.digits-value 2 s) n)))))
  (prop no-leading-zero (fn (n) (let ((s (internal.magnitude-text (fmt-bin n))))
    (if (eq s "0") (eq n 0) (not (starts-with "0" s))))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (fmt-bin 5) "101") (Cons (eq (fmt-bin -2) "-10") (Cons (eq (fmt-bin 0) "0")
    (Cons (eq (string-length (fmt-bin 4611686018427387903)) 62)
    (Cons (eq (fmt-bin -4611686018427387904) (string-append "-1" (repeat 62 "0"))) (Nil))))))))))
(def fmt-bin : (-> Int (! [exn] String)) (fn (n) (internal.signed 1 63 n)))

(spec fmt-thousands : (-> Int (! [exn] String))
  (prop digits (fn (n) (eq (replace "," "" (fmt-thousands n)) (show n))))
  (prop groups (fn (n) (match (split "," (internal.magnitude-text (fmt-thousands n)))
    ((Cons g rest) (if (if (>= (string-length g) 1) (<= (string-length g) 3) false)
                       (all (fn (x) (eq (string-length x) 3)) rest) false))
    ((Nil) false))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (fmt-thousands 1234567) "1,234,567") (Cons (eq (fmt-thousands -1234) "-1,234")
    (Cons (eq (fmt-thousands 999) "999") (Cons (eq (fmt-thousands 0) "0")
    (Cons (eq (fmt-thousands -4611686018427387904) "-4,611,686,018,427,387,904") (Nil))))))))))
(def fmt-thousands : (-> Int (! [exn] String)) (fn (n)
  (let ((g (join "," (reverse (map (fn (c) (from-chars (reverse c))) (chunks 3 (reverse (chars (internal.magnitude n)))))))))
    (if (< n 0) (string-append "-" g) g))))

; ---------------------------------------------------------------- strings

(spec fmt-pad-left : (-> Int String (! [exn] String))
  (prop is-pad-left (fn (w s) (let ((k (% w 40))) (eq (fmt-pad-left k s) (pad-left k #\space s)))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (fmt-pad-left 4 "ab") "  ab") (Cons (eq (fmt-pad-left 3 "é") "  é")
    (Cons (eq (fmt-pad-left 1 "abc") "abc") (Nil))))))))
(def fmt-pad-left : (-> Int String (! [exn] String)) (fn (width s) (pad-left width #\space s)))

(spec fmt-pad-right : (-> Int String (! [exn] String))
  (prop is-pad-right (fn (w s) (let ((k (% w 40))) (eq (fmt-pad-right k s) (pad-right k #\space s)))))
  (prop examples (fn () (all (fn (b) b)
    (Cons (eq (fmt-pad-right 4 "ab") "ab  ") (Cons (eq (fmt-pad-right 3 "é") "é  ")
    (Cons (eq (fmt-pad-right 1 "abc") "abc") (Nil))))))))
(def fmt-pad-right : (-> Int String (! [exn] String)) (fn (width s) (pad-right width #\space s)))
