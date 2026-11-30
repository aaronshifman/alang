; std.int: Int helpers. Ints are 63-bit and wrap like the builtins (+ - *).
(namespace std.int)
(use std.list)

; Whether |x| < 1000: arithmetic on such values cannot overflow.
(def internal.small? (fn (x) (if (> x -1000) (< x 1000) false)))

(spec min : (-> Int Int (! [] Int))
  (prop one-of (fn (a b) (let ((m (min a b))) (if (eq m a) true (eq m b)))))
  (prop below-both (fn (a b) (let ((m (min a b))) (if (<= m a) (<= m b) false))))
  (prop example (fn () (if (eq (min 3 -2) -2) (eq (min -2 3) -2) false))))
(def min : (-> Int Int (! [] Int)) (fn (a b) (if (<= a b) a b)))

(spec max : (-> Int Int (! [] Int))
  (prop one-of (fn (a b) (let ((m (max a b))) (if (eq m a) true (eq m b)))))
  (prop above-both (fn (a b) (let ((m (max a b))) (if (>= m a) (>= m b) false))))
  (prop example (fn () (if (eq (max 3 -2) 3) (eq (max -2 3) 3) false))))
(def max : (-> Int Int (! [] Int)) (fn (a b) (if (>= a b) a b)))

(spec abs : (-> Int (! [] Int))
  (prop non-negative (fn (x) (if (eq x -4611686018427387904) true (>= (abs x) 0))))
  (prop one-of (fn (x) (let ((y (abs x))) (if (eq y x) true (eq y (- 0 x))))))
  (prop negation (fn (x) (eq (abs (- 0 x)) (abs x))))
  (prop int-min (fn () (eq (abs -4611686018427387904) -4611686018427387904)))
  (prop examples (fn () (if (eq (abs -3) 3) (if (eq (abs 4) 4) (eq (abs 0) 0) false) false))))
(def abs : (-> Int (! [] Int)) (fn (x) (if (< x 0) (- 0 x) x)))

(spec clamp : (-> Int Int Int (! [] Int))
  (prop within (fn (x lo hi) (if (<= lo hi) (let ((c (clamp lo hi x))) (if (<= lo c) (<= c hi) false)) true)))
  (prop inside (fn (x lo hi) (if (<= lo x) (if (<= x hi) (eq (clamp lo hi x) x) true) true)))
  (prop inverted (fn (x lo hi) (if (> lo hi) (eq (clamp lo hi x) lo) true)))
  (prop examples (fn () (if (eq (clamp 0 10 -5) 0) (if (eq (clamp 0 10 15) 10) (eq (clamp 0 10 5) 5) false) false))))
(def clamp : (-> Int Int Int (! [] Int)) (fn (lo hi x) (max lo (min x hi))))

; With p a power of two and bp = b^p: (Pair r acc), r = n mod p and acc = b^(n - r). It
; recurses with 2p while 2p <= n, then on the way back takes p out of the remainder when it
; fits: square-and-multiply from the top bit, without / or % (they would add exn). So
; (internal.pow-up n 1 b) is (Pair 0 b^n), wrapping like *.
; total for p >= 1 (its only caller, pow, passes p = 1 and n >= 0): p doubles on every call and
; only while p <= n - p, so there are at most 62 calls. p <= 0 would loop.
(def internal.pow-up (fn (n p bp)
  (match (if (<= p (- n p)) (internal.pow-up n (+ p p) (* bp bp)) (Pair n 1))
    ((Pair r acc) (if (>= r p) (Pair (- r p) (* acc bp)) (Pair r acc))))))
(assume-total internal.pow-up)

; b^k by k multiplications: the model for pow.
(def internal.pow-model (fn (b k) (fold (fn (acc _) (* acc b)) 1 (range 0 k))))

; k = n folded onto 0.. (n < 0 maps to -1 - n), so a generated n gives a usable exponent.
(def internal.exponent (fn (n) (if (< n 0) (- -1 n) n)))

(spec pow : (-> Int Int (! [] (Option Int)))
  (prop negative (fn (b n) (eq (pow b (- -1 (internal.exponent n))) (None))))
  (prop zero (fn (b) (eq (pow b 0) (Some 1))))
  (prop step (fn (b n) (let ((k (internal.exponent n)))
    (if (< k 64)
        (eq (pow b (+ k 1)) (match (pow b k) ((Some p) (Some (* b p))) ((None) (None))))
        true))))
  (prop model (fn (b n) (let ((k (internal.exponent n)))
    (if (< k 200) (eq (pow b k) (Some (internal.pow-model b k))) true))))
  (prop examples (fn () (if (eq (pow 2 10) (Some 1024))
                            (if (eq (pow -3 3) (Some -27)) (eq (pow 0 0) (Some 1)) false)
                            false)))
  (prop large (fn () (if (eq (pow 2 62) (Some -4611686018427387904))
                         (if (eq (pow -1 4611686018427387903) (Some -1))
                             (eq (pow 1 4611686018427387903) (Some 1))
                             false)
                         false))))
(def pow : (-> Int Int (! [] (Option Int))) (fn (b n) (if (< n 0) (None)
  (match (internal.pow-up n 1 b) ((Pair _ acc) (Some acc))))))
; pow's algorithm is in internal.pow-up; the gate also mutates it under this law (LAW_TARGETS).
(law pow-is-repeated-multiplication (fn (b n) (let ((k (internal.exponent n)))
  (if (< k 200) (eq (pow b k) (Some (internal.pow-model b k))) true))))

(spec gcd : (-> Int Int (! [exn] Int))
  (prop divides (fn (a b) (let ((g (gcd a b)))
    (if (eq g 0) (if (eq a 0) (eq b 0) false) (if (eq (% a g) 0) (eq (% b g) 0) false)))))
  (prop zero (fn (a) (eq (gcd a 0) (abs a))))
  (prop symmetric (fn (a b) (eq (gcd a b) (gcd b a))))
  (prop euclid (fn (a b) (if (internal.small? a) (if (internal.small? b)
    (eq (gcd a b) (gcd (- a b) b)) true) true)))
  (prop scales (fn (a b k) (if (internal.small? a) (if (internal.small? b) (if (internal.small? k)
    (eq (gcd (* a k) (* b k)) (* (abs k) (gcd a b))) true) true) true)))
  (prop examples (fn () (if (eq (gcd 12 18) 6) (if (eq (gcd -12 18) 6) (if (eq (gcd 12 -18) 6)
    (if (eq (gcd 7 13) 1) (eq (gcd 0 0) 0) false) false) false) false)))
  (prop int-min (fn () (if (eq (gcd -4611686018427387904 0) -4611686018427387904)
                           (eq (gcd -4611686018427387904 -1) 1)
                           false))))
; total: |a % b| < |b|, so the second argument's magnitude falls on every call until it is 0.
(def gcd : (-> Int Int (! [exn div] Int)) (fn (a b) (if (eq b 0) (abs a) (gcd b (% a b)))))
(assume-total gcd)
