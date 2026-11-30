; std.float: Float helpers. Floats are IEEE-754 doubles, as in the builtins (+. -. *. /. <.):
; NaN is one value under eq/compare/hash, and eq tells -0.0 from 0.0 where <=. does not.
(namespace std.float)
(use std.char)
(use std.string)

; ---------------------------------------------------------------- internals

; |x|, with |-0.0| = 0.0 and |NaN| = NaN.
(spec internal.fabs : (-> Float (! [] Float))
  (prop non-negative (fn (x) (if (is-nan x) (is-nan (internal.fabs x)) (<=. 0.0 (internal.fabs x)))))
  (prop one-of (fn (x) (let ((a (internal.fabs x))) (if (eq a x) true (eq a (-. 0.0 x))))))
  (prop examples (fn () (if (eq (internal.fabs -2.5) 2.5) (if (eq (internal.fabs 3.0) 3.0)
    (if (eq (internal.fabs -0.0) 0.0) (if (eq (internal.fabs 0.0) 0.0) (eq (internal.fabs #-inf) #inf) false) false) false) false))))
(def internal.fabs : (-> Float (! [] Float)) (fn (x) (if (<=. x 0.0) (-. 0.0 x) x)))   ; 0.0 - -0.0 is 0.0

; Numeric equality, the model the properties compare with: -0.0 = 0.0, NaN equals nothing (eq
; tells the zeros apart and has NaN = NaN). The implementations write it out: as a call, the
; argument swap of a symmetric test is a mutant no property can kill.
(def internal.same : (-> Float Float (! [] Bool)) (fn (x y) (if (<=. x y) (<=. y x) false)))
; 2^52: from here on every double is a whole number, so rounding changes nothing.
(def internal.whole-from : Float 4503599627370496.0)
; A finite t mapped into [0, 1]: |t| / (1 + |t|), so a generated t is a usable lerp parameter.
(def internal.to-unit : (-> Float (! [] Float)) (fn (t) (let ((a (internal.fabs t))) (/. a (+. 1.0 a)))))

; ---------------------------------------------------------------- min, max, clamp, sign

(spec float-min : (-> Float Float (! [] Float))
  (prop nan-left (fn (y) (is-nan (float-min #nan y))))
  (prop nan-right (fn (x) (is-nan (float-min x #nan))))
  (prop an-argument (fn (x y) (let ((m (float-min x y))) (if (eq m x) true (eq m y)))))
  (prop below-both (fn (x y) (if (if (is-nan x) true (is-nan y)) true
    (let ((m (float-min x y))) (if (<=. m x) (<=. m y) false)))))
  (prop commutes (fn (x y) (eq (float-min x y) (float-min y x))))
  (prop signed-zero (fn () (if (eq (float-min 0.0 -0.0) -0.0) (eq (float-min -0.0 0.0) -0.0) false)))
  (prop nan-and-zero (fn () (if (is-nan (float-min -0.0 #nan)) (is-nan (float-min #nan -0.0)) false))))
; Equal non-NaN arguments are the same number but for the sign of a zero, so the last test only
; picks the zero: x when it is -0.0, else y.
(def float-min : (-> Float Float (! [] Float)) (fn (x y)
  (if (is-nan x) x (if (is-nan y) y (if (<. x y) x (if (<. y x) y (if (eq x -0.0) x y)))))))

(spec float-max : (-> Float Float (! [] Float))
  (prop nan-left (fn (y) (is-nan (float-max #nan y))))
  (prop nan-right (fn (x) (is-nan (float-max x #nan))))
  (prop an-argument (fn (x y) (let ((m (float-max x y))) (if (eq m x) true (eq m y)))))
  (prop above-both (fn (x y) (if (if (is-nan x) true (is-nan y)) true
    (let ((m (float-max x y))) (if (<=. x m) (<=. y m) false)))))
  (prop commutes (fn (x y) (eq (float-max x y) (float-max y x))))
  (prop signed-zero (fn () (if (eq (float-max 0.0 -0.0) 0.0) (eq (float-max -0.0 0.0) 0.0) false)))
  (prop nan-and-zero (fn () (if (is-nan (float-max 0.0 #nan)) (is-nan (float-max #nan 0.0)) false))))
; As float-min, the last test picks the zero: x when it is 0.0, else y.
(def float-max : (-> Float Float (! [] Float)) (fn (x y)
  (if (is-nan x) x (if (is-nan y) y (if (<. x y) y (if (<. y x) x (if (eq x 0.0) x y)))))))

(spec float-clamp : (-> Float Float Float (! [] Float))
  (prop within (fn (x lo hi) (if (if (<=. lo hi) (not (is-nan x)) false)
    (let ((r (float-clamp lo hi x))) (if (<=. lo r) (<=. r hi) false)) true)))
  (prop identity-inside (fn (x lo hi) (if (if (<=. lo x) (<=. x hi) false)
    (internal.same (float-clamp lo hi x) x) true)))
  (prop nan (fn (lo hi) (is-nan (float-clamp lo hi #nan))))
  (prop crossed-bounds (fn (x lo hi) (if (if (<. hi lo) (not (is-nan x)) false) (eq (float-clamp lo hi x) lo) true)))
  (prop examples (fn () (if (eq (float-clamp 0.0 1.0 -5.0) 0.0) (if (eq (float-clamp 0.0 1.0 5.0) 1.0)
    (if (eq (float-clamp 0.0 1.0 0.25) 0.25) (if (is-nan (float-clamp #nan 1.0 0.5)) (is-nan (float-clamp 0.0 #nan 0.5))
      false) false) false) false))))
(def float-clamp : (-> Float Float Float (! [] Float)) (fn (lo hi x) (float-max lo (float-min x hi))))

(spec float-sign : (-> Float (! [] Float))
  (prop cases (fn (x) (if (is-nan x) (is-nan (float-sign x))
    (let ((s (float-sign x))) (if (<. 0.0 x) (eq s 1.0) (if (<. x 0.0) (eq s -1.0) (eq s x)))))))
  (prop magnitude (fn (x) (if (if (is-nan x) true (is-infinite x)) true
    (internal.same (*. (float-sign x) (internal.fabs x)) x)))))
(def float-sign : (-> Float (! [] Float)) (fn (x) (if (<. 0.0 x) 1.0 (if (<. x 0.0) -1.0 x))))

; ---------------------------------------------------------------- lerp, approx-eq, round-to

(spec lerp : (-> Float Float Float (! [] Float))
  (prop at-zero (fn (a b) (if (eq (lerp a b 0.0) a) (eq (lerp a b -0.0) a) false)))
  (prop at-one (fn (a b) (eq (lerp a b 1.0) b)))
  (prop within (fn (a b t0) (if (if (is-finite a) (if (is-finite b) (is-finite t0) false) false)
    (let ((t (internal.to-unit t0)) (lo (float-min a b)) (hi (float-max a b))
          (tol (*. 4.0 (*. float-epsilon (+. (internal.fabs a) (internal.fabs b))))))
      (let ((r (lerp a b t))) (if (<=. (-. lo tol) r) (<=. r (+. hi tol)) false)))
    true)))
  (prop midpoint (fn () (if (eq (lerp 2.0 4.0 0.5) 3.0) (if (eq (lerp 2.0 4.0 0.25) 2.5) (eq (lerp 4.0 2.0 0.25) 3.5) false) false)))
  (prop extrapolates (fn () (if (eq (lerp 2.0 4.0 -1.0) 0.0) (eq (lerp 2.0 4.0 2.0) 6.0) false)))
  ; a + t (b - a) when b - a is finite: 0.39 here, where (1 - t) a + t b gives 0.39000000000000007.
  (prop difference-form (fn () (eq (lerp 0.1 3.0 0.1) 0.39)))
  (prop large (fn () (all (fn (p) (match p ((Pair (Pair (Pair a b) t) want) (eq (lerp a b t) want))))
    (Cons (Pair (Pair (Pair -1.7976931348623157e308 1.7976931348623157e308) 0.5) 0.0)   ; b - a overflows
    (Cons (Pair (Pair (Pair #inf #inf) 0.5) #inf) (Cons (Pair (Pair (Pair #inf #inf) 2.0) #inf)   ; equal ends
    (Cons (Pair (Pair (Pair -0.0 0.0) 0.5) -0.0) (Nil)))))))))
; Equal ends give a (so (lerp #inf #inf t) is #inf); when b - a overflows, the weighted sum
; (1 - t) a + t b, which cannot.
(def lerp : (-> Float Float Float (! [] Float)) (fn (a b t)
  (if (if (<=. t 0.0) (<=. 0.0 t) false) a (if (eq t 1.0) b (if (if (<=. a b) (<=. b a) false) a
    (let ((d (-. b a))) (if (is-finite d) (+. a (*. t d)) (+. (*. (-. 1.0 t) a) (*. t b)))))))))

(spec approx-eq : (-> Float Float Float Float (! [] Bool))
  (prop reflexive (fn (rel abs x) (eq (approx-eq rel abs x x) (not (is-nan x)))))
  (prop symmetric (fn (rel abs x y) (eq (approx-eq rel abs x y) (approx-eq rel abs y x))))
  (prop nan (fn (rel abs y) (not (approx-eq rel abs #nan y))))
  ; Widening both tolerances keeps a pair approx-equal. t + |t| is 2t for t >= 0 and 0 for a
  ; finite t < 0, never less than t, so a generated tolerance widens without a second input.
  (prop monotone (fn (rel abs x y) (if (approx-eq rel abs x y)
    (approx-eq (+. rel (internal.fabs rel)) (+. abs (internal.fabs abs)) x y) true)))
  (prop examples (fn () (if (approx-eq 0.0 0.1 1.0 1.05) (if (not (approx-eq 0.0 0.01 1.0 1.05))
    (if (approx-eq 1.0e-9 0.0 1.0e10 (+. 1.0e10 1.0)) (if (not (approx-eq 1.0e-12 0.0 1.0e10 (+. 1.0e10 1.0)))
    (if (approx-eq 0.0 0.0 #inf #inf) (if (not (approx-eq 1.0 1.0 #inf #-inf)) (not (approx-eq 0.0 1.0 1.7976931348623157e308 #inf)) false) false) false) false) false) false)))
  (prop boundaries (fn () (if (approx-eq 0.0 1.0 1.0 2.0) (if (approx-eq 0.5 0.0 1.0 2.0)
    (if (approx-eq 0.5 0.0 2.0 1.0) (if (not (approx-eq 0.25 0.0 1.0 2.0)) (approx-eq 0.0 0.0 0.0 -0.0) false) false) false) false)))
  (prop infinite-tolerance (fn () (if (not (approx-eq #inf #inf #inf 1.0)) (not (approx-eq #inf #inf 1.0 #inf)) false)))
  (prop relative-near-zero (fn () (not (approx-eq 1.0e-9 0.0 1.0e-20 0.0)))))
(def approx-eq : (-> Float Float Float Float (! [] Bool)) (fn (rel abs x y)
  (if (if (<=. x y) (<=. y x) false) true
    (if (if (is-finite x) (is-finite y) false)
      (let ((d (internal.fabs (-. x y))))
        (if (<=. d abs) true (<=. d (*. rel (float-max (internal.fabs x) (internal.fabs y))))))
      false))))

(spec round-to : (-> Int Float (! [] Float))
  (prop non-finite (fn (n x) (if (is-finite x) true (eq (round-to n x) x))))
  (prop stays-finite (fn (n x) (if (is-finite x) (is-finite (round-to n x)) true)))
  (prop zero-digits (fn (x) (eq (round-to 0 x) (round x))))
  (prop close (fn (k x) (let ((d (- (bit-and k 15) 7))) (if (if (is-finite x) (<. (internal.fabs x) 1.0e15) false)
    (<=. (internal.fabs (-. (round-to d x) x))
         (+. (*. 0.5 (powf 10.0 (int->float (- 0 d)))) (*. 4.0 (*. float-epsilon (internal.fabs x)))))
    true))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair n x) want) (eq (round-to n x) want))))
    (Cons (Pair (Pair 2 3.14159) 3.14) (Cons (Pair (Pair 1 2.25) 2.3) (Cons (Pair (Pair -2 1250.0) 1300.0)
    (Cons (Pair (Pair 2 -0.001) -0.0)
    (Cons (Pair (Pair 2 1.005) 1.0)             ; 1.005 * 100 is 100.49999999999999, so no tie
    (Cons (Pair (Pair -1 25.0) 30.0) (Nil))))))))))
  ; Mutant killers, each pinning one branch of round-to.
  (prop extremes (fn () (all (fn (p) (match p ((Pair (Pair n x) want) (eq (round-to n x) want))))
    (Cons (Pair (Pair 400 1.5) 1.5)                                   ; 10^400 is inf: x * k is not below 2^52
    (Cons (Pair (Pair -308 1.7976931348623157e308) 1.7976931348623157e308)   ; 2.0e308 overflows: x
    (Cons (Pair (Pair -400 5.0) 0.0)                                  ; 10^400 is inf: (*. 0.0 x)
    (Cons (Pair (Pair -4611686018427387904 -5.0) -0.0)                ; least Int: negated as a Float, no wrap
    (Cons (Pair (Pair 4611686018427387903 2.5) 2.5)                   ; greatest Int: inf scale
    (Cons (Pair (Pair -400 #inf) #inf) (Nil))))))))))                 ; the is-finite test: 0 * inf would be NaN
  (prop already-whole (fn () (all (fn (p) (match p ((Pair (Pair n x) want) (eq (round-to n x) want))))
    (Cons (Pair (Pair 7 450359962.73704964) 450359962.73704964)       ; x * 10^7 is exactly 2^52: x, not 2^52 / 10^7
    (Cons (Pair (Pair 2 1.2345678901234568e17) 1.2345678901234568e17) ; y >= 2^52 though k < 2^52
    (Cons (Pair (Pair -1 -5.232506496759524e19) -5.232506496759524e19) ; x / 10 >= 2^52: x, not an ulp off
    (Cons (Pair (Pair -1 4503599627370497.0) 4503599627370500.0)      ; x >= 2^52 but x / 10 is not
    (Cons (Pair (Pair -1 3.0587942144826868e16) 3.058794214482687e16) ; x / 10 and x * 0.1 round differently
    (Nil))))))))))
(def round-to : (-> Int Float (! [] Float)) (fn (digits x) (if (is-finite x)
  (if (>= digits 0)
    (let ((k (powf 10.0 (int->float digits)))) (let ((y (*. x k)))
      (if (<. (internal.fabs y) internal.whole-from) (/. (round y) k) x)))
    (let ((k (powf 10.0 (-. 0.0 (int->float digits)))))
      (if (is-infinite k) (*. 0.0 x) (let ((y (/. x k)))
        (if (<. (internal.fabs y) internal.whole-from) (let ((r (*. (round y) k))) (if (is-finite r) r x)) x)))))
  x)))

; ---------------------------------------------------------------- parsing

(spec float-parse : (-> String (! [exn] (Option Float)))
  (prop shows (fn (x) (eq (float-parse (show x)) (Some x))))
  (prop padded (fn (x) (eq (float-parse (string-append " \t" (string-append (show x) "\n"))) (Some x))))
  (prop specials (fn () (if (eq (float-parse "\t#nan") (Some #nan)) (if (eq (float-parse " #inf") (Some #inf))
    (if (eq (float-parse "#-inf ") (Some #-inf)) (eq (float-parse "-inf") (Some #-inf)) false) false) false)))
  (prop plus (fn () (if (eq (float-parse "+1.5") (Some 1.5)) (if (eq (float-parse " +2e3 ") (Some 2000.0))
    (if (eq (float-parse " 7 ") (Some 7.0)) (eq (float-parse "+-1") (None)) false) false) false)))
  (prop saturates (fn () (if (eq (float-parse "1e999") (Some #inf)) (eq (float-parse "1e-400") (Some 0.0)) false)))
  (prop rejects (fn () (all (fn (s) (eq (float-parse s) (None)))
    (Cons "" (Cons "+" (Cons "1." (Cons "abc" (Cons "1 2" (Cons "#nan2" (Cons "+inf" (Cons "++1" (Nil)))))))))))))
(def float-parse : (-> String (! [exn] (Option Float))) (fn (s) (let ((t (trim s)))
  (if (eq t "#nan") (Some #nan) (if (eq t "#inf") (Some #inf) (if (eq t "#-inf") (Some #-inf)
    (match (chars t)
      ((Cons #\+ (Cons d r)) (if (is-digit d) (string->float (from-chars (Cons d r))) (None)))
      (_ (string->float t)))))))))

; ---------------------------------------------------------------- constants

(spec float-pi : Float
  (prop value (fn () (eq float-pi 3.141592653589793)))
  (prop sin (fn () (<. (internal.fabs (sin float-pi)) 1.0e-15))))
(def float-pi : Float 3.141592653589793)

(spec float-e : Float
  (prop value (fn () (eq float-e 2.718281828459045)))
  (prop log (fn () (eq (log float-e) 1.0))))
(def float-e : Float 2.718281828459045)

(spec float-epsilon : Float
  (prop value (fn () (eq float-epsilon 2.220446049250313e-16)))
  (prop gap (fn () (if (not (eq (+. 1.0 float-epsilon) 1.0)) (eq (+. 1.0 (/. float-epsilon 2.0)) 1.0) false))))
(def float-epsilon : Float 2.220446049250313e-16)
