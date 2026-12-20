; std.array: helpers over the builtin mutable (Array a) (array-new, array-length, array-get,
; array-set!, array-push!). There is no empty array of a fresh element type (array-new needs an
; element), so array-from-list and array-map return (None) exactly for empty input (plan A6).
; Arrays cannot be generated, so every property builds its arrays from generated lists.
(namespace std.array)
(use std.list)

; ---------------------------------------------------------------- array-to-list

; A fresh array holding x then xs, built with the builtins alone: the properties' arrays, kept
; apart from array-from-list so that a broken array-from-list cannot vouch for itself.
(def internal.of (fn (x xs)
  (let ((a (array-new 1 x)))
    (let ((u (fold (fn (v y) (array-push! y a)) unit xs))) a))))

(spec array-to-list : (forall (a) (-> (Array a) (! [st exn div] (List a))))
  (prop elements (fn (x xs) (eq (array-to-list (internal.of x xs)) (Cons x xs))))
  (prop after-set (fn (x xs y) (let ((a (internal.of x xs)))
    (let ((u (array-set! (length xs) y a)))
      (eq (array-to-list a) (append (take (length xs) (Cons x xs)) (Cons y (Nil))))))))
  (prop example (fn () (eq (array-to-list (array-new 3 7)) (Cons 7 (Cons 7 (Cons 7 (Nil))))))))
; div: array-get reads a value of a type variable out of the heap, which may be a function
; that calls back into its reader through the array (Landin's knot).
(def internal.to-list-from : (forall (a) (-> (Array a) Int (List a) (! [st exn div] (List a))))
  (fn (a i acc) (if (< i 0) acc (internal.to-list-from a (- i 1) (Cons (array-get i a) acc)))))
(def array-to-list : (forall (a) (-> (Array a) (! [st exn div] (List a))))
  (fn (a) (internal.to-list-from a (- (array-length a) 1) (Nil))))

; ---------------------------------------------------------------- array-from-list

(spec array-from-list : (forall (a) (-> (List a) (! [st exn] (Option (Array a)))))
  (prop nil (fn () (match (array-from-list (the (List Int) (Nil))) ((None) true) ((Some _) false))))
  (prop round-trip (fn (x xs) (match (array-from-list (Cons x xs))
    ((Some a) (eq (array-to-list a) (Cons x xs)))
    ((None) false))))
  (prop length (fn (x xs) (match (array-from-list (Cons x xs))
    ((Some a) (eq (array-length a) (+ 1 (length xs))))
    ((None) false))))
  (prop fresh (fn (x xs y) (let ((ys (Cons x xs)))
    (match (array-from-list ys)
      ((Some a) (let ((u (array-set! 0 y a))) (match (array-from-list ys)
        ((Some b) (eq (array-to-list b) ys))
        ((None) false))))
      ((None) false)))))
  (prop example (fn () (match (array-from-list (Cons 1 (Cons 2 (Cons 3 (Nil)))))
    ((Some a) (eq (array-get 2 a) 3))
    ((None) false)))))
(def array-from-list : (forall (a) (-> (List a) (! [st exn] (Option (Array a))))) (fn (xs) (match xs
  ((Nil) (None))
  ((Cons x r) (let ((a (array-new 1 x)))
    (let ((u (fold (fn (v y) (array-push! y a)) unit r))) (Some a)))))))

; ---------------------------------------------------------------- array-map, array-fold

; Copies every element of a into s from index i on (both of length n).
(def internal.copy-from : (forall (a) (-> (Array a) (Array a) Int Int (! [st exn div] Unit)))
  (fn (s a i n) (if (>= i n) unit (let ((u (array-set! i (array-get i a) s))) (internal.copy-from s a (+ i 1) n)))))
; A fresh flat copy of a, which must not be empty: what array-fold and array-map read, so that f
; sees the elements as they were at the call even if it changes a.
(def internal.snapshot : (forall (a) (-> (Array a) (! [st exn div] (Array a))))
  (fn (a) (let ((n (array-length a)))
    (let ((s (array-new n (array-get 0 a))))
      (let ((u (internal.copy-from s a 1 n))) s)))))

(spec array-map : (forall (a b e) (-> (-> a (! e b)) (Array a) (! [st exn div | e] (Option (Array b)))))
  (prop is-list-map (fn (x xs) (match (array-map (fn (y) (- y 1)) (internal.of x xs))
    ((Some b) (eq (array-to-list b) (map (fn (y) (- y 1)) (Cons x xs))))
    ((None) false))))
  (prop new-array (fn (x xs) (let ((a (internal.of x xs)))
    (match (array-map (fn (y) (* y 2)) a)
      ((Some b) (let ((u (array-set! 0 x b))) (eq (array-to-list a) (Cons x xs))))
      ((None) false)))))
  (prop example (fn () (match (array-map (fn (y) (+ y 1)) (array-new 2 5))
    ((Some b) (eq (array-to-list b) (Cons 6 (Cons 6 (Nil)))))
    ((None) false)))))
; The array is copied into a flat array first (internal.snapshot), so f sees the elements as
; they were when array-map was called, even if it changes the array. Annotated with its spec's
; type: inferred, f would share the [st exn] that array-map itself adds (a spec only checks that
; the inferred type conforms), and a caller's f need not allow them.
(def internal.map-from : (forall (a b e) (-> (-> a (! e b)) (Array a) (Array b) Int Int (! [st exn div | e] Unit)))
  (fn (f s b i n) (if (>= i n) unit (let ((u (array-set! i (f (array-get i s)) b))) (internal.map-from f s b (+ i 1) n)))))
(def array-map : (forall (a b e) (-> (-> a (! e b)) (Array a) (! [st exn div | e] (Option (Array b)))))
  (fn (f a) (let ((n (array-length a)))
    (if (<= n 0) (None)
      (let ((s (internal.snapshot a)))
        (let ((b (array-new n (f (array-get 0 s)))))
          (let ((u (internal.map-from f s b 1 n))) (Some b))))))))
; Inside its spec array-map's f is pure and at Int; this law checks the call order with an
; effectful f, at another element type.
(law array-map-left-to-right (fn (x xs) (let ((seen (ref (the (List Int) (Nil)))))
  (match (array-map (fn (y) (let ((u (ref-set! (Cons y (ref-get seen)) seen))) (show y)))
                    (internal.of x xs))
    ((Some b) (if (eq (reverse (ref-get seen)) (Cons x xs))
                  (eq (array-to-list b) (map show (Cons x xs)))
                  false))
    ((None) false)))))

(spec array-fold : (forall (a b e) (-> (-> b a (! e b)) b (Array a) (! [st exn div | e] b)))
  (prop is-list-fold (fn (z x xs) (eq (array-fold (fn (acc y) (- acc y)) z (internal.of x xs))
                                      (fold (fn (acc y) (- acc y)) z (Cons x xs)))))
  (prop example (fn () (eq (array-fold (fn (acc y) (- acc y)) 10 (internal.of 1 (Cons 2 (Nil)))) 7))))
(def internal.fold-from : (forall (a b e) (-> (-> b a (! e b)) b (Array a) Int Int (! [st exn div | e] b)))
  (fn (f acc s i n) (if (>= i n) acc (internal.fold-from f (f acc (array-get i s)) s (+ i 1) n))))
; Annotated with its spec's type, as array-map is. Like array-map, it reads a flat copy of the
; array (internal.snapshot), so f sees the elements as they were at the call.
(def array-fold : (forall (a b e) (-> (-> b a (! e b)) b (Array a) (! [st exn div | e] b)))
  (fn (f init a) (let ((n (array-length a)))
    (if (<= n 0) init (internal.fold-from f init (internal.snapshot a) 0 n)))))

; ---------------------------------------------------------------- array-fill

(spec array-fill : (forall (a) (-> a (Array a) (! [st exn] Unit)))
  (prop every (fn (x xs y) (let ((a (internal.of x xs)))
    (let ((u (array-fill y a)))
      (eq (array-to-list a) (map (fn (z) y) (Cons x xs)))))))
  (prop example (fn () (let ((a (internal.of 1 (Cons 2 (Cons 3 (Nil))))))
    (let ((u (array-fill 9 a))) (eq (array-to-list a) (Cons 9 (Cons 9 (Cons 9 (Nil))))))))))
; total: i rises by one per call until it reaches n.
(def internal.fill-from : (forall (a) (-> a (Array a) Int Int (! [st exn div] Unit)))
  (fn (x a i n) (if (>= i n) unit (let ((u (array-set! i x a))) (internal.fill-from x a (+ i 1) n)))))
(assume-total internal.fill-from)
(def array-fill : (forall (a) (-> a (Array a) (! [st exn] Unit))) (fn (x a) (internal.fill-from x a 0 (array-length a))))

; ---------------------------------------------------------------- laws across the module
; These laws also put the internal loops under mutation testing (LAW_TARGETS in tests/std.rs).

; An empty array (array-new 0 x): array-map gives (None), array-fold its init, array-to-list
; (Nil), and array-fill changes nothing and does not fail.
(law empty-arrays (fn (x) (let ((a (array-new 0 (the Int x))))
  (let ((u (array-fill x a)))
    (if (eq (array-to-list a) (Nil))
      (if (eq (array-fold (fn (s y) (- s y)) x a) x)
        (match (array-map (fn (y) (- y 1)) a)
          ((None) (eq (array-length a) 0))
          ((Some _) false))
        false)
      false)))))

; f overwrites every element of a with (None) on each call, yet array-map and array-fold see
; a's elements as they were at the call; afterwards a holds only (None).
(law array-map-and-fold-read-a-snapshot (fn (x xs) (let ((ys (Cons (Some (the Int x)) (map (fn (v) (Some v)) xs))))
  (match (array-from-list ys)
    ((Some a) (match (array-map (fn (z) (let ((u (array-fill (None) a))) z)) a)
      ((Some b) (if (eq (array-to-list b) ys)
        (if (eq (array-to-list a) (map (fn (z) (None)) ys))
          (match (array-from-list ys)
            ((Some c) (eq (reverse (array-fold (fn (s z) (let ((u (array-fill (None) c))) (Cons z s))) (Nil) c)) ys))
            ((None) false))
          false)
        false))
      ((None) false)))
    ((None) false)))))

; array-map and array-fold call f exactly once per element.
(law array-map-and-fold-call-f-once-per-element (fn (x xs) (let ((a (internal.of (the Int x) xs)) (calls (ref 0)))
  (let ((f (fn (z) (let ((u (ref-set! (+ 1 (ref-get calls)) calls))) z))))
    (match (array-map f a)
      ((Some b) (if (eq (ref-get calls) (+ 1 (length xs)))
        (if (eq (array-to-list b) (Cons x xs))
          (let ((u (ref-set! 0 calls)))
            (let ((r (array-fold (fn (s z) (f z)) x a)))
              (eq (ref-get calls) (+ 1 (length xs)))))
          false)
        false))
      ((None) false))))))
