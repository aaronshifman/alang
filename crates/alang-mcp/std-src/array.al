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

(spec array-to-list : (forall (a) (-> (Array a) (! [st exn] (List a))))
  (prop elements (fn (x xs) (eq (array-to-list (internal.of x xs)) (Cons x xs))))
  (prop after-set (fn (x xs y) (let ((a (internal.of x xs)))
    (let ((u (array-set! (length xs) y a)))
      (eq (array-to-list a) (append (take (length xs) (Cons x xs)) (Cons y (Nil))))))))
  (prop example (fn () (eq (array-to-list (array-new 3 7)) (Cons 7 (Cons 7 (Cons 7 (Nil))))))))
; total: array-get reads a value of a type variable out of the heap, which adds div (it could
; be a function that loops when called); this only reads elements and never calls one.
(def array-to-list : (forall (a) (-> (Array a) (! [st exn div] (List a)))) (fn (a) (map (fn (i) (array-get i a)) (range 0 (array-length a)))))
(assume-total array-to-list)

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

(spec array-map : (forall (a b e) (-> (-> a (! e b)) (Array a) (! [st exn | e] (Option (Array b)))))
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
; The array is read into a list first, so f sees the elements as they were when array-map
; was called, even if it changes the array. Annotated with its spec's type: inferred, f would
; share the [st exn] that array-map itself adds (a spec only checks that the inferred type
; conforms), and a caller's f need not allow them.
(def array-map : (forall (a b e) (-> (-> a (! e b)) (Array a) (! [st exn | e] (Option (Array b)))))
  (fn (f a) (array-from-list (map f (array-to-list a)))))
; Inside its spec array-map's f is pure and at Int; this law checks the call order with an
; effectful f, at another element type.
(law array-map-left-to-right (fn (x xs) (let ((seen (ref (the (List Int) (Nil)))))
  (match (array-map (fn (y) (let ((u (ref-set! (Cons y (ref-get seen)) seen))) (show y)))
                    (internal.of x xs))
    ((Some b) (if (eq (reverse (ref-get seen)) (Cons x xs))
                  (eq (array-to-list b) (map show (Cons x xs)))
                  false))
    ((None) false)))))

(spec array-fold : (forall (a b e) (-> (-> b a (! e b)) b (Array a) (! [st exn | e] b)))
  (prop is-list-fold (fn (z x xs) (eq (array-fold (fn (acc y) (- acc y)) z (internal.of x xs))
                                      (fold (fn (acc y) (- acc y)) z (Cons x xs)))))
  (prop example (fn () (eq (array-fold (fn (acc y) (- acc y)) 10 (internal.of 1 (Cons 2 (Nil)))) 7))))
; Annotated with its spec's type, as array-map is.
(def array-fold : (forall (a b e) (-> (-> b a (! e b)) b (Array a) (! [st exn | e] b)))
  (fn (f init a) (fold f init (array-to-list a))))

; ---------------------------------------------------------------- array-fill

(spec array-fill : (forall (a) (-> a (Array a) (! [st exn] Unit)))
  (prop every (fn (x xs y) (let ((a (internal.of x xs)))
    (let ((u (array-fill y a)))
      (eq (array-to-list a) (map (fn (z) y) (Cons x xs)))))))
  (prop example (fn () (let ((a (internal.of 1 (Cons 2 (Cons 3 (Nil))))))
    (let ((u (array-fill 9 a))) (eq (array-to-list a) (Cons 9 (Cons 9 (Cons 9 (Nil))))))))))
(def array-fill : (forall (a) (-> a (Array a) (! [st exn] Unit))) (fn (x a) (fold (fn (u i) (array-set! i x a)) unit (range 0 (array-length a)))))
