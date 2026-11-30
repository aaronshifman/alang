; std.set: finite sets, a std.map from the elements to unit (so the same balanced tree, ordered
; by the builtin `compare`). Every operation is one map operation or a map-fold of them, so
; the tree's balance is std.map's own properties' business; these specify the elements.
; Opaque (L1): only std.set builds or takes apart a SetOf; generated inputs come from
; set-from-list, and eq/compare/hash/show see set-to-list's elements.
(namespace std.set)
(use std.list)
(use std.map)

(data (Set a) (opaque) (generate-via set-from-list) (canonical-via set-to-list) (SetOf (Map a Unit)))

; ---------------------------------------------------------------- models for the properties

; Sorted lists without duplicates: the model of a set.
(def internal.insert (fn (x xs) (match xs ((Nil) (Cons x (Nil)))
  ((Cons y r) (let ((c (compare x y)))
    (if (< c 0) (Cons x xs) (if (eq c 0) xs (Cons y (internal.insert x r)))))))))
(def internal.sorted-dedup (fn (xs) (fold (fn (acc x) (internal.insert x acc)) (Nil) xs)))
; Elements are told apart by `compare`, as in the set.
(def internal.member (fn (x xs) (any (fn (y) (eq (compare y x) 0)) xs)))
(def internal.ascending (fn (xs) (match xs ((Nil) true)
  ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (< (compare x y) 0) (internal.ascending r) false)))))))
; std.map.internal.valid is private to std.map: here a valid set lists its elements strictly
; ascending, as many as its size says (the tree's balance is checked by std.map).
(def internal.valid (fn (s) (let ((xs (set-to-list s)))
  (if (internal.ascending xs) (eq (set-size s) (length xs)) false))))
; s is valid and holds exactly xs (sorted, no duplicates).
(def internal.agrees (fn (s xs) (if (internal.valid s) (eq (set-to-list s) xs) false)))
; Elements folded onto -4..4, so generated lists repeat and overlap.
(def internal.small (fn (xs) (map (fn (x) (% x 5)) xs)))

; ---------------------------------------------------------------- elements

(spec set-empty : (forall (a) (Set a))
  (prop empty (fn () (internal.agrees (the (Set Int) set-empty) (Nil))))
  (prop no-element (fn (x) (not (set-has x (the (Set Int) set-empty))))))
(def set-empty : (forall (a) (Set a)) (SetOf map-empty))

(spec set-add : (forall (a) (-> a (Set a) (! [] (Set a))))
  (prop model (fn (xs x) (internal.agrees (set-add x (set-from-list xs))
                                          (internal.insert x (internal.sorted-dedup xs))))))
(def set-add : (forall (a) (-> a (Set a) (! [] (Set a)))) (fn (x s) (match s ((SetOf m) (SetOf (map-put x unit m))))))

(spec set-remove : (forall (a) (-> a (Set a) (! [] (Set a))))
  (prop present (fn (xs x ys) (let ((zs (append xs (Cons x ys))))
    (internal.agrees (set-remove x (set-from-list zs))
                     (filter (fn (y) (not (eq (compare y x) 0))) (internal.sorted-dedup zs)))))))
(def set-remove : (forall (a) (-> a (Set a) (! [] (Set a)))) (fn (x s) (match s ((SetOf m) (SetOf (map-remove x m))))))

(spec set-has : (forall (a) (-> a (Set a) (! [] Bool)))
  (prop small (fn (xs x) (let ((xs (internal.small xs)) (x (% x 5)))
    (eq (set-has x (set-from-list xs)) (internal.member x xs))))))
(def set-has : (forall (a) (-> a (Set a) (! [] Bool))) (fn (x s) (match s ((SetOf m) (map-has x m)))))

(spec set-size : (forall (a) (-> (Set a) (! [] Int)))
  (prop small (fn (xs) (let ((xs (internal.small xs)))
    (eq (set-size (set-from-list xs)) (length (internal.sorted-dedup xs)))))))
(def set-size : (forall (a) (-> (Set a) (! [] Int))) (fn (s) (match s ((SetOf m) (map-size m)))))

; ---------------------------------------------------------------- union, inter, diff

(spec set-union : (forall (a) (-> (Set a) (Set a) (! [] (Set a))))
  (prop small (fn (xs ys) (let ((xs (internal.small xs)) (ys (internal.small ys)))
    (internal.agrees (set-union (set-from-list xs) (set-from-list ys))
                     (internal.sorted-dedup (append xs ys)))))))
(def set-union : (forall (a) (-> (Set a) (Set a) (! [] (Set a)))) (fn (a b) (match b ((SetOf mb) (map-fold (fn (acc x _) (set-add x acc)) a mb)))))

(spec set-inter : (forall (a) (-> (Set a) (Set a) (! [] (Set a))))
  (prop small (fn (xs ys) (let ((xs (internal.small xs)) (ys (internal.small ys)))
    (internal.agrees (set-inter (set-from-list xs) (set-from-list ys))
                     (filter (fn (x) (internal.member x ys)) (internal.sorted-dedup xs)))))))
(def set-inter : (forall (a) (-> (Set a) (Set a) (! [] (Set a)))) (fn (a b) (match a
  ((SetOf ma) (map-fold (fn (acc x _) (if (set-has x b) (set-add x acc) acc)) set-empty ma)))))

(spec set-diff : (forall (a) (-> (Set a) (Set a) (! [] (Set a))))
  (prop small (fn (xs ys) (let ((xs (internal.small xs)) (ys (internal.small ys)))
    (internal.agrees (set-diff (set-from-list xs) (set-from-list ys))
                     (filter (fn (x) (not (internal.member x ys))) (internal.sorted-dedup xs)))))))
(def set-diff : (forall (a) (-> (Set a) (Set a) (! [] (Set a)))) (fn (a b) (match b ((SetOf mb) (map-fold (fn (acc x _) (set-remove x acc)) a mb)))))

; ---------------------------------------------------------------- conversion

(spec set-to-list : (forall (a) (-> (Set a) (! [] (List a))))
  (prop model (fn (xs) (eq (set-to-list (set-from-list xs)) (internal.sorted-dedup xs))))
  (prop example (fn () (eq (set-to-list (set-from-list (Cons 3 (Cons 1 (Cons 3 (Cons 2 (Nil)))))))
                           (Cons 1 (Cons 2 (Cons 3 (Nil))))))))
(def set-to-list : (forall (a) (-> (Set a) (! [] (List a)))) (fn (s) (match s ((SetOf m) (map-keys m)))))

(spec set-from-list : (forall (a) (-> (List a) (! [] (Set a))))
  (prop small (fn (xs) (let ((xs (internal.small xs)))
    (internal.agrees (set-from-list xs) (internal.sorted-dedup xs))))))
(def set-from-list : (forall (a) (-> (List a) (! [] (Set a)))) (fn (xs) (fold (fn (acc x) (set-add x acc)) set-empty xs)))
(refines set-from-list-model set-from-list internal.sorted-dedup via set-to-list)
