; std.result: working with the prelude's (Result a x) = (Ok a) | (Err x).
; Subject last (S1): functions first, the result last.
(namespace std.result)

(spec result-map : (forall (a b x e) (-> (-> a (! e b)) (Result a x) (! e (Result b x))))
  (prop ok (fn (v) (eq (result-map (fn (y) (- y 1)) (the (Result Int Int) (Ok v))) (Ok (- v 1)))))
  (prop err (fn (x) (eq (result-map (fn (y) (- y 1)) (the (Result Int Int) (Err x))) (Err x))))
  (prop identity (fn (r) (eq (result-map (fn (y) y) r) r))))
(def result-map : (forall (a b x e) (-> (-> a (! e b)) (Result a x) (! e (Result b x)))) (fn (f r) (match r ((Ok v) (Ok (f v))) ((Err x) (Err x)))))

(spec result-map-err : (forall (a x y e) (-> (-> x (! e y)) (Result a x) (! e (Result a y))))
  (prop ok (fn (v) (eq (result-map-err (fn (y) (- y 1)) (the (Result Int Int) (Ok v))) (Ok v))))
  (prop err (fn (x) (eq (result-map-err (fn (y) (- y 1)) (the (Result Int Int) (Err x))) (Err (- x 1)))))
  (prop identity (fn (r) (eq (result-map-err (fn (y) y) r) r))))
(def result-map-err : (forall (a x y e) (-> (-> x (! e y)) (Result a x) (! e (Result a y)))) (fn (f r) (match r ((Ok v) (Ok v)) ((Err x) (Err (f x))))))

(spec result-bind : (forall (a b x e) (-> (-> a (! e (Result b x))) (Result a x) (! e (Result b x))))
  (prop ok (fn (v) (eq (result-bind (fn (y) (if (> y 0) (Ok (- y 1)) (Err y))) (Ok v))
                       (if (> v 0) (Ok (- v 1)) (Err v)))))
  (prop err (fn (x) (eq (result-bind (fn (y) (Ok y)) (the (Result Int Int) (Err x))) (Err x))))
  (prop identity (fn (r) (eq (result-bind (fn (y) (Ok y)) r) r))))
(def result-bind : (forall (a b x e) (-> (-> a (! e (Result b x))) (Result a x) (! e (Result b x)))) (fn (f r) (match r ((Ok v) (f v)) ((Err x) (Err x)))))

(spec result-or : (forall (a x) (-> (Result a x) (Result a x) (! [] (Result a x))))
  (prop ok-first (fn (v r) (eq (result-or (Ok v) r) (Ok v))))
  (prop err-first (fn (x r) (eq (result-or (Err x) r) r)))
  (prop examples (fn () (if (eq (result-or (the (Result Int Int) (Ok 1)) (Ok 2)) (Ok 1))
                            (eq (result-or (the (Result Int Int) (Err 1)) (Err 2)) (Err 2))
                            false))))
(def result-or : (forall (a x) (-> (Result a x) (Result a x) (! [] (Result a x)))) (fn (r s) (match r ((Ok _) r) ((Err _) s))))

(spec to-option : (forall (a x) (-> (Result a x) (! [] (Option a))))
  (prop ok (fn (v) (eq (to-option (the (Result Int Int) (Ok v))) (Some v))))
  (prop err (fn (x) (eq (to-option (the (Result Int Int) (Err x))) (None)))))
(def to-option : (forall (a x) (-> (Result a x) (! [] (Option a)))) (fn (r) (match r ((Ok v) (Some v)) ((Err _) (None)))))
