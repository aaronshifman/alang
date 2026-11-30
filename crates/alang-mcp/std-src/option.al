; std.option: working with the prelude's (Option a) = (None) | (Some a).
; Subject last (S1): functions first, the option last.
(namespace std.option)

(spec option-map : (forall (a b e) (-> (-> a (! e b)) (Option a) (! e (Option b))))
  (prop none (fn () (eq (option-map (fn (x) (+ x 1)) (None)) (None))))
  (prop some (fn (x) (eq (option-map (fn (y) (- y 1)) (Some x)) (Some (- x 1)))))
  (prop identity (fn (o) (eq (option-map (fn (y) y) o) o)))
  (prop composes (fn (o) (eq (option-map (fn (y) (* y 2)) (option-map (fn (y) (+ y 1)) o))
                             (option-map (fn (y) (* (+ y 1) 2)) o)))))
(def option-map : (forall (a b e) (-> (-> a (! e b)) (Option a) (! e (Option b)))) (fn (f o) (match o ((None) (None)) ((Some x) (Some (f x))))))

(spec option-bind : (forall (a b e) (-> (-> a (! e (Option b))) (Option a) (! e (Option b))))
  (prop none (fn () (eq (option-bind (fn (x) (Some x)) (None)) (None))))
  (prop some (fn (x) (eq (option-bind (fn (y) (if (> y 0) (Some (- y 1)) (None))) (Some x))
                         (if (> x 0) (Some (- x 1)) (None)))))
  (prop identity (fn (o) (eq (option-bind (fn (y) (Some y)) o) o))))
(def option-bind : (forall (a b e) (-> (-> a (! e (Option b))) (Option a) (! e (Option b)))) (fn (f o) (match o ((None) (None)) ((Some x) (f x)))))

(spec option-or : (forall (a) (-> (Option a) (Option a) (! [] (Option a))))
  (prop some-first (fn (x o) (eq (option-or (Some x) o) (Some x))))
  (prop none-first (fn (o) (eq (option-or (None) o) o)))
  (prop examples (fn () (if (eq (option-or (Some 1) (Some 2)) (Some 1))
                            (eq (option-or (the (Option Int) (None)) (None)) (None))
                            false))))
(def option-or : (forall (a) (-> (Option a) (Option a) (! [] (Option a)))) (fn (o p) (match o ((None) p) ((Some _) o))))

(spec unwrap-or : (forall (a) (-> a (Option a) (! [] a)))
  (prop some (fn (x d) (eq (unwrap-or d (Some x)) x)))
  (prop none (fn (d) (eq (unwrap-or d (None)) d)))
  (prop example (fn () (eq (unwrap-or 2 (Some 1)) 1))))
(def unwrap-or : (forall (a) (-> a (Option a) (! [] a))) (fn (d o) (match o ((None) d) ((Some x) x))))

(spec is-some : (forall (a) (-> (Option a) (! [] Bool)))
  (prop some (fn (x) (is-some (Some x))))
  (prop none (fn () (not (is-some (the (Option Int) (None))))))
  (prop not-none (fn (o) (eq (is-some o) (not (is-none o))))))
(def is-some : (forall (a) (-> (Option a) (! [] Bool))) (fn (o) (match o ((None) false) ((Some _) true))))

(spec is-none : (forall (a) (-> (Option a) (! [] Bool)))
  (prop none (fn () (is-none (the (Option Int) (None)))))
  (prop some (fn (x) (not (is-none (Some x)))))
  (prop not-some (fn (o) (eq (is-none o) (not (is-some o))))))
(def is-none : (forall (a) (-> (Option a) (! [] Bool))) (fn (o) (match o ((None) true) ((Some _) false))))
