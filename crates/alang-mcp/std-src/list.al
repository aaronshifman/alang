; std.list: the immutable singly linked list and its operations.
; Subject last (S1): functions and configuration first, the list last; HOFs call f left to right.
(namespace std.list)

(data (List a) (Nil) (Cons a (List a)))

; ---------------------------------------------------------------- length, append, reverse

(spec length : (forall (a) (-> (List a) (! [] Int)))
  (prop nil (fn () (eq (length (the (List Int) (Nil))) 0)))
  (prop cons (fn (x xs) (eq (length (Cons x xs)) (+ 1 (length xs)))))
  (prop three (fn () (eq (length (Cons 7 (Cons 8 (Cons 9 (Nil))))) 3))))
(def length : (forall (a) (-> (List a) (! [] Int))) (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))

(spec append : (forall (a) (-> (List a) (List a) (! [] (List a))))
  (prop nil (fn (ys) (eq (append (Nil) ys) ys)))
  (prop nil-right (fn (xs) (eq (append xs (Nil)) xs)))
  (prop cons (fn (x xs ys) (eq (append (Cons x xs) ys) (Cons x (append xs ys)))))
  (prop length-adds (fn (xs ys) (eq (length (append xs ys)) (+ (length xs) (length ys)))))
  (prop example (fn () (eq (append (Cons 1 (Cons 2 (Nil))) (Cons 3 (Nil)))
                           (Cons 1 (Cons 2 (Cons 3 (Nil))))))))
(def append : (forall (a) (-> (List a) (List a) (! [] (List a)))) (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))

(spec reverse : (forall (a) (-> (List a) (! [] (List a))))
  (prop nil (fn () (eq (reverse (the (List Int) (Nil))) (Nil))))
  (prop involutive (fn (xs) (eq (reverse (reverse xs)) xs)))
  (prop cons (fn (x xs) (eq (reverse (Cons x xs)) (append (reverse xs) (Cons x (Nil))))))
  (prop example (fn () (eq (reverse (Cons 1 (Cons 2 (Cons 3 (Nil)))))
                           (Cons 3 (Cons 2 (Cons 1 (Nil))))))))
(def reverse : (forall (a) (-> (List a) (! [] (List a)))) (fn (xs) (fold (fn (acc x) (Cons x acc)) (Nil) xs)))

; ---------------------------------------------------------------- map, filter, folds

(spec map : (forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b))))
  (prop nil (fn () (eq (map (fn (x) (+ x 1)) (Nil)) (Nil))))
  (prop cons (fn (x xs) (eq (map (fn (y) (* y 2)) (Cons x xs))
                            (Cons (* x 2) (map (fn (y) (* y 2)) xs)))))
  (prop length (fn (xs) (eq (length (map (fn (y) (- y 1)) xs)) (length xs)))))
(def map : (forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b)))) (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (let ((y (f x))) (Cons y (map f r)))))))

(spec filter : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (List a))))
  (prop nil (fn () (eq (filter (fn (y) (> y 0)) (Nil)) (Nil))))
  (prop cons (fn (x xs) (eq (filter (fn (y) (> y 0)) (Cons x xs))
                            (if (> x 0)
                                (Cons x (filter (fn (y) (> y 0)) xs))
                                (filter (fn (y) (> y 0)) xs)))))
  (prop example (fn () (eq (filter (fn (y) (> y 1)) (Cons 1 (Cons 2 (Cons 0 (Cons 3 (Nil))))))
                           (Cons 2 (Cons 3 (Nil)))))))
(def filter : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (List a)))) (fn (p xs) (match xs ((Nil) (Nil))
  ((Cons x r) (if (p x) (Cons x (filter p r)) (filter p r))))))

(spec fold : (forall (a b e) (-> (-> b a (! e b)) b (List a) (! e b)))
  (prop nil (fn (z) (eq (fold (fn (acc x) (- acc x)) z (Nil)) z)))
  (prop cons (fn (z x xs) (eq (fold (fn (acc y) (- acc y)) z (Cons x xs))
                              (fold (fn (acc y) (- acc y)) (- z x) xs))))
  (prop example (fn () (eq (fold (fn (acc y) (- acc y)) 10 (Cons 1 (Cons 2 (Nil)))) 7))))
(def fold : (forall (a b e) (-> (-> b a (! e b)) b (List a) (! e b))) (fn (f acc xs) (match xs ((Nil) acc) ((Cons x r) (fold f (f acc x) r)))))

(spec fold-right : (forall (a b e) (-> (-> a b (! e b)) b (List a) (! e b)))
  (prop nil (fn (z) (eq (fold-right (fn (x acc) (- x acc)) z (Nil)) z)))
  (prop cons (fn (z x xs) (eq (fold-right (fn (y acc) (- y acc)) z (Cons x xs))
                              (- x (fold-right (fn (y acc) (- y acc)) z xs)))))
  (prop example (fn () (eq (fold-right (fn (y acc) (- y acc)) 10 (Cons 1 (Cons 2 (Nil)))) 9))))
(def fold-right : (forall (a b e) (-> (-> a b (! e b)) b (List a) (! e b))) (fn (f z xs) (match xs ((Nil) z) ((Cons x r) (f x (fold-right f z r))))))
; Inside a spec its subject is used at Int, so laws state what needs another instance.
(law fold-right-rebuilds (fn (xs) (eq (fold-right (fn (x acc) (Cons x acc)) (Nil) xs) xs)))

; ---------------------------------------------------------------- indexing

(spec nth : (forall (a) (-> Int (List a) (! [] (Option a))))
  (prop at (fn (xs x ys) (eq (nth (length xs) (append xs (Cons x ys))) (Some x))))
  (prop negative (fn (xs n) (eq (nth (if (< n 0) n (- -1 n)) xs) (None))))
  (prop past-end (fn (xs ys) (eq (nth (+ (length xs) (length ys)) xs) (None))))
  (prop example (fn () (eq (nth 1 (Cons 4 (Cons 5 (Cons 6 (Nil))))) (Some 5)))))
; A negative i never reaches 0 before the list ends, so it needs no test of its own.
(def nth : (forall (a) (-> Int (List a) (! [] (Option a)))) (fn (i xs) (match xs ((Nil) (None)) ((Cons x r) (if (eq i 0) (Some x) (nth (- i 1) r))))))

(spec take : (forall (a) (-> Int (List a) (! [] (List a))))
  (prop with-drop (fn (xs n) (eq (append (take n xs) (drop n xs)) xs)))
  (prop length (fn (xs n) (eq (length (take n xs))
                              (if (<= n 0) 0 (if (< n (length xs)) n (length xs))))))
  (prop non-positive (fn (xs n) (eq (take (if (> n 0) (- 0 n) n) xs) (Nil))))
  (prop whole (fn (xs ys) (eq (take (+ (length xs) (length ys)) xs) xs)))
  (prop example (fn () (eq (take 2 (Cons 1 (Cons 2 (Cons 3 (Nil))))) (Cons 1 (Cons 2 (Nil)))))))
(def take : (forall (a) (-> Int (List a) (! [] (List a)))) (fn (n xs) (if (<= n 0) (Nil)
  (match xs ((Nil) (Nil)) ((Cons x r) (Cons x (take (- n 1) r)))))))

(spec drop : (forall (a) (-> Int (List a) (! [] (List a))))
  (prop with-take (fn (xs n) (eq (append (take n xs) (drop n xs)) xs)))
  (prop length (fn (xs n) (eq (length (drop n xs))
                              (- (length xs) (if (<= n 0) 0 (if (< n (length xs)) n (length xs)))))))
  (prop non-positive (fn (xs n) (eq (drop (if (> n 0) (- 0 n) n) xs) xs)))
  (prop past-end (fn (xs ys) (eq (drop (+ (length xs) (length ys)) xs) (Nil))))
  (prop example (fn () (eq (drop 2 (Cons 1 (Cons 2 (Cons 3 (Nil))))) (Cons 3 (Nil))))))
(def drop : (forall (a) (-> Int (List a) (! [] (List a)))) (fn (n xs) (if (<= n 0) xs
  (match xs ((Nil) (Nil)) ((Cons _ r) (drop (- n 1) r))))))

; ---------------------------------------------------------------- zip, unzip, range

; n when n <= 0, else -n: a value a short length can be added to without overflow.
(def internal.low (fn (n) (if (> n 0) (- 0 n) n)))

(spec zip : (forall (a b) (-> (List a) (List b) (! [] (List (Pair a b)))))
  (prop length (fn (xs ys) (eq (length (zip xs ys))
                               (if (< (length xs) (length ys)) (length xs) (length ys)))))
  (prop unzips (fn (xs ys)
    (let ((m (if (< (length xs) (length ys)) (length xs) (length ys))))
      (eq (unzip (zip xs ys)) (Pair (take m xs) (take m ys))))))
  (prop example (fn () (eq (zip (Cons 1 (Cons 2 (Nil))) (Cons 7 (Cons 8 (Cons 9 (Nil)))))
                           (Cons (Pair 1 7) (Cons (Pair 2 8) (Nil)))))))
(def zip : (forall (a b) (-> (List a) (List b) (! [] (List (Pair a b))))) (fn (xs ys) (match xs ((Nil) (Nil))
  ((Cons x r) (match ys ((Nil) (Nil)) ((Cons y s) (Cons (Pair x y) (zip r s))))))))

(spec unzip : (forall (a b) (-> (List (Pair a b)) (! [] (Pair (List a) (List b)))))
  (prop rezips (fn (ps) (eq (match (unzip ps) ((Pair xs ys) (zip xs ys))) ps)))
  (prop lengths (fn (ps) (match (unzip ps) ((Pair xs ys)
    (if (eq (length xs) (length ps)) (eq (length ys) (length ps)) false)))))
  (prop example (fn () (eq (unzip (Cons (Pair 1 7) (Cons (Pair 2 8) (Nil))))
                           (Pair (Cons 1 (Cons 2 (Nil))) (Cons 7 (Cons 8 (Nil))))))))
(def unzip : (forall (a b) (-> (List (Pair a b)) (! [] (Pair (List a) (List b))))) (fn (ps) (match ps ((Nil) (Pair (Nil) (Nil)))
  ((Cons p r) (match p ((Pair x y) (match (unzip r) ((Pair xs ys) (Pair (Cons x xs) (Cons y ys))))))))))

; Lengths come from generated lists, so the ranges stay small; `low` keeps lo + length from
; overflowing (the `top` example covers the high end).
(spec range : (-> Int Int (! [] (List Int)))
  (prop length (fn (n xs) (let ((lo (internal.low n)))
    (eq (length (range lo (+ lo (length xs)))) (length xs)))))
  (prop empty (fn (n xs) (let ((lo (internal.low n))) (eq (range (+ lo (length xs)) lo) (Nil)))))
  (prop cons (fn (n xs) (let ((lo (internal.low n)) (hi (+ (internal.low n) (+ 1 (length xs)))))
    (eq (range lo hi) (Cons lo (range (+ lo 1) hi))))))
  (prop at (fn (n xs ys) (let ((lo (internal.low n)) (hi (+ (internal.low n) (+ (length xs) (+ 1 (length ys))))))
    (eq (nth (length xs) (range lo hi)) (Some (+ lo (length xs)))))))
  (prop positive (fn (xs ys) (let ((lo (+ 1 (length xs))) (hi (+ (+ 1 (length xs)) (length ys))))
    (eq (range lo hi) (if (eq ys (Nil)) (Nil) (Cons lo (range (+ lo 1) hi)))))))
  (prop example (fn () (eq (range -1 2) (Cons -1 (Cons 0 (Cons 1 (Nil)))))))
  (prop top (fn () (eq (range 4611686018427387902 4611686018427387903)
                       (Cons 4611686018427387902 (Nil))))))
; total: lo rises by one per call until it reaches hi (no overflow: lo < hi on each call).
(def range : (-> Int Int (! [div] (List Int))) (fn (lo hi) (if (>= lo hi) (Nil) (Cons lo (range (+ lo 1) hi)))))
(assume-total range)

; ---------------------------------------------------------------- searching

(spec any : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e Bool)))
  (prop nil (fn () (eq (any (fn (y) (> y 0)) (Nil)) false)))
  (prop cons (fn (x xs) (eq (any (fn (y) (> y 0)) (Cons x xs))
                            (if (> x 0) true (any (fn (y) (> y 0)) xs)))))
  (prop examples (fn () (if (any (fn (y) (> y 2)) (Cons 1 (Cons 3 (Nil))))
                            (not (any (fn (y) (> y 5)) (Cons 1 (Cons 3 (Nil)))))
                            false))))
(def any : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e Bool))) (fn (p xs) (match xs ((Nil) false) ((Cons x r) (if (p x) true (any p r))))))

(spec all : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e Bool)))
  (prop nil (fn () (eq (all (fn (y) (> y 0)) (Nil)) true)))
  (prop cons (fn (x xs) (eq (all (fn (y) (> y 0)) (Cons x xs))
                            (if (> x 0) (all (fn (y) (> y 0)) xs) false))))
  (prop examples (fn () (if (all (fn (y) (> y 0)) (Cons 1 (Cons 3 (Nil))))
                            (not (all (fn (y) (> y 2)) (Cons 1 (Cons 3 (Nil)))))
                            false))))
(def all : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e Bool))) (fn (p xs) (match xs ((Nil) true) ((Cons x r) (if (p x) (all p r) false)))))

(spec find : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (Option a))))
  (prop nil (fn () (eq (find (fn (y) (> y 0)) (Nil)) (None))))
  (prop cons (fn (x xs) (eq (find (fn (y) (> y 0)) (Cons x xs))
                            (if (> x 0) (Some x) (find (fn (y) (> y 0)) xs)))))
  (prop skips (fn (xs ys) (let ((no (filter (fn (y) (<= y 0)) xs)))
    (eq (find (fn (y) (> y 0)) (append no ys)) (find (fn (y) (> y 0)) ys)))))
  (prop first (fn () (eq (find (fn (y) (> y 1)) (Cons 1 (Cons 3 (Cons 2 (Nil))))) (Some 3)))))
(def find : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (Option a)))) (fn (p xs) (match xs ((Nil) (None)) ((Cons x r) (if (p x) (Some x) (find p r))))))

; ---------------------------------------------------------------- concat, partition

(spec concat : (forall (a) (-> (List (List a)) (! [] (List a))))
  (prop nil (fn () (eq (concat (the (List (List Int)) (Nil))) (Nil))))
  (prop cons (fn (xs xss) (eq (concat (Cons xs xss)) (append xs (concat xss)))))
  (prop example (fn () (eq (concat (Cons (Cons 1 (Nil)) (Cons (Nil) (Cons (Cons 2 (Cons 3 (Nil))) (Nil)))))
                           (Cons 1 (Cons 2 (Cons 3 (Nil))))))))
(def concat : (forall (a) (-> (List (List a)) (! [] (List a)))) (fn (xss) (match xss ((Nil) (Nil)) ((Cons xs r) (append xs (concat r))))))

(spec concat-map : (forall (a b e) (-> (-> a (! e (List b))) (List a) (! e (List b))))
  (prop is-concat-of-map (fn (xs) (eq (concat-map (fn (x) (Cons x (Cons (* x 2) (Nil)))) xs)
                                      (concat (map (fn (x) (Cons x (Cons (* x 2) (Nil)))) xs)))))
  (prop example (fn () (eq (concat-map (fn (x) (range 0 x)) (Cons 2 (Cons 0 (Cons 1 (Nil)))))
                           (Cons 0 (Cons 1 (Cons 0 (Nil))))))))
(def concat-map : (forall (a b e) (-> (-> a (! e (List b))) (List a) (! e (List b)))) (fn (f xs) (match xs ((Nil) (Nil))
  ((Cons x r) (let ((ys (f x))) (append ys (concat-map f r)))))))

(spec partition : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (Pair (List a) (List a)))))
  (prop filters (fn (xs) (eq (partition (fn (y) (> y 0)) xs)
                             (Pair (filter (fn (y) (> y 0)) xs) (filter (fn (y) (not (> y 0))) xs)))))
  (prop example (fn () (eq (partition (fn (y) (> y 1)) (Cons 1 (Cons 2 (Cons 0 (Cons 3 (Nil))))))
                           (Pair (Cons 2 (Cons 3 (Nil))) (Cons 1 (Cons 0 (Nil))))))))
(def partition : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (Pair (List a) (List a))))) (fn (p xs) (match xs ((Nil) (Pair (Nil) (Nil)))
  ((Cons x r) (let ((keep (p x))) (match (partition p r) ((Pair ys ns)
    (if keep (Pair (Cons x ys) ns) (Pair ys (Cons x ns))))))))))

; ---------------------------------------------------------------- extras

(spec last : (forall (a) (-> (List a) (! [] (Option a))))
  (prop nil (fn () (eq (last (the (List Int) (Nil))) (None))))
  (prop snoc (fn (xs x) (eq (last (append xs (Cons x (Nil)))) (Some x))))
  (prop example (fn () (eq (last (Cons 1 (Cons 2 (Cons 3 (Nil))))) (Some 3)))))
(def last : (forall (a) (-> (List a) (! [] (Option a)))) (fn (xs) (match xs ((Nil) (None)) ((Cons x r) (match r ((Nil) (Some x)) ((Cons _ _) (last r)))))))

(spec zip-with : (forall (a b c e) (-> (-> a b (! e c)) (List a) (List b) (! e (List c))))
  (prop is-map-of-zip (fn (xs ys) (eq (zip-with (fn (x y) (- x y)) xs ys)
                                      (map (fn (p) (match p ((Pair x y) (- x y)))) (zip xs ys)))))
  (prop example (fn () (eq (zip-with (fn (x y) (- x y)) (Cons 5 (Cons 7 (Nil))) (Cons 1 (Cons 2 (Cons 3 (Nil)))))
                           (Cons 4 (Cons 5 (Nil)))))))
(def zip-with : (forall (a b c e) (-> (-> a b (! e c)) (List a) (List b) (! e (List c)))) (fn (f xs ys) (match xs ((Nil) (Nil))
  ((Cons x r) (match ys ((Nil) (Nil)) ((Cons y s) (let ((z (f x y))) (Cons z (zip-with f r s)))))))))
; What the spec (at Int) can't say: the result type may differ from the inputs', and the
; results come in input order (zip-with Pair is zip).
(law zip-with-pair-is-zip (fn (xs ys) (eq (zip-with (fn (x y) (Pair x y)) xs ys) (zip xs ys))))

(spec enumerate : (forall (a) (-> (List a) (! [] (List (Pair Int a)))))
  (prop is-zip-range (fn (xs) (eq (enumerate xs) (zip (range 0 (length xs)) xs))))
  (prop example (fn () (eq (enumerate (Cons 7 (Cons 8 (Nil)))) (Cons (Pair 0 7) (Cons (Pair 1 8) (Nil)))))))
(def internal.enumerate-from : (forall (a) (-> Int (List a) (! [] (List (Pair Int a))))) (fn (i xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (Pair i x) (internal.enumerate-from (+ i 1) r))))))
(def enumerate : (forall (a) (-> (List a) (! [] (List (Pair Int a))))) (fn (xs) (internal.enumerate-from 0 xs)))

(spec group-by : (forall (a k e) (-> (-> a (! e k)) (List a) (! e (List (Pair k (List a))))))
  (prop runs (fn (xs) (internal.is-runs (fn (x) (compare x 0)) xs (group-by (fn (x) (compare x 0)) xs))))
  (prop example (fn () (eq (group-by (fn (x) (compare x 2)) (Cons 1 (Cons 0 (Cons 3 (Cons 5 (Cons -4 (Nil)))))))
                           (Cons (Pair -1 (Cons 1 (Cons 0 (Nil)))) (Cons (Pair 1 (Cons 3 (Cons 5 (Nil)))) (Cons (Pair -1 (Cons -4 (Nil))) (Nil))))))))
; k: the current run's key; cur: the current run, reversed; done: finished groups, reversed.
(def internal.group-go
  : (forall (a k e) (-> (-> a (! e k)) k (List a) (List (Pair k (List a))) (List a) (! e (List (Pair k (List a))))))
  (fn (key k cur done xs) (match xs
    ((Nil) (reverse (Cons (Pair k (reverse cur)) done)))
    ((Cons y r) (let ((ky (key y)))
      (if (eq ky k) (internal.group-go key k (Cons y cur) done r)
          (internal.group-go key ky (Cons y (Nil)) (Cons (Pair k (reverse cur)) done) r)))))))
(def group-by : (forall (a k e) (-> (-> a (! e k)) (List a) (! e (List (Pair k (List a)))))) (fn (key xs) (match xs ((Nil) (Nil))
  ((Cons x r) (let ((k (key x))) (internal.group-go key k (Cons x (Nil)) (Nil) r))))))

; Generated Ints folded mod 2, so equal neighbours occur.
(spec dedup : (forall (a) (-> (List a) (! [] (List a))))
  (prop nil (fn () (eq (dedup (the (List Int) (Nil))) (Nil))))
  (prop single (fn (x) (eq (dedup (Cons x (Nil))) (Cons x (Nil)))))
  (prop cons2 (fn (a b s) (let ((x (% a 2)) (y (% b 2)) (r (map (fn (z) (% z 2)) s)))
    (eq (dedup (Cons x (Cons y r))) (if (eq x y) (dedup (Cons y r)) (Cons x (dedup (Cons y r))))))))
  (prop no-adjacent-equal (fn (xs) (internal.no-adjacent-equal (dedup (map (fn (x) (% x 2)) xs)))))
  (prop idempotent (fn (xs) (eq (dedup (dedup xs)) (dedup xs))))
  (prop example (fn () (eq (dedup (Cons 1 (Cons 1 (Cons 2 (Cons 1 (Nil)))))) (Cons 1 (Cons 2 (Cons 1 (Nil))))))))
(def dedup : (forall (a) (-> (List a) (! [] (List a)))) (fn (xs) (map (fn (g) (match g ((Pair k _) k))) (group-by (fn (x) x) xs))))

(spec intersperse : (forall (a) (-> a (List a) (! [] (List a))))
  (prop nil (fn (s) (eq (intersperse s (the (List Int) (Nil))) (Nil))))
  (prop single (fn (x s) (eq (intersperse s (Cons x (Nil))) (Cons x (Nil)))))
  (prop cons2 (fn (x y r s) (eq (intersperse s (Cons x (Cons y r))) (Cons x (Cons s (intersperse s (Cons y r)))))))
  (prop length (fn (xs s) (eq (length (intersperse s xs)) (match xs ((Nil) 0) ((Cons _ _) (- (* 2 (length xs)) 1)))))))
(def intersperse : (forall (a) (-> a (List a) (! [] (List a)))) (fn (sep xs) (match xs ((Nil) (Nil))
  ((Cons x r) (match r ((Nil) xs) ((Cons _ _) (Cons x (Cons sep (intersperse sep r)))))))))

; n folded onto -4..4, so chunks both split the list and don't.
(spec chunks : (forall (a) (-> Int (List a) (! [] (List (List a)))))
  (prop concat (fn (xs k) (eq (concat (chunks (% k 5) xs)) xs)))
  (prop sizes (fn (xs k) (let ((n (% k 5))) (internal.chunk-sizes-ok (if (< n 1) 1 n) (chunks n xs)))))
  (prop nonpositive (fn (xs n) (if (< n 1) (eq (chunks n xs) (chunks 1 xs)) true)))
  (prop example (fn () (eq (chunks 2 (Cons 1 (Cons 2 (Cons 3 (Nil)))))
                           (Cons (Cons 1 (Cons 2 (Nil))) (Cons (Cons 3 (Nil)) (Nil)))))))
(def internal.chunks-go : (forall (a) (-> Int Int (List a) (List (List a)) (List a) (! [] (List (List a))))) (fn (w k cur done xs) (match xs
  ((Nil) (reverse (match cur ((Nil) done) ((Cons _ _) (Cons (reverse cur) done)))))
  ((Cons x r) (if (eq (+ k 1) w)
                  (internal.chunks-go w 0 (Nil) (Cons (reverse (Cons x cur)) done) r)
                  (internal.chunks-go w (+ k 1) (Cons x cur) done r))))))
(def chunks : (forall (a) (-> Int (List a) (! [] (List (List a))))) (fn (n xs) (internal.chunks-go (if (< n 1) 1 n) 0 (Nil) (Nil) xs)))

; n folded onto -5..5, so windows exist.
(spec windows : (forall (a) (-> Int (List a) (! [] (List (List a)))))
  (prop model (fn (xs k) (let ((n (% k 6))) (eq (windows n xs) (internal.windows-model n xs)))))
  (prop example (fn () (eq (windows 2 (Cons 1 (Cons 2 (Cons 3 (Nil)))))
                           (Cons (Cons 1 (Cons 2 (Nil))) (Cons (Cons 2 (Cons 3 (Nil))) (Nil)))))))
; len is (length xs). The (Nil) arm is never taken: there len >= n >= 1, so xs is not empty;
; it is there because a match needs every constructor.
(def internal.windows-go : (forall (a) (-> Int Int (List a) (! [] (List (List a))))) (fn (n len xs) (if (< len n) (Nil)
  (match xs ((Nil) (Nil)) ((Cons _ r) (Cons (take n xs) (internal.windows-go n (- len 1) r)))))))
(def windows : (forall (a) (-> Int (List a) (! [] (List (List a))))) (fn (n xs) (if (< n 1) (Nil) (internal.windows-go n (length xs) xs))))

(spec scan : (forall (a b e) (-> (-> b a (! e b)) b (List a) (! e (List b))))
  (prop nil (fn (z) (eq (scan (fn (acc x) (- acc x)) z (Nil)) (Cons z (Nil)))))
  (prop cons (fn (z x xs) (eq (scan (fn (acc y) (- acc y)) z (Cons x xs))
                              (Cons z (scan (fn (acc y) (- acc y)) (- z x) xs)))))
  (prop last-is-fold (fn (z xs) (eq (last (scan (fn (acc y) (- acc y)) z xs))
                                    (Some (fold (fn (acc y) (- acc y)) z xs))))))
(def scan : (forall (a b e) (-> (-> b a (! e b)) b (List a) (! e (List b)))) (fn (f acc xs) (Cons acc (match xs ((Nil) (Nil)) ((Cons x r) (let ((b (f acc x))) (scan f b r)))))))

; Models.
; Whether no two neighbours in xs are eq.
(def internal.no-adjacent-equal (fn (xs) (match xs ((Nil) true)
  ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (eq x y) false (internal.no-adjacent-equal r))))))))
; Whether every chunk in cs has exactly w elements, except the last, which has 1 to w.
(def internal.chunk-sizes-ok (fn (w cs) (match cs ((Nil) true)
  ((Cons c r) (match r ((Nil) (let ((n (length c))) (if (<= 1 n) (<= n w) false)))
                       ((Cons _ _) (if (eq (length c) w) (internal.chunk-sizes-ok w r) false)))))))
; Whether gs is xs cut into maximal runs under key: the runs concatenate to xs, each is
; non-empty and every element's key is its group's, and neighbouring groups' keys differ.
(def internal.is-runs (fn (key xs gs)
  (if (eq (concat (map (fn (g) (match g ((Pair _ ys) ys))) gs)) xs)
      (if (all (fn (g) (match g ((Pair k ys) (match ys ((Nil) false)
                 ((Cons _ _) (all (fn (y) (eq (key y) k)) ys)))))) gs)
          (internal.no-adjacent-equal (map (fn (g) (match g ((Pair k _) k))) gs))
          false)
      false)))
; The windows of xs by drop and take: (Nil) when n < 1; (range lo hi) with hi < lo is (Nil),
; so this covers n > (length xs).
(def internal.windows-model (fn (n xs) (if (< n 1) (Nil)
  (map (fn (i) (take n (drop i xs))) (range 0 (+ (- (length xs) n) 1))))))

; The walks behind the extras, mutated through these laws (LAW_TARGETS).
; enumerate-is-zip-range, group-by-is-runs and windows-is-model restate their spec;
; chunks-are-sized does too, with n folded onto -4..4. group-by-keeps-first-key checks that a
; run's key is its first element's, which an Int-keyed spec can't see. The group-by laws
; start internal.group-go themselves, as group-by does: a mutant that drops the walk's `eq`
; loosens the first-order requirement on group-by's key type, so group-by would go to todo
; and a law through it would never run the mutant.
(law enumerate-is-zip-range (fn (xs) (eq (enumerate xs) (zip (range 0 (length xs)) xs))))
(law group-by-is-runs (fn (xs) (internal.is-runs (fn (y) (compare y 0)) xs (match xs ((Nil) (Nil))
  ((Cons x r) (internal.group-go (fn (y) (compare y 0)) (compare x 0) (Cons x (Nil)) (Nil) r))))))
(law chunks-are-sized (fn (xs k) (let ((n (% k 5)) (cs (chunks n xs)))
  (if (eq (concat cs) xs) (internal.chunk-sizes-ok (if (< n 1) 1 n) cs) false))))
; Keys equal under eq can still differ: Refs compare by contents.
(law group-by-keeps-first-key (fn () (let ((a (ref 0)) (b (ref 0)))
  (match (internal.group-go (fn (r) r) a (Cons a (Nil)) (Nil) (Cons b (Nil)))
    ((Nil) false)
    ((Cons g _) (match g ((Pair k _) (let ((u (ref-set! 1 a))) (eq (ref-get k) 1)))))))))
(law windows-is-model (fn (xs k) (let ((n (% k 6))) (eq (windows n xs) (internal.windows-model n xs)))))

; ---------------------------------------------------------------- sorting

; Models (structural, so obviously right): insertion sort by `compare`, and a stable
; insertion sort of (Pair key x) on keys only. Inserting before the first element that is not
; smaller keeps earlier elements first among equal keys.
(def internal.insert (fn (x xs) (match xs ((Nil) (Cons x (Nil)))
  ((Cons y r) (if (<= (compare x y) 0) (Cons x xs) (Cons y (internal.insert x r)))))))
(def internal.insertion-sort (fn (xs) (match xs ((Nil) (Nil))
  ((Cons x r) (internal.insert x (internal.insertion-sort r))))))
(def internal.insert-by-key (fn (p ps) (match ps ((Nil) (Cons p (Nil)))
  ((Cons q r) (match p ((Pair k _) (match q ((Pair j _)
    (if (<= (compare k j) 0) (Cons p ps) (Cons q (internal.insert-by-key p r)))))))))))
(def internal.insertion-sort-by-key (fn (ps) (match ps ((Nil) (Nil))
  ((Cons p r) (internal.insert-by-key p (internal.insertion-sort-by-key r))))))
(def internal.sorted? (fn (xs) (match xs ((Nil) true)
  ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= (compare x y) 0) (internal.sorted? r) false)))))))

; Collapses keys to 0 or 1 so generated (Pair key x) lists have many equal keys.
(def internal.coarse (fn (p) (match p ((Pair k x) (Pair (if (< k 0) 0 1) x)))))

; Half the length, rounded down, without division (which would add exn).
(spec internal.half : (forall (a) (-> (List a) (! [] Int)))
  (prop doubles (fn (xs) (let ((h (internal.half xs)) (n (length xs)))
    (if (eq (+ h h) n) true (eq (+ (+ h h) 1) n)))))
  (prop examples (fn () (if (eq (internal.half (Cons 1 (Nil))) 0)
                            (eq (internal.half (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Nil)))))) 2)
                            false))))
(def internal.half (fn (xs) (match xs ((Nil) 0)
  ((Cons _ r) (match r ((Nil) 0) ((Cons _ s) (+ 1 (internal.half s))))))))

; Merges two key-sorted lists of (Pair key x), comparing keys only; on equal keys the left
; list's element comes first (what makes merge sort stable).
(spec internal.merge : (forall (k a) (-> (List (Pair k a)) (List (Pair k a)) (! [] (List (Pair k a)))))
  (prop sorted (fn (ps qs) (eq (internal.merge (internal.insertion-sort-by-key ps)
                                               (internal.insertion-sort-by-key qs))
                               (internal.insertion-sort-by-key (append ps qs)))))
  (prop ties (fn (ps qs)
    (let ((ps (map internal.coarse ps)) (qs (map internal.coarse qs)))
      (eq (internal.merge (internal.insertion-sort-by-key ps) (internal.insertion-sort-by-key qs))
          (internal.insertion-sort-by-key (append ps qs))))))
  (prop nil-right (fn (ps) (eq (internal.merge ps (Nil)) ps)))
  (prop nil-left (fn (ps) (eq (internal.merge (Nil) ps) ps))))
; total: every call drops the head of one of the two lists.
(def internal.merge (fn (xs ys) (match xs ((Nil) ys)
  ((Cons x r) (match ys ((Nil) xs)
    ((Cons y s) (match x ((Pair k _) (match y ((Pair j _)
      (if (<= (compare k j) 0)
          (Cons x (internal.merge r ys))
          (Cons y (internal.merge xs s)))))))))))))
(assume-total internal.merge)

(spec internal.merge-sort : (forall (k a) (-> (List (Pair k a)) (! [] (List (Pair k a)))))
  (prop is-insertion-sort (fn (ps) (eq (internal.merge-sort ps) (internal.insertion-sort-by-key ps))))
  (prop stable (fn (ps) (let ((ps (map internal.coarse ps)))
    (eq (internal.merge-sort ps) (internal.insertion-sort-by-key ps))))))
; total: lists of two or more split into two strictly shorter halves.
(def internal.merge-sort (fn (ps) (match ps ((Nil) ps)
  ((Cons _ r) (match r ((Nil) ps)
    ((Cons _ _) (let ((h (internal.half ps)))
      (internal.merge (internal.merge-sort (take h ps)) (internal.merge-sort (drop h ps))))))))))
(assume-total internal.merge-sort)

(spec sort-by : (forall (a k e) (-> (-> a (! e k)) (List a) (! e (List a))))
  (prop stable (fn (xs) (eq (sort-by (fn (x) (if (< x 0) 0 1)) xs)
                            (append (filter (fn (x) (< x 0)) xs) (filter (fn (x) (>= x 0)) xs)))))
  (prop identity (fn (xs) (eq (sort-by (fn (x) x) xs) (internal.insertion-sort xs))))
  (prop descending (fn (xs) (eq (sort-by (fn (x) (- -1 x)) xs) (reverse (sort xs)))))
  (prop example (fn () (eq (sort-by (fn (x) (- 0 (* x x))) (Cons 1 (Cons -3 (Cons 2 (Cons 3 (Cons -1 (Nil)))))))
                           (Cons -3 (Cons 3 (Cons 2 (Cons 1 (Cons -1 (Nil))))))))))

(def sort-by : (forall (a k e) (-> (-> a (! e k)) (List a) (! e (List a)))) (fn (key xs)
  (map (fn (p) (match p ((Pair _ x) x)))
       (internal.merge-sort (map (fn (x) (Pair (key x) x)) xs)))))

(spec sort : (forall (a) (-> (List a) (! [] (List a))))
  (prop sorted (fn (xs) (internal.sorted? (sort xs))))
  (prop length (fn (xs) (eq (length (sort xs)) (length xs))))
  (prop permutation (fn (xs) (eq (sort xs) (sort (reverse xs)))))
  (prop is-insertion-sort (fn (xs) (eq (sort xs) (internal.insertion-sort xs))))
  (prop example (fn () (eq (sort (Cons 3 (Cons 1 (Cons 2 (Cons 1 (Nil))))))
                           (Cons 1 (Cons 1 (Cons 2 (Cons 3 (Nil)))))))))
(def sort : (forall (a) (-> (List a) (! [] (List a)))) (fn (xs) (sort-by (fn (x) x) xs)))
(refines sort-agrees sort internal.insertion-sort)
; sort-by is stable on keys of any type; here (Pair key x) sorted on the key.
(law sort-by-is-stable (fn (ps) (eq (sort-by (fn (p) (match p ((Pair k _) k))) ps)
                                    (internal.insertion-sort-by-key ps))))
(law sort-by-ties (fn (ps) (let ((ps (map internal.coarse ps)))
  (eq (sort-by (fn (p) (match p ((Pair k _) k))) ps) (internal.insertion-sort-by-key ps)))))
