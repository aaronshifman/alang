; std.queue: double-ended queues as Okasaki's banker's deque (c = 3): a front list and a back
; list (last element first), each with its length, rebalanced when they leave the balance
; internal.balanced states. Pushes and pops are O(1) amortised for single-threaded use (reusing
; an old version can repeat a rebalance: there is no laziness); peeks and queue-size are O(1).
; Subject last (S1): the element first, the queue last.
(namespace std.queue)
(use std.list)
(use std.option)

; Opaque (L1): only std.queue builds or takes apart a queue; generated queues come from
; queue-from-list, and eq/compare/hash/show see queue-to-list (a queue shows as
; (queue-from-list …)).
(data (Queue a) (opaque) (generate-via queue-from-list) (canonical-via queue-to-list)
  (QueueOf Int (List a) Int (List a)))

; ---------------------------------------------------------------- the invariant

; The deque's balance condition on the two lengths.
(def internal.balanced : (-> Int Int (! [] Bool)) (fn (lf lr)
  (if (<= lf (+ (* 3 lr) 1)) (<= lr (+ (* 3 lf) 1)) false)))
; The stored lengths are the lists' lengths and the sides are within balance.
(def internal.valid : (forall (a) (-> (Queue a) (! [] Bool))) (fn (q) (match q ((QueueOf lf f lr r)
  (if (eq lf (length f)) (if (eq lr (length r)) (internal.balanced lf lr) false) false)))))
; The two lists as they are stored: front (head first) and back (last element first).
(def internal.parts : (forall (a) (-> (Queue a) (! [] (Pair (List a) (List a))))) (fn (q)
  (match q ((QueueOf _ f _ r) (Pair f r)))))

; ---------------------------------------------------------------- rebalancing

; xs reversed onto ys: (append (reverse xs) ys) in one walk, without reverse's fold.
(spec internal.rev-onto : (forall (a) (-> (List a) (List a) (! [] (List a))))
  (prop model (fn (xs ys) (eq (internal.rev-onto xs ys) (append (reverse xs) ys))))
  (prop example (fn () (eq (internal.rev-onto (range 0 3) (Cons 9 (Nil))) (Cons 2 (Cons 1 (Cons 0 (Cons 9 (Nil)))))))))
(def internal.rev-onto : (forall (a) (-> (List a) (List a) (! [] (List a)))) (fn (xs ys)
  (match xs ((Nil) ys) ((Cons x r) (internal.rev-onto r (Cons x ys))))))

; Takes elements from xs onto acc (so they end up reversed) while k + k < n, counting k up:
; from k = 0, the first ceil(n/2) elements, or all of xs if it is shorter. Returns the final k,
; the taken elements (last taken first, on top of acc) and the rest of xs. Comparing k + k
; with n halves without `/`, so no exn reaches the queue (N5a A15).
(spec internal.halves : (forall (a) (-> Int Int (List a) (List a) (! [] (Pair Int (Pair (List a) (List a))))))
  ; from k = 0: the shortest prefix with k + k >= n, or all of xs (n folded into -4..59, so it
  ; is near the generated lists' lengths).
  (prop cut (fn (xs m) (let ((n (- (bit-and m 63) 4))) (match (internal.halves n 0 xs (Nil)) ((Pair k (Pair a rest))
    (if (eq (append (reverse a) rest) xs)
      (if (eq k (length a))
        (if (< (+ k k) n) (eq rest (Nil)) (if (<= k 0) true (< (+ (- k 1) (- k 1)) n)))
        false)
      false))))))
  ; starting at k = j counts from j, and the taken elements go on top of acc.
  (prop offset (fn (xs m i ys) (let ((n (- (bit-and m 63) 8)) (j (- (bit-and i 15) 4)))
    (eq (internal.halves n j xs ys)
      (match (internal.halves (- n (+ j j)) 0 xs (Nil)) ((Pair k (Pair a rest)) (Pair (+ k j) (Pair (append a ys) rest))))))))
  (prop examples (fn () (if (eq (internal.halves 5 0 (range 0 6) (Nil)) (Pair 3 (Pair (Cons 2 (Cons 1 (Cons 0 (Nil)))) (range 3 6))))
    (eq (internal.halves 6 0 (range 0 2) (Nil)) (Pair 2 (Pair (Cons 1 (Cons 0 (Nil))) (Nil)))) false))))
(def internal.halves : (forall (a) (-> Int Int (List a) (List a) (! [] (Pair Int (Pair (List a) (List a)))))) (fn (n k xs acc)
  (if (< (+ k k) n)
    (match xs ((Nil) (Pair k (Pair acc xs))) ((Cons x r) (internal.halves n (+ k 1) r (Cons x acc))))
    (Pair k (Pair acc xs)))))

; The queue with these sides, split evenly when one is more than three times the other plus
; one: the heavy side keeps its ceil(n/2) outer elements, and the rest move to the other side.
; The lengths are known, so a rebalance walks about 1.5n elements and counts none.
(spec internal.check : (forall (a) (-> Int (List a) Int (List a) (! [] (Queue a))))
  ; pins the O(1) path: within balance there is no rebalance, and the sides are kept as they are.
  (prop keeps (fn (f r) (let ((lf (length f)) (lr (length r)))
    (if (internal.balanced lf lr) (eq (internal.parts (internal.check lf f lr r)) (Pair f r)) true))))
  ; out of balance, the elements are split evenly (the sides differ by at most one).
  (prop splits (fn (f r) (let ((lf (length f)) (lr (length r)))
    (if (internal.balanced lf lr) true
      (let ((q (internal.check lf f lr r)))
        (match (internal.parts q) ((Pair g s) (let ((lg (length g)) (ls (length s)))
          (if (internal.valid q)
            (if (eq (append g (reverse s)) (append f (reverse r))) (if (<= ls (+ lg 1)) (<= lg (+ ls 1)) false) false)
            false)))))))))
  (prop valid (fn (f r) (internal.valid (internal.check (length f) f (length r) r))))
  ; the boundaries: 4 against 1 is kept, 5 against 1 is split (both ways round), and with an odd
  ; total the heavy side keeps the odd element.
  (prop boundaries (fn () (if (eq (internal.parts (internal.check 4 (range 0 4) 1 (Cons 4 (Nil)))) (Pair (range 0 4) (Cons 4 (Nil))))
    (if (eq (internal.parts (internal.check 1 (Cons 0 (Nil)) 4 (reverse (range 1 5)))) (Pair (Cons 0 (Nil)) (reverse (range 1 5))))
      (if (eq (internal.parts (internal.check 5 (range 0 5) 1 (Cons 5 (Nil)))) (Pair (range 0 3) (reverse (range 3 6))))
        (eq (internal.parts (internal.check 1 (Cons 0 (Nil)) 5 (reverse (range 1 6)))) (Pair (range 0 3) (reverse (range 3 6))))
        false) false) false)))
  (prop odd (fn () (if (eq (internal.parts (internal.check 6 (range 0 6) 1 (Cons 6 (Nil)))) (Pair (range 0 4) (reverse (range 4 7))))
    (eq (internal.parts (internal.check 1 (Cons 0 (Nil)) 6 (reverse (range 1 7)))) (Pair (range 0 3) (reverse (range 3 7))))
    false))))
(def internal.check : (forall (a) (-> Int (List a) Int (List a) (! [] (Queue a)))) (fn (lf f lr r)
  (if (> lf (+ (* 3 lr) 1))
    (match (internal.halves (+ lf lr) 0 f (Nil)) ((Pair k (Pair a rest))
      (QueueOf k (internal.rev-onto a (Nil)) (- (+ lf lr) k) (append r (internal.rev-onto rest (Nil))))))
    (if (> lr (+ (* 3 lf) 1))
      (match (internal.halves (+ lf lr) 0 r (Nil)) ((Pair k (Pair a rest))
        (QueueOf (- (+ lf lr) k) (append f (internal.rev-onto rest (Nil))) k (internal.rev-onto a (Nil)))))
      (QueueOf lf f lr r)))))

; ---------------------------------------------------------------- building and viewing

(spec queue-empty : (forall (a) (Queue a))
  (prop empty (fn () (eq (queue-to-list (the (Queue Int) queue-empty)) (Nil))))
  (prop size (fn () (eq (queue-size (the (Queue Int) queue-empty)) 0)))
  (prop valid (fn () (internal.valid (the (Queue Int) queue-empty)))))
(def queue-empty : (forall (a) (Queue a)) (QueueOf 0 (Nil) 0 (Nil)))

(spec queue-to-list : (forall (a) (-> (Queue a) (! [] (List a))))
  (prop after-pushes (fn (xs ys) (eq (queue-to-list (fold internal.pushed-front (queue-from-list xs) ys)) (append (reverse ys) xs))))
  (prop after-back-pushes (fn (xs ys) (eq (queue-to-list (fold internal.pushed-back (queue-from-list xs) ys)) (append xs ys)))))
(def queue-to-list : (forall (a) (-> (Queue a) (! [] (List a)))) (fn (q) (match q ((QueueOf _ f _ r) (append f (internal.rev-onto r (Nil)))))))

(spec queue-from-list : (forall (a) (-> (List a) (! [] (Queue a))))
  (prop round-trip (fn (xs) (eq (queue-to-list (queue-from-list xs)) xs)))
  (prop valid (fn (xs) (internal.valid (queue-from-list xs))))
  (prop size (fn (xs) (eq (queue-size (queue-from-list xs)) (length xs)))))
(def queue-from-list : (forall (a) (-> (List a) (! [] (Queue a)))) (fn (xs) (internal.check (length xs) xs 0 (Nil))))

(spec queue-size : (forall (a) (-> (Queue a) (! [] Int)))
  (prop model (fn (xs ys) (eq (queue-size (fold internal.pushed-back (queue-from-list xs) ys)) (+ (length xs) (length ys)))))
  (prop mixed (fn (xs ys zs) (eq (queue-size (internal.built xs ys zs)) (+ (length xs) (+ (length ys) (length zs))))))
  (prop after-pops (fn (xs ys zs) (let ((q (internal.built xs ys zs)) (n (length (queue-to-list (internal.built xs ys zs)))))
    (match (pop-front q) ((None) (eq (queue-size q) 0))
      ((Some (Pair _ p)) (match (pop-back p) ((None) (eq (queue-size p) (- n 1)))
        ((Some (Pair _ p2)) (eq (queue-size p2) (- n 2))))))))))
(def queue-size : (forall (a) (-> (Queue a) (! [] Int))) (fn (q) (match q ((QueueOf lf _ lr _) (+ lf lr)))))

; ---------------------------------------------------------------- pushing

(spec push-back : (forall (a) (-> a (Queue a) (! [] (Queue a))))
  (prop model (fn (xs x) (eq (queue-to-list (push-back x (queue-from-list xs))) (append xs (Cons x (Nil))))))
  (prop valid (fn (xs ys zs x) (internal.valid (push-back x (internal.built xs ys zs)))))
  ; pins the O(1) path: a push that keeps the balance only conses onto the back.
  (prop in-place (fn (xs ys zs x) (let ((q (internal.built xs ys zs))) (match (internal.parts q) ((Pair f r)
    (if (internal.balanced (length f) (+ (length r) 1)) (eq (internal.parts (push-back x q)) (Pair f (Cons x r))) true))))))
  (prop valid-after-pushes (fn (q xs) (internal.valid (fold (fn (p x) (push-back x p)) q xs)))))
(def push-back : (forall (a) (-> a (Queue a) (! [] (Queue a)))) (fn (x q)
  (match q ((QueueOf lf f lr r) (internal.check lf f (+ lr 1) (Cons x r))))))

(spec push-front : (forall (a) (-> a (Queue a) (! [] (Queue a))))
  (prop model (fn (xs x) (eq (queue-to-list (push-front x (queue-from-list xs))) (Cons x xs))))
  (prop valid (fn (xs ys zs x) (internal.valid (push-front x (internal.built xs ys zs)))))
  ; pins the O(1) path: a push that keeps the balance only conses onto the front.
  (prop in-place (fn (xs ys zs x) (let ((q (internal.built xs ys zs))) (match (internal.parts q) ((Pair f r)
    (if (internal.balanced (+ (length f) 1) (length r)) (eq (internal.parts (push-front x q)) (Pair (Cons x f) r)) true))))))
  (prop valid-after-pushes (fn (q xs) (internal.valid (fold (fn (p x) (push-front x p)) q xs)))))
(def push-front : (forall (a) (-> a (Queue a) (! [] (Queue a)))) (fn (x q)
  (match q ((QueueOf lf f lr r) (internal.check (+ lf 1) (Cons x f) lr r)))))

; Fold callbacks (fold keeps its (acc x) callback, S1 J11).
(def internal.pushed-back : (forall (a) (-> (Queue a) a (! [] (Queue a)))) (fn (q x) (push-back x q)))
(def internal.pushed-front : (forall (a) (-> (Queue a) a (! [] (Queue a)))) (fn (q x) (push-front x q)))
; A queue for the properties: xs, then back pushed at the back, then front pushed at the front,
; so it reaches lopsided and boundary shapes (one side 3 times the other plus 1) that
; queue-from-list's even splits never do. Its elements: (append (reverse front) (append xs back)).
(def internal.built : (forall (a) (-> (List a) (List a) (List a) (! [] (Queue a)))) (fn (xs back front)
  (fold internal.pushed-front (fold internal.pushed-back (queue-from-list xs) back) front)))

; ---------------------------------------------------------------- popping and peeking

; The popped queue as a list, to compare with a model.
(def internal.viewed : (forall (a) (-> (Option (Pair a (Queue a))) (! [] (Option (Pair a (List a)))))) (fn (o)
  (option-map (fn (p) (match p ((Pair x q) (Pair x (queue-to-list q))))) o)))

(spec pop-front : (forall (a) (-> (Queue a) (! [] (Option (Pair a (Queue a))))))
  (prop model (fn (xs) (eq (internal.viewed (pop-front (queue-from-list xs)))
                           (match xs ((Nil) (None)) ((Cons x r) (Some (Pair x r)))))))
  ; pushed at the back, so the front can be empty with one element at the back.
  (prop after-back-pushes (fn (xs ys) (eq (internal.viewed (pop-front (fold internal.pushed-back (queue-from-list xs) ys)))
                           (match (append xs ys) ((Nil) (None)) ((Cons x r) (Some (Pair x r)))))))
  ; from lopsided and boundary shapes too, where the pop rebalances.
  (prop valid (fn (xs ys zs) (match (pop-front (internal.built xs ys zs)) ((None) true) ((Some (Pair _ q2)) (internal.valid q2)))))
  ; pins the O(1) path: a pop that keeps the balance only takes the front's head.
  (prop in-place (fn (xs ys zs) (let ((q (internal.built xs ys zs))) (match (internal.parts q) ((Pair f r) (match f ((Nil) true) ((Cons _ f2)
    (if (internal.balanced (length f2) (length r))
      (eq (option-map (fn (p) (match p ((Pair _ q2) (internal.parts q2)))) (pop-front q)) (Some (Pair f2 r))) true))))))))
  (prop valid-after-back-pushes (fn (xs ys) (match (pop-front (fold internal.pushed-back (queue-from-list xs) ys))
    ((None) true) ((Some (Pair _ q2)) (internal.valid q2))))))
(def pop-front : (forall (a) (-> (Queue a) (! [] (Option (Pair a (Queue a)))))) (fn (q)
  (match q ((QueueOf lf f lr r) (match f
    ((Cons x f2) (Some (Pair x (internal.check (- lf 1) f2 lr r))))
    ; an empty front leaves at most one element at the back (the invariant).
    ((Nil) (match r ((Nil) (None)) ((Cons x _) (Some (Pair x queue-empty))))))))))

(spec pop-back : (forall (a) (-> (Queue a) (! [] (Option (Pair a (Queue a))))))
  (prop model (fn (xs) (eq (internal.viewed (pop-back (queue-from-list xs)))
                           (match (reverse xs) ((Nil) (None)) ((Cons x r) (Some (Pair x (reverse r))))))))
  (prop after-front-pushes (fn (xs ys) (eq (internal.viewed (pop-back (fold internal.pushed-front (queue-from-list xs) ys)))
                           (match (reverse (append (reverse ys) xs)) ((Nil) (None)) ((Cons x r) (Some (Pair x (reverse r))))))))
  ; from lopsided and boundary shapes too, where the pop rebalances.
  (prop valid (fn (xs ys zs) (match (pop-back (internal.built xs ys zs)) ((None) true) ((Some (Pair _ q2)) (internal.valid q2)))))
  ; pins the O(1) path: a pop that keeps the balance only takes the back's head.
  (prop in-place (fn (xs ys zs) (let ((q (internal.built xs ys zs))) (match (internal.parts q) ((Pair f r) (match r ((Nil) true) ((Cons _ r2)
    (if (internal.balanced (length f) (length r2))
      (eq (option-map (fn (p) (match p ((Pair _ q2) (internal.parts q2)))) (pop-back q)) (Some (Pair f r2))) true))))))))
  (prop valid-after-front-pushes (fn (xs ys) (match (pop-back (fold internal.pushed-front (queue-from-list xs) ys))
    ((None) true) ((Some (Pair _ q2)) (internal.valid q2))))))
(def pop-back : (forall (a) (-> (Queue a) (! [] (Option (Pair a (Queue a)))))) (fn (q)
  (match q ((QueueOf lf f lr r) (match r
    ((Cons x r2) (Some (Pair x (internal.check lf f (- lr 1) r2))))
    ; an empty back leaves at most one element at the front (the invariant).
    ((Nil) (match f ((Nil) (None)) ((Cons x _) (Some (Pair x queue-empty))))))))))

(spec peek-front : (forall (a) (-> (Queue a) (! [] (Option a))))
  (prop model (fn (xs ys) (eq (peek-front (fold internal.pushed-back (queue-from-list xs) ys))
                              (match (append xs ys) ((Nil) (None)) ((Cons x _) (Some x))))))
  (prop empty (fn () (eq (peek-front (the (Queue Int) queue-empty)) (None))))
  (prop is-pop (fn (xs ys zs) (let ((q (internal.built xs ys zs)))
    (eq (peek-front q) (option-map (fn (p) (match p ((Pair x _) x))) (pop-front q)))))))
; O(1) worst case: the front's head, or (the front empty) the back's one element. No rebalance.
(def peek-front : (forall (a) (-> (Queue a) (! [] (Option a)))) (fn (q)
  (match q ((QueueOf _ f _ r) (match f ((Cons x _) (Some x))
    ((Nil) (match r ((Cons x _) (Some x)) ((Nil) (None)))))))))

(spec peek-back : (forall (a) (-> (Queue a) (! [] (Option a))))
  (prop model (fn (xs ys) (eq (peek-back (fold internal.pushed-front (queue-from-list xs) ys)) (last (append (reverse ys) xs)))))
  (prop empty (fn () (eq (peek-back (the (Queue Int) queue-empty)) (None))))
  (prop is-pop (fn (xs ys zs) (let ((q (internal.built xs ys zs)))
    (eq (peek-back q) (option-map (fn (p) (match p ((Pair x _) x))) (pop-back q))))))
  (prop after-back-pushes (fn (xs ys) (let ((q (fold internal.pushed-back (queue-from-list xs) ys)))
    (eq (peek-back q) (last (append xs ys)))))))
; O(1) worst case: the back's head, or (the back empty) the front's one element. No rebalance.
(def peek-back : (forall (a) (-> (Queue a) (! [] (Option a)))) (fn (q)
  (match q ((QueueOf _ f _ r) (match r ((Cons x _) (Some x))
    ((Nil) (match f ((Cons x _) (Some x)) ((Nil) (None)))))))))

; ---------------------------------------------------------------- laws

; Pops until empty, from the front or the back: a fold over (range 0 (queue-size q)).
(def internal.drain-front : (forall (a) (-> (Queue a) (! [] (List a)))) (fn (q)
  (match (fold (fn (acc _) (match acc ((Pair out p) (match (pop-front p) ((None) acc) ((Some (Pair x p2)) (Pair (Cons x out) p2))))))
    (Pair (Nil) q) (range 0 (queue-size q)))
    ((Pair out _) (reverse out)))))
(def internal.drain-back : (forall (a) (-> (Queue a) (! [] (List a)))) (fn (q)
  (match (fold (fn (acc _) (match acc ((Pair out p) (match (pop-back p) ((None) acc) ((Some (Pair x p2)) (Pair (Cons x out) p2))))))
    (Pair (Nil) q) (range 0 (queue-size q)))
    ((Pair out _) (reverse out)))))
(law fifo (fn (xs) (eq (internal.drain-front (fold internal.pushed-back queue-empty xs)) xs)))
(law lifo (fn (xs) (eq (internal.drain-back (fold internal.pushed-back queue-empty xs)) (reverse xs))))

; A queue operation, for the model law.
(data internal.Op (internal.OpPushF Int) (internal.OpPushB Int) (internal.OpPopF) (internal.OpPopB))
; Runs ops on a queue and on the list model; false as soon as they disagree or the queue is invalid.
(def internal.run-ops : (-> (List internal.Op) (Queue Int) (List Int) (! [] Bool)) (fn (ops q xs)
  (if (if (internal.valid q) (eq (queue-to-list q) xs) false)
    (match ops ((Nil) true)
      ((Cons o rest) (match o
        ((internal.OpPushF v) (internal.run-ops rest (push-front v q) (Cons v xs)))
        ((internal.OpPushB v) (internal.run-ops rest (push-back v q) (append xs (Cons v (Nil)))))
        ((internal.OpPopF) (match (pop-front q) ((None) (if (eq xs (Nil)) (internal.run-ops rest q xs) false))
                    ((Some (Pair v q2)) (match xs ((Cons y ys) (if (eq v y) (internal.run-ops rest q2 ys) false)) ((Nil) false)))))
        ((internal.OpPopB) (match (pop-back q) ((None) (if (eq xs (Nil)) (internal.run-ops rest q xs) false))
                    ((Some (Pair v q2)) (match (reverse xs) ((Cons y ys) (if (eq v y) (internal.run-ops rest q2 (reverse ys)) false)) ((Nil) false))))))))
    false)))
; Any sequence of pushes and pops agrees with the same operations on a list, and every queue
; on the way is valid.
(law agrees-with-a-list (fn (xs ops) (internal.run-ops ops (queue-from-list xs) xs)))
