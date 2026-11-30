; std.task: structured-concurrency helpers over the builtins (scope, spawn, chan, send, recv,
; close, timeout, race). Properties run under the seeded scheduler and eval's virtual clock
; (sleep waits no wall time; time passes only when every task waits), so every run is
; deterministic and the timing laws are exact.
;
; Inside a spec the subject's rows are pure, so its properties pass pure callbacks: they pin
; down the values. What needs a callback that sleeps (worker counts, timing, order under
; varying delays, cancellation) is stated as laws.
(namespace std.task)
(use std.list)
(use std.int)

; ---------------------------------------------------------------- helpers

; Sends every x of xs to c, in order.
(def internal.feed (fn (c xs) (fold (fn (u x) (send x c)) unit xs)))
; Everything c holds until it is closed and empty, in the order received.
(def internal.drain (fn (c) (match (recv c)
  ((None) (Nil))
  ((Some x) (Cons x (internal.drain c))))))
; A new channel holding xs, closed.
(def internal.closed-chan (fn (xs) (let ((c (chan (length xs))))
  (let ((u (internal.feed c xs)) (v (close c))) c))))
; How long thunk t takes on the virtual clock, paired with its value.
(def internal.timed (fn (t) (let ((t0 (now-ms))) (let ((x (t))) (Pair (- (now-ms) t0) x)))))
; A worker count from a generated Int: -1 to 4 (-5 for INT_MIN, whose abs is itself), so
; n <= 0 comes up too.
(def internal.workers (fn (n) (- (% (abs n) 6) 1)))
; ceil(k / max(n, 1)): the rounds max(n, 1) workers need for k jobs of equal length.
(def internal.rounds (fn (n k) (let ((m (max n 1))) (/ (+ k (- m 1)) m))))
; A callback that sleeps d ms, then returns x.
(def internal.after (fn (d x) (let ((u (sleep d))) x)))

; ---------------------------------------------------------------- worker-pool

; One worker: receives from in until it is closed and empty, sending (f x) to out for each x.
(spec internal.work : (forall (a b e) (-> (-> a (! e b)) (Chan a) (Chan b) (! [exn async div | e] Unit)))
  (prop in-order (fn (xs) (let ((out (chan (length xs))))
    (let ((u (internal.work (fn (x) (* x 3)) (internal.closed-chan xs) out)) (v (close out)))
      (eq (internal.drain out) (map (fn (x) (* x 3)) xs))))))
  (prop example (fn () (let ((out (chan 2)))
    (let ((u (internal.work (fn (x) (- x 1)) (internal.closed-chan (Cons 5 (Cons 7 (Nil)))) out))
          (v (close out)))
      (eq (internal.drain out) (Cons 4 (Cons 6 (Nil)))))))))
; Annotated with its spec's type: inferred, f would share the [exn async div] that the loop
; adds itself (plan A26), and a caller's f need not allow them.
(def internal.work : (forall (a b e) (-> (-> a (! e b)) (Chan a) (Chan b) (! [exn async div | e] Unit)))
  (fn (f in out) (match (recv in)
    ((None) unit)
    ((Some x) (let ((u (send (f x) out))) (internal.work f in out))))))

; Spawns max(n, 1) workers into s.
(def internal.start : (forall (a b e) (-> Scope Int (-> a (! e b)) (Chan a) (Chan b) (! [exn async div | e] Unit)))
  (fn (s n f in out)
    (fold (fn (v i) (let ((t (spawn (fn () (internal.work f in out)) s))) unit))
          unit (range 0 (max n 1)))))

(spec worker-pool : (forall (a b e) (-> Int (-> a (! e b)) (Chan a) (Chan b) (! [exn async div | e] Unit)))
  (prop maps-every-input (fn (n xs) (let ((out (chan (length xs))))
    (let ((u (worker-pool (internal.workers n) (fn (x) (* x 2)) (internal.closed-chan xs) out)))
      (eq (sort (internal.drain out)) (sort (map (fn (x) (* x 2)) xs)))))))
  (prop while-fed (fn (n xs) (let ((in (chan 1)) (out (chan (length xs))))
    (let ((u (scope (fn (s)
      (let ((p (spawn (fn () (let ((v (internal.feed in xs))) (close in))) s)))
        (worker-pool (internal.workers n) (fn (x) (- x 1)) in out))))))
      (eq (sort (internal.drain out)) (sort (map (fn (x) (- x 1)) xs)))))))
  (prop example (fn () (let ((out (chan 3)))
    (let ((u (worker-pool 2 (fn (x) (* x x)) (internal.closed-chan (Cons 1 (Cons 2 (Cons 3 (Nil))))) out)))
      (eq (sort (internal.drain out)) (Cons 1 (Cons 4 (Cons 9 (Nil))))))))))
; Annotated with its spec's type, as internal.work is.
(def worker-pool : (forall (a b e) (-> Int (-> a (! e b)) (Chan a) (Chan b) (! [exn async div | e] Unit)))
  (fn (n f in out)
    (let ((u (scope (fn (s) (internal.start s n f in out))))) (close out))))
; k jobs of 10 ms each take ceil(k / max(n, 1)) rounds: max(n, 1) workers run at once.
(law worker-pool-runs-n-workers (fn (n xs) (let ((m (internal.workers n)) (out (chan (length xs))))
  (let ((in (internal.closed-chan xs)))
    (match (internal.timed (fn () (worker-pool m (internal.after 10) in out)))
      ((Pair dt _) (if (eq dt (* 10 (internal.rounds m (length xs))))
                       (eq (sort (internal.drain out)) (sort xs))
                       false)))))))

; ---------------------------------------------------------------- par-map

(spec par-map : (forall (a b e) (-> Int (-> a (! e b)) (List a) (! [exn async | e] (List b))))
  (prop one (fn (xs) (eq (par-map 1 (fn (x) (+ x 1)) xs) (map (fn (x) (+ x 1)) xs))))
  (prop two (fn (xs) (eq (par-map 2 (fn (x) (+ x 1)) xs) (map (fn (x) (+ x 1)) xs))))
  (prop eight (fn (xs) (eq (par-map 8 (fn (x) (+ x 1)) xs) (map (fn (x) (+ x 1)) xs))))
  (prop non-positive (fn (n xs) (let ((m (- 0 (abs n))))
    (eq (par-map m (fn (x) (* x 3)) xs) (map (fn (x) (* x 3)) xs)))))
  (prop example (fn () (eq (par-map 3 (fn (x) (* x x)) (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Nil))))))
                           (Cons 1 (Cons 4 (Cons 9 (Cons 16 (Nil)))))))))
(assume-total par-map)
; total: in is closed before the pool starts, so each worker stops once in is empty (k
; receives in all); the pool closes out when they are done, so draining it ends after k.
; Starts min(n, length xs) workers (at least 1): more could never all be busy.
; Annotated with its spec's type plus the div the claim removes (plan A26).
(def par-map : (forall (a b e) (-> Int (-> a (! e b)) (List a) (! [exn async div | e] (List b))))
  (fn (n f xs) (let ((out (chan (length xs))))
    (let ((u (worker-pool (min n (length xs)) (fn (p) (match p ((Pair i x) (Pair i (f x)))))
                          (internal.closed-chan (zip (range 0 (length xs)) xs)) out)))
      (map (fn (p) (match p ((Pair _ y) y)))
           (sort-by (fn (p) (match p ((Pair i _) i))) (internal.drain out)))))))
; At most one worker per input: a worker count far past the task limit (10000 alive at
; once) still works for a short list.
(law par-map-caps-workers (fn (xs) (eq (par-map 20000 (fn (x) (+ x 1)) xs) (map (fn (x) (+ x 1)) xs))))
; Results come back in input order even when later inputs finish first.
(law par-map-keeps-input-order (fn (n xs)
  (eq (par-map (internal.workers n) (fn (x) (internal.after (% (abs x) 7) (* x 2))) xs)
      (map (fn (x) (* x 2)) xs))))
; k calls of 10 ms each take ceil(k / max(n, 1)) rounds.
(law par-map-runs-n-workers (fn (n xs) (let ((m (internal.workers n)))
  (match (internal.timed (fn () (par-map m (internal.after 10) xs)))
    ((Pair dt ys) (if (eq ys xs) (eq dt (* 10 (internal.rounds m (length xs)))) false))))))

; ---------------------------------------------------------------- with-timeout

(spec with-timeout : (forall (a e) (-> Int a (-> Unit (! e a)) (! [exn async | e] a)))
  (prop quick (fn (ms x y) (eq (with-timeout (+ 1 (abs (% ms 50))) y (fn () x)) x)))
  (prop example (fn () (eq (with-timeout 5 0 (fn () 7)) 7))))
(def with-timeout : (forall (a e) (-> Int a (-> Unit (! e a)) (! [exn async | e] a)))
  (fn (ms fallback thunk) (match (timeout ms thunk) ((Some x) x) ((None) fallback))))
; A thunk that sleeps past ms gives the fallback, after exactly ms.
(law with-timeout-falls-back (fn (ms d x y) (let ((t (+ 1 (abs (% ms 50)))))
  (eq (internal.timed (fn () (with-timeout t y (fn () (internal.after (+ t (+ 1 (abs (% d 10)))) x)))))
      (Pair t y)))))
; One that finishes before ms gives its value, as soon as it is done.
(law with-timeout-waits-for-quick (fn (ms d x y) (let ((t (+ 1 (abs (% ms 50)))))
  (eq (internal.timed (fn () (with-timeout (+ t (+ 1 (abs (% d 10)))) y (fn () (internal.after t x)))))
      (Pair t x)))))
; A thunk that overruns is cancelled: it never gets past its sleep, even given the time.
(law with-timeout-cancels-overrun (fn (ms d x y) (let ((t (+ 1 (abs (% ms 20)))) (done (mutex 0)))
  (let ((r (with-timeout t y (fn () (let ((u (sleep (+ t (+ 1 (abs (% d 5)))))))
             (let ((v (with-mutex (fn (c) (Pair (+ c 1) unit)) done))) x)))))
        (u (sleep 30)))
    (if (eq r y) (eq (with-mutex (fn (c) (Pair c c)) done) 0) false)))))

; ---------------------------------------------------------------- first-of

; first-of itself: (Some v) for the first thunk of ts to finish, the rest cancelled; Nil gives
; None. One race between the head and the race of the tail, nested down the list. first-of
; only calls it, so its logic is mutated through first-of-shortest-wins (the std gate's
; LAW_TARGETS): inside first-of's spec the thunks are pure, so which one wins is the
; scheduler's choice there, and a mutant that always took the head would pass.
; total: one race per thunk after the first, each on a strictly shorter list.
; Annotated with its type plus the div the claim removes (plan A26). The left thunk is
; annotated too: inferred, its row would be exactly e (it only calls t), and race needs both
; thunks at one row, which the recursive right one exceeds.
(def internal.race-all : (forall (a e) (-> (List (-> Unit (! e a))) (! [exn async div | e] (Option a))))
  (fn (ts) (match ts
    ((Nil) (None))
    ((Cons t (Nil)) (Some (t)))
    ((Cons t r) (match (race (the (-> Unit (! [exn async div | e] a)) (fn () (t)))
                             (fn () (internal.race-all r)))
      ((Left x) (Some x))
      ((Right y) y))))))
(assume-total internal.race-all)

(spec first-of : (forall (a e) (-> (List (-> Unit (! e a))) (! [exn async | e] (Option a))))
  (prop nil (fn () (eq (first-of (the (List (-> Unit Int)) (Nil))) (None))))
  (prop one (fn (x) (eq (first-of (Cons (fn () x) (Nil))) (Some x))))
  (prop some-value (fn (x xs) (match (first-of (map (fn (y) (fn () y)) (Cons x xs)))
    ((Some y) (any (fn (z) (eq z y)) (Cons x xs)))
    ((None) false))))
  (prop example (fn () (eq (first-of (Cons (fn () 4) (Nil))) (Some 4)))))
(def first-of : (forall (a e) (-> (List (-> Unit (! e a))) (! [exn async | e] (Option a)))) (fn (ts) (internal.race-all ts)))

; How long the shortest-wins law makes the thunk for (Pair i y) of k sleep: (abs y mod 50) * k
; + i, so no two of the k thunks sleep the same time.
(def internal.delay (fn (k p) (match p ((Pair i y) (+ (* (abs (% y 50)) k) i)))))
; With distinct sleeps, the shortest thunk's value comes back, as soon as it is done.
(law first-of-shortest-wins (fn (x xs) (let ((k (+ 1 (length xs))))
  (let ((ps (zip (range 0 k) (Cons x xs))))
    (match (sort-by (internal.delay k) ps)
      ((Cons (Pair i y) _)
        (eq (internal.timed (fn () (first-of (map (fn (p) (match p ((Pair _ z)
                (fn () (internal.after (internal.delay k p) z))))) ps))))
            (Pair (internal.delay k (Pair i y)) (Some y))))
      ((Nil) false))))))
; The losers are cancelled: none of them gets past its sleep, even given the time.
(law first-of-cancels-the-rest (fn (x xs) (let ((done (mutex 0)))
  (let ((ts (map (fn (y) (fn () (let ((u (sleep (+ 2 (abs (% y 5))))))
                     (let ((v (with-mutex (fn (c) (Pair (+ c 1) unit)) done))) y))))
                 xs)))
    (let ((r (first-of (Cons (fn () (internal.after 1 x)) ts))) (u (sleep 20)))
      (if (eq r (Some x)) (eq (with-mutex (fn (c) (Pair c c)) done) 0) false))))))
