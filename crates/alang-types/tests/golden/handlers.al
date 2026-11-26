; Effect handlers (V7): declarations, operations as values, and `handle`.
(data (List a) (Nil) (Cons a (List a)))

; State. A clause that returns a function shares the handle's row with the
; resumption (H20), so the state threader is polymorphic in it.
(effect (State s) (get : (-> s)) (put : (-> s Unit)))
;=> incr : (-> Unit (! [(State Int)] Unit))
(def incr (fn () (put (+ (get) 1))))
;=> run-state : (forall (a b e) (-> a (-> Unit (! [(State a) | e] b)) (! e a)))
(def run-state
  (fn (s0 thunk)
    ((handle (thunk)
       (get (k) (fn (s) ((k s) s)))
       (put (v k) (fn (s) ((k unit) v)))
       (return (x) (fn (s) s)))
     s0)))
;=> final-state : Int
(def final-state (run-state 1 (fn () (let ((u (incr))) (incr)))))

; Reader. Handling removes the label, so a handled CAF is fine.
(effect (Reader r) (ask : (-> r)))
;=> with-reader : (forall (a b e) (-> a (-> Unit (! [(Reader a) | e] b)) (! e b)))
(def with-reader (fn (r thunk) (handle (thunk) (ask (k) (k r)))))
;=> answer : Int
(def answer (with-reader 41 (fn () (+ (ask) 1))))
; Other effects flow out of the body.
;=> loud-reader : (forall (a) (-> a (! [io exn] Unit))) first-order(a)
(def loud-reader (fn (n) (handle (println (show (ask))) (ask (k) (k n)))))

; Exceptions as effects: the handler discards the resumption.
(effect (Fail e) (fail : (-> e Unit)))
;=> attempt : (forall (a b e) (-> (-> Unit (! [(Fail a) | e] b)) (! e (Option b))))
(def attempt (fn (thunk) (handle (thunk) (fail (e k) (None)) (return (x) (Some x)))))
;=> checked-div : (-> Int Int (! [exn (Fail String)] Int))
(def checked-div (fn (a b) (if (eq b 0) (let ((u (fail "division by zero"))) 0) (/ a b))))
;=> safe : (Option Int)
(def safe (attempt (fn () (checked-div 10 0))))

; Generators: each yield conses onto what the rest of the generator collects.
; The operation is `emit`: `yield` is the concurrency builtin, and an operation
; may not take a builtin's name (resolve.builtin_name).
(effect (Yield a) (emit : (-> a Unit)))
;=> collect : (forall (a b e) (-> (-> Unit (! [(Yield a) | e] b)) (! e (List a))))
(def collect (fn (thunk) (handle (thunk) (emit (x k) (Cons x (k unit))) (return (u) (Nil)))))
;=> count-down : (-> Int (! [div (Yield Int)] Unit))
(def count-down (fn (n) (if (eq n 0) unit (let ((u (emit n))) (count-down (- n 1))))))
;=> three : (List Int)
(def three (collect (fn () (count-down 3))))

; Nested handlers of one effect: the inner clause forwards to the outer
; handler, and both have the same argument (U3).
;=> nested : (-> Unit Int)
(def nested
  (fn ()
    (handle
      (handle (+ (ask) 1) (ask (k) (k (+ (ask) 10))))
      (ask (k) (k 2)))))

; A record of handlers: `Handler e` carries a row parameter.
(effect Tick (tick : (-> Int)))
(data (Handler e) (H (-> Int (! e Int))))
;=> mk : (forall (e) (-> Unit (Handler [Tick | e])))
(def mk (fn () (H (fn (x) (+ x (tick))))))
;=> call : (forall (e) (-> (Handler e) Int (! e Int)))
(def call (fn (h n) (match h ((H f) (f n)))))
;=> closed : (Handler [Tick])
(def closed : (Handler [Tick]) (H (fn (x) (tick))))
;=> pure-h : (Handler [])
(def pure-h : (Handler []) (H (fn (x) x)))
;=> ran : Int
(def ran (handle (call (mk) 1) (tick (k) (k 5))))

; Operations are first-class values.
;=> the-put : (forall (a) (-> a (! [(State a)] Unit)))
(def the-put put)
;=> the-ask : (forall (a) (-> Unit (! [(Reader a)] a)))
(def the-ask ask)
