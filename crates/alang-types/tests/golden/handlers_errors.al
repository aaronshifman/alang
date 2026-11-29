; Handler errors (V7). One error per failing definition.
(effect (State s) (get : (-> s)) (put : (-> s Unit)))
(effect Ask (ask : (-> Int)))
(data (Handler e) (H (-> Int (! e Int))))
(data (Box a) (B a))

; type.handler_ops: a missing operation is reported at the `handle`.
;!! type.handler_ops missing/body/fn-body
(def missing (fn () (handle 1 (get (k) (k 1)))))
; A duplicate operation is reported at the second clause.
;!! type.handler_ops duplicate/body/fn-body/clause[1]
(def duplicate (fn () (handle 1 (get (k) (k 1)) (get (k) (k 1)) (put (v k) (k unit)))))
; An operation of another effect is reported at the first foreign clause.
;!! type.handler_ops foreign/body/fn-body/clause[2]
(def foreign (fn () (handle 1 (get (k) (k 1)) (put (v k) (k unit)) (ask (k) (k 1)))))
; The wrong number of arguments is reported at the clause.
;!! type.handler_ops arity/body/fn-body/clause[0]
(def arity (fn () (handle 1 (get (x k) (k 1)) (put (v k) (k unit)))))
; A handler with no operation clause.
;!! type.handler_ops none/body/fn-body
(def none (fn () (handle 1 (return (x) x))))
; An unknown operation.
;!! resolve.unknown_var unknown-op/body/fn-body/clause[1]
(def unknown-op (fn () (handle 1 (get (k) (k 1)) (putt (v k) (k unit)))))

; type.unhandled_effect: a task thunk may not perform a user effect.
;!! type.unhandled_effect spawned/body/fn-body/arg[0]/fn-body/arg[0]/arg[0]/fn-body
(def spawned (fn () (scope (fn (s) (await (spawn (fn () (ask)) s))))))
;!! type.unhandled_effect timed/body/fn-body/arg[1]/fn-body
(def timed (fn () (timeout 10 (fn () (ask)))))
;!! type.unhandled_effect raced/body/fn-body/arg[0]/fn-body
(def raced (fn () (race (fn () (ask)) (fn () 1))))
; Through a wrapper that passes its thunk on to spawn.
(def go (fn (s f) (spawn f s)))
;!! type.unhandled_effect wrapped/body/fn-body/arg[0]/fn-body/arg[0]/arg[1]/fn-body
(def wrapped (fn () (scope (fn (s) (await (go s (fn () (ask))))))))
; Neither may a CAF.
;!! type.unhandled_effect caf/body
(def caf (ask))

; type.effect_mismatch: a user effect in a row-less field (hint: add a row parameter).
(data Cb (Cb (-> Int Int)))
;!! type.effect_mismatch cb/body/arg[0]/fn-body
(def cb (Cb (fn (x) (ask))))
; Nested handlers of one effect need equal arguments (U3). The rows merge, which
; unifies the arguments, so the outer `get` clause resumes with the wrong type.
;!! type.mismatch clash/body/fn-body/clause[0]/clause-body/arg[0]
(def clash (fn () (handle (handle (put true) (get (k) (k true)) (put (v k) (k unit))) (get (k) (k 1)) (put (v k) (k unit)))))

; type.kind_mismatch for row parameters.
;!! type.kind_mismatch at-row/type/arg[0]
(def at-row : (Handler Int) (H (fn (x) x)))
;!! type.kind_mismatch at-type/type/arg[0]
(def at-type : (Box []) (B 1))
;!! type.kind_mismatch both/type/result/row
(def both : (-> Unit (! [State] Int)) (fn () 1))

; A row names an effect that does not exist.
;!! type.unknown_effect unknown-eff/type/result/row
(def unknown-eff : (-> Unit (! [Nope] Int)) (fn () 1))
