; Effect and row-parameter declaration errors (V7).
; An effect needs an operation.
;!! type.handler_ops Empty
(effect Empty)
; An effect may not reach itself, here through a data type.
;!! type.recursive_effect R
(effect R (r-op : (-> D Int)))
(data D (MkD (-> Int (! [R] Int))))
; A written row in an operation's type is misplaced.
;!! type.misplaced_effect E/op[0]/sig/arg[0]/result
(effect E (e-op : (-> (-> Int (! [io] Int)) Int)))
; A type variable that is not an effect parameter.
;!! type.unbound_type_var U/op[0]/sig/arg[0]
(effect U (u-op : (-> a Int)))
; A parameter used both as a type and as a row.
;!! type.kind_mismatch Bad/ctor[0]/field[1]/result/row
(data (Bad e) (B e (-> Int (! e Int))))
; GADT constructors cannot use row parameters.
;!! type.kind_mismatch G/ctor[0]
(data (G e) (Mk : (-> (-> Int (! e Int)) (G e))))
