; Typed quotation, splicing inside quotes, and build-time top-level splices.
;=> two : (Code Int)
(def two (quote (+ 1 1)))
;=> plus : (-> (Code Int) (Code Int) (Code Int))
(def plus (fn (a b) (quote (+ (splice a) (splice b)))))
;=> four : Int
(def four (splice (plus two two)))
;=> ident : (forall (a) (Code (-> a a)))
(def ident (quote (fn (x) x)))
