; Literals, curried application, partial application, zero-argument functions, let-polymorphism.
;=> answer : Int
(def answer (+ 40 2))
;=> half : Float
(def half (/. 1.0 2.0))
;=> greet : (-> String String)
(def greet (fn (name) (string-append "hello " name)))
;=> twice : (forall (a e) (-> (-> a (! e a)) a (! e a)))
(def twice (fn (f x) (f (f x))))
;=> inc : (-> Int Int)
(def inc (+ 1))
;=> four : Int
(def four (twice inc 2))
;=> thunk : (-> Unit Int)
(def thunk (fn () 7))
;=> seven : Int
(def seven (thunk))
;=> choose : (forall (a) (-> Bool a a a))
(def choose (fn (b x y) (if b x y)))
;=> poly : Bool
(def poly (let ((id (fn (x) x))) (if (id true) (eq (id 1) 1) false)))
