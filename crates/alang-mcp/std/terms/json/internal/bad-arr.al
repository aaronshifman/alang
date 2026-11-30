(namespace json.internal)
(def bad-arr : (-> (List Json) Int (! [exn] (Option (List String)))) (fn (xs i) (match xs ((Nil) (None)) ((Cons x r) (match (bad-path x) ((Some p) (Some (Cons (string-append "[" (string-append (show i) "]")) p))) ((None) (bad-arr r (+ i 1))))))))
