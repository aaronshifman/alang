(namespace regex.internal)
(def loops-in? : (-> (List Ast) (! [] Bool))
  (fn (xs)
    (match xs ((Nil) false) ((Cons x r) (if (loops? x) true (loops-in? r))))))
