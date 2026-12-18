(namespace http)
(def bytes : (forall (e) (-> Int String Bytes (! [] (ServerResponse e))))
  (fn (code ctype b)
    (SrvResponse code (Cons (Pair "Content-Type" ctype) (Nil)) (BodyFull b))))
