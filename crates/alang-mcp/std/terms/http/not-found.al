(namespace http)
(def not-found : (forall (e) (ServerResponse e))
  (SrvResponse 404
    (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Nil))
    (BodyFull #x"4e6f7420466f756e64")))
