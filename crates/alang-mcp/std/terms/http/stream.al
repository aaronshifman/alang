(namespace http)
(def stream : (forall (e)
                (-> Int
                  String
                  (-> Unit (! [div exn | e] (Option Bytes)))
                  (! [] (ServerResponse e))))
  (fn (code ctype producer)
    (SrvResponse code
      (Cons (Pair "Content-Type" ctype) (Nil))
      (BodyChunks producer))))
