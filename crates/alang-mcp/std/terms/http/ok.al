(namespace http)
(def ok : (forall (e) (-> String (! [] (ServerResponse e))))
  (fn (s) (text 200 s)))
