(namespace string)
(def chars : (-> String (! [exn] (List Char))) (fn (s) (chars-from s 0)))
