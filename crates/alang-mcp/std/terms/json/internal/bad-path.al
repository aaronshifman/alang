(namespace json.internal)
(def bad-path : (-> Json (! [exn] (Option (List String))))
  (fn (j)
    (match j
      ((JFloat x) (if (is-finite x) (None) (Some (Nil))))
      ((JArr xs) (bad-arr xs 0))
      ((JObj kvs) (bad-obj kvs))
      (_ (None)))))
