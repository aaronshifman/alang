(namespace json.internal)
(def floats : (-> Json (! [] (List Float)))
  (fn (j)
    (match j
      ((JFloat x) (Cons x (Nil)))
      ((JArr xs) (floats-of xs))
      ((JObj kvs) (floats-of-obj kvs))
      (_ (Nil)))))
