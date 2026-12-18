(namespace json.internal)
(def fail : (forall (a) (-> Int String (! [] (Result a JsonError))))
  (fn (i why) (Err (JsonError i why))))
