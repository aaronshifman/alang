(namespace json.internal)
(def non-finite : (-> Int (! [] Float))
  (fn (k) (match (bit-and k 3) (0 #nan) (1 #inf) (_ #-inf))))
