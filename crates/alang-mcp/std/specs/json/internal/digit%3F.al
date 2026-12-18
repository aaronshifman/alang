(namespace json.internal)
(spec digit? : (-> Int (! [] Bool))
  (prop digits (fn () (eq (filter digit? (range -1 256)) (range 48 58)))))
