(namespace json)
(def json-float : (-> Json (! [] (Option Float)))
  (fn (j)
    (match j
      ((JFloat x) (Some x))
      ((JInt k) (Some (int->float k)))
      (_ (None)))))
