(namespace json)
(spec json-float : (-> Json (! [] (Option Float)))
  (prop float (fn (x) (eq (json-float (JFloat x)) (Some x))))
  (prop int (fn (k) (eq (json-float (JInt k)) (Some (int->float k)))))
  (prop other
    (fn (j)
      (match j
        ((JFloat _) true)
        ((JInt _) true)
        (_ (eq (json-float j) (None)))))))
