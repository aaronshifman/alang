(namespace float)
(spec float-epsilon : Float
  (prop gap
    (fn ()
      (if (not (eq (+. 1.0 float-epsilon) 1.0))
        (eq (+. 1.0 (/. float-epsilon 2.0)) 1.0)
        false)))
  (prop value (fn () (eq float-epsilon 2.220446049250313e-16))))
