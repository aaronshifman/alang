(namespace float)
(spec float-pi : Float (prop sin (fn () (<. (fabs (sin float-pi)) 1.0e-15))) (prop value (fn () (eq float-pi 3.141592653589793))))
