(namespace fmt)
(def fmt-pad-right : (-> Int String (! [exn] String))
  (fn (width s) (pad-right width #\space s)))
