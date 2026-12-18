(namespace fmt)
(def fmt-pad-left : (-> Int String (! [exn] String))
  (fn (width s) (pad-left width #\space s)))
