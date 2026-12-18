(namespace string)
(def starts-with : (-> String String (! [exn] Bool))
  (fn (prefix s) (prefix? (chars prefix) (chars s))))
