(namespace string)
(def ends-with : (-> String String (! [exn] Bool))
  (fn (suffix s) (prefix? (reverse (chars suffix)) (reverse (chars s)))))
