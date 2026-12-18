(namespace string)
(def trim-start : (-> String (! [exn] String))
  (fn (s) (from-chars (drop-spaces (chars s)))))
