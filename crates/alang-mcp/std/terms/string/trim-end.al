(namespace string)
(def trim-end : (-> String (! [exn] String))
  (fn (s) (from-chars (reverse (drop-spaces (reverse (chars s)))))))
