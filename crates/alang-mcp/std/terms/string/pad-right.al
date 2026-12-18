(namespace string)
(def pad-right : (-> Int Char String (! [exn] String))
  (fn (width c s)
    (string-append s
      (from-chars (map (fn (_) c) (range (length (chars s)) width))))))
