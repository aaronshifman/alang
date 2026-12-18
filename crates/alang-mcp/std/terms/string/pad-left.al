(namespace string)
(def pad-left : (-> Int Char String (! [exn] String))
  (fn (width c s)
    (string-append
      (from-chars (map (fn (_) c) (range (length (chars s)) width)))
      s)))
