(namespace fmt.internal)
(def digits-value : (-> Int String (! [exn] Int))
  (fn (base s)
    (fold
      (fn (acc c)
        (+ (* acc base)
          (match (string-find (char->string c) hex-chars)
            ((Some i) i)
            ((None) 99))))
      0
      (chars s))))
