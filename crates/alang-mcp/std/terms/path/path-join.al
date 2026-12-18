(namespace path)
(def path-join : (-> String String (! [exn] String))
  (fn (a b)
    (if (starts-with "/" b)
      b
      (if (eq a "")
        b
        (if (eq b "")
          a
          (if (ends-with "/" a)
            (string-append a b)
            (string-append a (string-append "/" b))))))))
