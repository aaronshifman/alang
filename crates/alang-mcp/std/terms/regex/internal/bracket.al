(namespace regex.internal)
(def bracket : (-> Bool (List (Pair Int Int)) (! [exn] String))
  (fn (neg rs)
    (string-append (if neg "[^" "[")
      (string-append
        (join ""
          (map
            (fn (p)
              (match p
                ((Pair a b)
                  (string-append (class-char a)
                    (if (eq a b) "" (string-append "-" (class-char b)))))))
            rs))
        "]"))))
