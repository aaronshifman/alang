(namespace http.internal)
(def scheme-text? : (-> String (! [exn] Bool))
  (fn (s)
    (match (chars s)
      ((Cons c cs)
        (if (is-alpha c)
          (all
            (fn (d)
              (if (is-alpha d)
                true
                (if (is-digit d)
                  true
                  (if (eq d #\+) true (if (eq d #\-) true (eq d #\.))))))
            cs)
          false))
      ((Nil) false))))
