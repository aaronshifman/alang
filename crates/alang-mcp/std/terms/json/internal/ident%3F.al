(namespace json.internal)
(def ident? : (-> String (! [exn] Bool))
  (fn (k)
    (match (chars k)
      ((Nil) false)
      ((Cons c r)
        (if (ident-start? c)
          (all
            (fn (d)
              (if (ident-start? d)
                true
                (let ((n (char->int d))) (if (<= 48 n) (<= n 57) false))))
            r)
          false)))))
