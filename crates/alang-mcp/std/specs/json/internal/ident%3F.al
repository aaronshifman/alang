(namespace json.internal)
(spec ident? : (-> String (! [exn] Bool))
  (prop digits-after
    (fn (k)
      (let ((d (int->char (+ 48 (% (bit-and k 15) 10)))))
        (if (ident? (string-append "a" (char->string d)))
          (not (ident? (char->string d)))
          false))))
  (prop examples
    (fn ()
      (eq
        (map ident?
          (Cons ""
            (Cons "a"
              (Cons "Z_9$"
                (Cons "$"
                  (Cons "_1"
                    (Cons "1a"
                      (Cons "a.b"
                        (Cons "a b"
                          (Cons "aé"
                            (Cons "a-b"
                              (Cons "a/"
                                (Cons "a:" (Cons "a09" (Nil)))))))))))))))
        (Cons false
          (Cons true
            (Cons true
              (Cons true
                (Cons true
                  (Cons false
                    (Cons false
                      (Cons false
                        (Cons false
                          (Cons false
                            (Cons false
                              (Cons false (Cons true (Nil))))))))))))))))))
