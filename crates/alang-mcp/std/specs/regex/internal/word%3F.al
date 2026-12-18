(namespace regex.internal)
(spec word? : (-> Int (! [] Bool))
  (prop examples
    (fn ()
      (eq
        (map word?
          (Cons -1
            (Cons 0
              (Cons 47
                (Cons 48
                  (Cons 57
                    (Cons 58
                      (Cons 64
                        (Cons 65
                          (Cons 90
                            (Cons 91
                              (Cons 94
                                (Cons 95
                                  (Cons 96
                                    (Cons 97
                                      (Cons 122
                                        (Cons 123
                                          (Cons 233 (Nil)))))))))))))))))))
        (Cons false
          (Cons false
            (Cons false
              (Cons true
                (Cons true
                  (Cons false
                    (Cons false
                      (Cons true
                        (Cons true
                          (Cons false
                            (Cons false
                              (Cons true
                                (Cons false
                                  (Cons true
                                    (Cons true
                                      (Cons false
                                        (Cons false (Nil))))))))))))))))))))))
