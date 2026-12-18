(namespace regex.internal)
(spec nullable? : (-> Ast (! [] Bool))
  (prop examples
    (fn ()
      (let ((a (lit false 97)))
        (eq
          (map nullable?
            (Cons (AEmpty)
              (Cons a
                (Cons (AAssert 0)
                  (Cons (ACat (Cons (AAssert 1) (Cons (AEmpty) (Nil))))
                    (Cons (ACat (Cons (AEmpty) (Cons a (Nil))))
                      (Cons (AAlt (Cons a (Cons (AEmpty) (Nil))))
                        (Cons (AAlt (Cons a (Cons a (Nil))))
                          (Cons (ARep 0 3 true a)
                            (Cons (ARep 1 -1 true a)
                              (Cons (ARep 2 -1 true (AAssert 2))
                                (Cons (AGroup 1 a)
                                  (Cons (AGroup 1 (AEmpty)) (Nil))))))))))))))
          (Cons true
            (Cons false
              (Cons true
                (Cons true
                  (Cons false
                    (Cons true
                      (Cons false
                        (Cons true
                          (Cons false
                            (Cons true
                              (Cons false (Cons true (Nil))))))))))))))))))
