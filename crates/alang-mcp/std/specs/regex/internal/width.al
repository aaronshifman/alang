(namespace regex.internal)
(spec width : (-> Int (! [] Int))
  (prop examples
    (fn ()
      (eq
        (map width
          (Cons 0
            (Cons 127
              (Cons 128
                (Cons 2047
                  (Cons 2048
                    (Cons 65535 (Cons 65536 (Cons 1114111 (Nil))))))))))
        (Cons 1
          (Cons 1
            (Cons 2 (Cons 2 (Cons 3 (Cons 3 (Cons 4 (Cons 4 (Nil))))))))))))
  (prop utf8
    (fn (c)
      (let ((v (gen-scalar c))) (eq (width v) (string-length (text-of v)))))))
