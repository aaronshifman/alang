(namespace json.internal)
(def u-escaped : (-> String (! [exn] String))
  (fn (s)
    (let ((u4
            (fn (u)
              (string-append "\\u"
                (join ""
                  (map
                    (fn (k)
                      (let ((d (bit-and (shift-right-logical k u) 15)))
                        (substring d (+ d 1) hex)))
                    (Cons 12 (Cons 8 (Cons 4 (Cons 0 (Nil)))))))))))
      (string-append "\""
        (string-append
          (join ""
            (map
              (fn (c)
                (let ((u (char->int c)))
                  (if (< u 65536)
                    (u4 u)
                    (let ((v (- u 65536)))
                      (string-append (u4 (+ 55296 (shift-right-logical 10 v)))
                        (u4 (+ 56320 (bit-and v 1023))))))))
              (chars s)))
          "\"")))))
