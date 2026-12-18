(namespace json.internal)
(spec ws : (-> Bytes Int (! [exn] Int))
  (prop run
    (fn ()
      (eq
        (ws
          (string->bytes
            (from-codes
              (Cons 120
                (Cons 32
                  (Cons 9
                    (Cons 10 (Cons 13 (Cons 32 (Cons 120 (Cons 0 (Nil)))))))))))
          1)
        6)))
  (prop skips
    (fn ()
      (eq
        (filter
          (fn (c)
            (eq (ws (string->bytes (from-codes (Cons c (Cons 0 (Nil))))) 0) 1))
          (range 0 128))
        (Cons 9 (Cons 10 (Cons 13 (Cons 32 (Nil)))))))))
