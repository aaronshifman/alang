(namespace json.internal)
(spec digits : (-> Bytes Int (! [exn] Int))
  (prop run
    (fn ()
      (eq
        (digits
          (string->bytes
            (from-codes
              (Cons 45 (Cons 48 (Cons 57 (Cons 53 (Cons 46 (Cons 0 (Nil)))))))))
          1)
        4)))
  (prop skips
    (fn ()
      (eq
        (filter
          (fn (c)
            (eq (digits (string->bytes (from-codes (Cons c (Cons 0 (Nil))))) 0)
              1))
          (range 0 128))
        (range 48 58)))))
