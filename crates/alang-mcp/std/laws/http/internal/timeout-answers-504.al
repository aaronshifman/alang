(namespace http.internal)
(law timeout-answers-504
  (fn ()
    (let ((call (fn (ms) ((timeout-each ms slow) (get "/")))))
      (all (fn (x) x)
        (Cons
          (resp-is (call 10)
            504
            (text-type "text/plain")
            (string->bytes "Gateway Timeout"))
          (Cons
            (resp-is (call 100)
              200
              (text-type "text/plain")
              (string->bytes "late"))
            (Cons (eq (resp-status (call 0)) 504)
              (Cons (eq (resp-status (call -1)) 504) (Nil)))))))))
