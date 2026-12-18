(namespace http)
(spec limit-body : (forall (e)
                     (-> Int
                       (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                       (! []
                         (-> ServerRequest
                           (! [div exn | e] (ServerResponse e))))))
  (prop examples
    (fn ()
      (let ((call
              (fn (k body)
                (resp-status
                  ((limit-body k body-length)
                    (make-request "POST" "/" (Nil) body))))))
        (all (fn (x) x)
          (Cons (eq (call 0 #x"") 200)
            (Cons (eq (call 0 #x"61") 413)
              (Cons (eq (call 2 #x"6162") 200)
                (Cons (eq (call 2 #x"616263") 413)
                  (Cons (eq (call -1 #x"") 200)
                    (Cons (eq (call -1 #x"61") 413) (Nil)))))))))))
  (prop sizes
    (fn (b)
      (let ((n (bytes-length b))
            (call
              (fn (k body)
                (seen (limit-body k body-length)
                  (make-request "POST" "/" (Nil) body)))))
        (if (eq (call n b) (seen body-length (make-request "POST" "/" (Nil) b)))
          (eq (call n (bytes-append b #x"00"))
            (Pair 413
              (Pair (text-type "text/plain")
                (string->bytes "Content Too Large"))))
          false)))))
