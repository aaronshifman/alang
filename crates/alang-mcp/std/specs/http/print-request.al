(namespace http)
(spec print-request : (-> Request (! [exn] Bytes))
  (prop body-last
    (fn (sec m n ps q hs b)
      (let ((x
              (print-request (HttpRequest "PATCH" (as-url sec m n ps q) hs b))))
        (let ((k (bytes-length x)) (j (bytes-length b)))
          (if (>= k j) (eq (bytes-slice (- k j) k x) b) false)))))
  (prop examples
    (fn ()
      (all
        (fn (p) (match p ((Pair r t) (eq (print-request r) (string->bytes t)))))
        (request-examples)))))
