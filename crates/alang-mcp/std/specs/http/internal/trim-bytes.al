(namespace http.internal)
(spec trim-bytes : (-> Int Int Bytes (! [exn] Bytes))
  (prop examples
    (fn ()
      (all
        (fn (p)
          (match p
            ((Pair s r)
              (let ((b (string->bytes s)))
                (eq (trim-bytes 0 (bytes-length b) b) (string->bytes r))))))
        (Cons (Pair "" "")
          (Cons (Pair " \t a b \t " "a b") (Cons (Pair "\t" "") (Nil)))))))
  (prop model
    (fn (ns k m)
      (let ((b (ows-sample ns)))
        (let ((i (below k (+ 1 (bytes-length b)))))
          (let ((e (+ i (below m (+ 1 (- (bytes-length b) i))))))
            (eq (trim-bytes i e b)
              (string->bytes (trim-ows (decode (bytes-slice i e b)))))))))))
