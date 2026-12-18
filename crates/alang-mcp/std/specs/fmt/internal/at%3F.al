(namespace fmt.internal)
(spec at? : (-> Int Int Bytes Int (! [exn] Bool))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (at? 1 125 (string->bytes "{}") 2)
          (Cons (not (at? 0 125 (string->bytes "{}") 2))
            (Cons (not (at? 2 125 (string->bytes "{}") 2))
              (Cons (not (at? 0 123 (string->bytes "") 0)) (Nil))))))))
  (prop inside
    (fn (s i)
      (let ((b (string->bytes s)) (n (string-length s)))
        (if (> n 0)
          (let ((k (abs (% i n)))) (at? k (bytes-get k b) b n))
          true))))
  (prop past
    (fn (s c k)
      (let ((n (string-length s)))
        (not (at? (+ n (abs (% k 4))) c (string->bytes s) n))))))
