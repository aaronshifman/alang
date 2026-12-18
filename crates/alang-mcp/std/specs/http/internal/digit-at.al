(namespace http.internal)
(spec digit-at : (-> Bytes Int (! [exn] (Option Int)))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair i r) (eq (digit-at #x"2f3035393a" i) r))))
        (Cons (Pair 0 (None))
          (Cons (Pair 1 (Some 0))
            (Cons (Pair 2 (Some 5))
              (Cons (Pair 3 (Some 9)) (Cons (Pair 4 (None)) (Nil))))))))))
