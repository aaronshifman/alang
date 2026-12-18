(namespace list.internal)
(def chunk-sizes-ok
  (fn (w cs)
    (match cs
      ((Nil) true)
      ((Cons c r)
        (match r
          ((Nil) (let ((n (length c))) (if (<= 1 n) (<= n w) false)))
          ((Cons _ _) (if (eq (length c) w) (chunk-sizes-ok w r) false)))))))
