(namespace fmt.internal)
(spec radix : (-> Int Int Int (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (radix 4 16 255) "ff")
          (Cons (eq (radix 4 16 0) "0")
            (Cons (eq (radix 4 16 -1) "7fffffffffffffff")
              (Cons (eq (radix 1 63 -1) (repeat 63 "1"))
                (Cons (eq (radix 4 16 -4611686018427387904) "4000000000000000")
                  (Cons (eq (radix 3 21 8) "10") (Nil))))))))))
  (prop no-leading-zero
    (fn (hex u)
      (let ((s (if hex (radix 4 16 u) (radix 1 63 u))))
        (if (eq s "0") (eq u 0) (not (starts-with "0" s))))))
  (prop value
    (fn (hex u)
      (let ((s (if hex (radix 4 16 u) (radix 1 63 u))))
        (eq (digits-value (if hex 16 2) s) u)))))
