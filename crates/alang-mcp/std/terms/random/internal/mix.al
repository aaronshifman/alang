(namespace random.internal)
(def mix : (-> Int (! [exn] Int)) (fn (z0) (let ((z1 (* (bit-xor z0 (shift-right-logical 30 z0)) m1))) (let ((z2 (* (bit-xor z1 (shift-right-logical 27 z1)) m2))) (bit-xor z2 (shift-right-logical 31 z2))))))
