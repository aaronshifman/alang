(namespace regex.internal)
(def gen-scalar : (-> Int (! [exn] Int)) (fn (c) (let ((b (bit-and c 3)) (v (if (eq b 0) (abs (% c 128)) (if (eq b 1) (+ 128 (abs (% c 1920))) (if (eq b 2) (+ 2048 (abs (% c 63488))) (+ 65536 (abs (% c 1048576)))))))) (if (if (>= v 55296) (<= v 57343) false) 97 v))))
