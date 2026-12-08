(namespace regex.internal)
(def gen-scalar : (-> Int (! [exn] Int)) (fn (c) (let ((v (abs (% c (if (eq (bit-and c 3) 0) 128 (if (eq (bit-and c 3) 1) 2048 (if (eq (bit-and c 3) 2) 65536 1114112))))))) (if (if (>= v 55296) (<= v 57343) false) 97 v))))
