(namespace json.internal)
(def negated : (-> Bytes Int Int Int (! [exn div] (Option Int))) (fn (b end i acc) (if (< i end) (if (< acc -461168601842738790) (None) (let ((t (* acc 10)) (d (- (bytes-get i b) 48))) (if (< t (+ -4611686018427387904 d)) (None) (negated b end (+ i 1) (- t d))))) (Some acc))))
