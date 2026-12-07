(namespace fmt.internal)
(def signed : (-> Int Int Int (! [exn] String)) (fn (bits count n) (if (< n 0) (string-append "-" (radix bits count (- 0 n))) (radix bits count n))))
