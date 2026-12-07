(namespace fmt.internal)
(def scale : (-> Int (List Int) (! [] (List Int))) (fn (s ds) (if (>= s 0) (append ds (map (fn (_) 0) (range 0 s))) (let ((keep (+ (length ds) s))) (let ((kept (take keep ds))) (match (nth keep ds) ((Some d) (if (>= d 5) (incr kept) kept)) ((None) kept)))))))
