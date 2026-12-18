(namespace fmt.internal)
(def magnitude : (-> Int (! [exn] String))
  (fn (n)
    (let ((s (show n))) (if (< n 0) (substring 1 (string-length s) s) s))))
