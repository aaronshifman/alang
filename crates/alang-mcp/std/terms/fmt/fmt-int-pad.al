(namespace fmt)
(def fmt-int-pad : (-> Int Int (! [exn] String)) (fn (width n) (if (< n 0) (string-append "-" (pad-left (- width 1) #\0 (magnitude n))) (pad-left width #\0 (show n)))))
