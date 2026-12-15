(namespace internal)
(def two : (-> Int String) (fn (r) (if (< r 10) (string-append "0" (show r)) (show r))))
