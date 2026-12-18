(namespace http.internal)
(def add
  (fn (w)
    (fn (h)
      (fn (req) (with-header (string-append "x-" (word w)) "1" (h req))))))
