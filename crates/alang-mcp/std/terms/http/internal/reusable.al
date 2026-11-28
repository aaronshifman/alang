(namespace http.internal)
(def reusable (fn (r rest) (match r ((HttpResponse code _ hs _) (if (> (bytes-length rest) 0) false (if (eq code 101) false (if (any (fn (f) (eq (lower f) "close")) (fields hs "connection")) false (not (if (is-some (header-get hs "transfer-encoding")) (is-some (header-get hs "content-length")) false)))))))))
