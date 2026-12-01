(namespace http.internal)
(def client-reads (fn (method out) (let ((done (fn (s) (match s ((HttpDone (HttpResponse c _ _ b) rest) (if (eq (bytes-length rest) 0) (Some (Pair c b)) (None))) (_ (None)))))) (match (parse-response out (response-parser method 1000000)) ((HttpNeedMore q) (done (parse-response #x"" q))) (s (done s))))))
