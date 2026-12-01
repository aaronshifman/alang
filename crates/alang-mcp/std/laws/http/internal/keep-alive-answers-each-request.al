(namespace http.internal)
(law keep-alive-answers-each-request (fn (w v) (let ((a (word w)) (b (word v))) (eq (run-mem (two-requests a b) echo) (bytes-append (expect-text 200 (string-append "/" a) false) (expect-text 200 (string-append "/" b) false))))))
