(namespace http.internal)
(def merge (fn (base r) (let ((segs (split "/" base))) (string-append (join "/" (take segs (- (length segs) 1))) (string-append "/" r)))))
