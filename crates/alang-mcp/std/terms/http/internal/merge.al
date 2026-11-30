(namespace http.internal)
(def merge : (-> String String (! [exn] String)) (fn (base r) (let ((segs (split "/" base))) (string-append (join "/" (take (- (length segs) 1) segs)) (string-append "/" r)))))
