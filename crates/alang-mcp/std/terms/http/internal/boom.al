(namespace http.internal)
(def boom (fn (req) (let ((u (panic "boom"))) (text 200 "unreachable"))))
