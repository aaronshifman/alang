(namespace http.internal)
(def slow (fn (req) (let ((u (sleep 50))) (ok "late"))))
