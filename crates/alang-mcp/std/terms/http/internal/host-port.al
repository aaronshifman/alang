(namespace http.internal)
(def host-port (fn (h p) (let ((t (if (is-some (string-find ":" h)) (string-append "[" (string-append h "]")) h))) (if (eq p 80) t (string-append t (string-append ":" (from-int p)))))))
