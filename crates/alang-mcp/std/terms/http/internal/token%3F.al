(namespace http.internal)
(def token? (fn (s) (if (eq s "") false (all tchar? (chars s)))))
