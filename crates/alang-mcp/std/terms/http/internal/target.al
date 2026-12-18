(namespace http.internal)
(def target : (-> String String String)
  (fn (path q) (if (eq q "") path (string-append path (string-append "?" q)))))
