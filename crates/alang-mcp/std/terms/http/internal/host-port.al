(namespace http.internal)
(def host-port : (-> String Int Int (! [exn] String))
  (fn (h p d)
    (let ((t
            (if (is-some (string-find ":" h))
              (string-append "[" (string-append h "]"))
              h)))
      (if (eq p d) t (string-append t (string-append ":" (from-int p)))))))
