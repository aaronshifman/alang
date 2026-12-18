(namespace http.internal)
(def dir-of
  (fn (ps)
    (string-append "/"
      (join ""
        (map (fn (s) (string-append (as-seg s) "/"))
          (take (- (length ps) 1) ps))))))
