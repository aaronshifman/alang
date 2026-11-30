(namespace http.internal)
(def has-scheme (fn (r) (match (string-find ":" r) ((None) false) ((Some i) (scheme-text? (substring 0 i r))))))
