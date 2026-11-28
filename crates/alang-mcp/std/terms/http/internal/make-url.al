(namespace http.internal)
(def make-url (fn (h p path q) (let ((ok (fn (t) (all target-char? (chars t))))) (if (ok path) (if (ok q) (Ok (HttpUrl h p path q)) (Err (BadUrl))) (Err (BadUrl))))))
