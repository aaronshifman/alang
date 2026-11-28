(namespace http.internal)
(def make-url (fn (h p path q) (let ((ok (fn (t) (all (fn (c) (let ((k (char->int c))) (if (<= k 32) false (not (eq k 127))))) (chars t))))) (if (ok path) (if (ok q) (Ok (HttpUrl h p path q)) (Err (BadUrl))) (Err (BadUrl))))))
