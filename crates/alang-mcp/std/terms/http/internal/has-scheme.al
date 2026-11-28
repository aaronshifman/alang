(namespace http.internal)
(def has-scheme (fn (r) (match (string-find r ":") ((None) false) ((Some i) (match (chars (substring r 0 i)) ((Cons c cs) (if (is-alpha c) (all (fn (d) (if (is-alpha d) true (if (is-digit d) true (if (eq d #\+) true (if (eq d #\-) true (eq d #\.)))))) cs) false)) ((Nil) false))))))
