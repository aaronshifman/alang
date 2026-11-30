(namespace http.internal)
(def method-of (fn (n) (unwrap-or "GET" (nth (below n 7) methods))))
