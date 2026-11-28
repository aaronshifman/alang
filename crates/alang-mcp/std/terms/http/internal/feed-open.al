(namespace http.internal)
(def feed-open (fn (pr p chunks) (fold (fn (s c) (match s ((HttpNeedMore q) (pr q c)) ((HttpDone r rest) (HttpDone r (bytes-append rest c))) (_ s))) (HttpNeedMore p) chunks)))
