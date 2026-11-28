(namespace http.internal)
(def finish (fn (meta st last) (match meta ((HttpResponse s r hs _) (HttpResponse s r hs (bytes-append (stack-bytes st) last))))))
