(namespace http)
(def parse-response (fn (chunk p) (if (eq (bytes-length chunk) 0) (eof p) (match p ((HttpParser hd mx lim buf ph) (run (HttpParser hd mx lim (bytes-append buf chunk) ph)))))))
