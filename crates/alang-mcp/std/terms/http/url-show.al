(namespace http)
(def url-show (fn (u) (match u ((HttpUrl h p path q) (string-append "http://" (string-append (host-port h p) (target path q)))))))
