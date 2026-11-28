(namespace http.internal)
(def eof (fn (p) (match p ((HttpParser _ _ _ buf ph) (match ph ((Body meta (UntilClose) st _) (HttpDone (finish meta st #x"") buf)) (_ (HttpBad "connection closed early")))))))
