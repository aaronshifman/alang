(namespace http.internal)
(def eof : (-> HttpParser HttpStep)
  (fn (p)
    (match p
      ((HttpParser _ _ _ buf ph)
        (match ph
          ((Body meta (UntilClose) st _)
            (HttpDone (finish meta (stack-bytes st)) buf))
          (_ (HttpBad "connection closed early")))))))
