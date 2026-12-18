(namespace http.internal)
(def sample-server-response
  (fn (cuts body hs n chunked)
    (SrvResponse (sample-status n)
      (map
        (fn (p)
          (match p
            ((Pair k v)
              (Pair (string-append "X-" (as-token k))
                (string-append "<" (string-append (as-value v) ">"))))))
        (take 4 hs))
      (if chunked (BodyChunks (pieces (cut-into body cuts))) (BodyFull body)))))
