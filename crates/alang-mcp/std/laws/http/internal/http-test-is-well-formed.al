(namespace http.internal)
(law http-test-is-well-formed
  (fn (n hs body cuts chunked head)
    (let ((method (if head "HEAD" "GET"))
          (body2 (if head #x"" body))
          (want (resp-headers (sample-server-response cuts body hs n chunked))))
      (match (client-reads-full method
               (http-test (make-request method "/" (Nil) #x"")
                 (fn (req) (sample-server-response cuts body hs n chunked))))
        ((Some (HttpResponse s _ hs2 b))
          (if (eq s (sample-status n))
            (if (eq b body2) (headers-kept want hs2) false)
            false))
        ((None) false)))))
