(namespace http)
(def parse-request : (-> Bytes ReqParser (! [exn] ReqStep)) (fn (chunk p) (match p ((ReqParser mh mb buf ph) (if (eq (bytes-length chunk) 0) (if (eq ph (ReqHead 0 0 (Nil))) (ReqEof) (ReqBad 400 "connection closed early")) (req-run (ReqParser mh mb (bytes-append buf chunk) ph)))))))
