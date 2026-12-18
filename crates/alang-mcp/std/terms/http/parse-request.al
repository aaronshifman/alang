(namespace http)
(def parse-request : (-> Bytes ReqParser (! [exn] ReqStep))
  (fn (chunk p)
    (match p
      ((ReqParser mh mb buf ph)
        (if (eq (bytes-length chunk) 0)
          (if (match ph
                ((ReqHead _ _ (Nil)) (eq (bytes-length buf) 0))
                (_ false))
            (ReqEof)
            (ReqBad 400 "connection closed early"))
          (req-run (ReqParser mh mb (bytes-append buf chunk) ph)))))))
