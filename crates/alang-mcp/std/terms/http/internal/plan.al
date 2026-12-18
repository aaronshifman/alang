(namespace http.internal)
(def plan : (forall (e)
              (-> Bool ServerRequest (ServerResponse e) (! [exn] (Plan e))))
  (fn (stopping req resp0)
    (let ((resp
            (match (bad-response resp0)
              ((None) resp0)
              ((Some _) (text 500 "Internal Server Error")))))
      (match resp
        ((SrvResponse c hs0 body)
          (let ((minor (req-version req)) (head (eq (req-method req) "HEAD")))
            (let ((framed
                    (if (if (eq c 204) true (eq c 304))
                      (Pair (Nil) (SendNone))
                      (match body
                        ((BodyFull b)
                          (Pair
                            (Cons
                              (Pair "Content-Length"
                                (from-int (bytes-length b)))
                              (Nil))
                            (if (if head true (eq (bytes-length b) 0))
                              (SendNone)
                              (SendBytes b))))
                        ((BodyChunks f)
                          (if (eq minor 1)
                            (Pair
                              (Cons (Pair "Transfer-Encoding" "chunked") (Nil))
                              (if head (SendNone) (SendChunked f)))
                            (Pair (Nil) (if head (SendNone) (SendRaw f)))))))))
              (match framed
                ((Pair fh send)
                  (let ((keep
                          (match send
                            ((SendRaw _) false)
                            (_ (keep? stopping req resp)))))
                    (let ((conn
                            (if keep
                              (if (eq minor 0)
                                (Cons (Pair "Connection" "keep-alive") (Nil))
                                (Nil))
                              (Cons (Pair "Connection" "close") (Nil)))))
                      (Plan
                        (encode-head c
                          (append (without framing-names hs0) (append fh conn)))
                        send
                        keep))))))))))))
