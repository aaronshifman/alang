(namespace http.internal)
(def request-loop : (forall (e)
                      (-> ServerOpts
                        Int
                        (Io e)
                        (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                        Bool
                        ReqStep
                        (! [div exn async | e] (Option Bytes))))
  (fn (opts t0 io app busy st)
    (match io
      ((Io read write mark _ _)
        (match st
          ((ReqNeedMore p)
            (let ((now-busy
                    (if busy
                      true
                      (if (head-done? p) (let ((u (mark false))) true) false))))
              (match (read false)
                ((Got b)
                  (request-loop opts t0 io app now-busy (parse-request b p)))
                ((Eof)
                  (request-loop opts t0 io app now-busy (parse-request #x"" p)))
                ((TimedOut)
                  (let ((v (refuse io 408 "request timeout"))) (None))))))
          ((ReqContinue p)
            (if (write (string->bytes "HTTP/1.1 100 Continue\r\n\r\n"))
              (request-loop opts t0 io app busy (ReqNeedMore p))
              (None)))
          ((ReqDone req rest)
            (let ((u (if busy unit (let ((v (mark false))) unit))))
              (if (answer opts t0 io app req) (Some rest) (None))))
          ((ReqBad c why) (let ((u (refuse io c why))) (None)))
          ((ReqEof) (None)))))))
