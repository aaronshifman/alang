(namespace http.internal)
(def req-step : (-> ReqParser (! [exn] (Either ReqParser ReqStep)))
  (fn (p)
    (match p
      ((ReqParser mh mb buf ph)
        (let ((n (bytes-length buf))
              (wait (fn (ph2) (Right (ReqNeedMore (ReqParser mh mb buf ph2))))))
          (match ph
            ((ReqHead scan used lines)
              (match (cut-line buf scan (- mh used))
                ((None) (wait (ReqHead n used lines)))
                ((Some (Err _)) (Right (ReqBad 431 "head too large")))
                ((Some (Ok (Pair l rest)))
                  (let ((u (+ used (- n (bytes-length rest)))))
                    (if (> (bytes-length l) 0)
                      (Left (ReqParser mh mb rest (ReqHead 0 u (Cons l lines))))
                      (match (reverse lines)
                        ((Nil)
                          (Left (ReqParser mh mb rest (ReqHead 0 u (Nil)))))
                        ((Cons first hls)
                          (match (req-head mb first hls)
                            ((Err (Pair code why)) (Right (ReqBad code why)))
                            ((Ok (Pair req fr))
                              (let ((q
                                      (ReqParser mh
                                        mb
                                        rest
                                        (ReqBody req fr (Nil) 0))))
                                (match req
                                  ((SrvRequest _ _ _ _ hs _ _ minor _)
                                    (if (if (eq (bytes-length rest) 0)
                                          (if (eq minor 1)
                                            (if (eq fr (Sized 0))
                                              false
                                              (eq
                                                (option-map lower
                                                  (header-get "expect" hs))
                                                (Some "100-continue")))
                                            false)
                                          false)
                                      (Right (ReqContinue q))
                                      (Left q))))))))))))))
            ((ReqBody req fr st total)
              (match (body-step mb mh fr st total buf)
                ((BodyGo b fr2 st2 t2)
                  (Left (ReqParser mh mb b (ReqBody req fr2 st2 t2))))
                ((BodyWait fr2) (wait (ReqBody req fr2 st total)))
                ((BodyEnd body rest)
                  (Right
                    (ReqDone
                      (match req
                        ((SrvRequest m path q qs hs _ peer v ps)
                          (SrvRequest m path q qs hs body peer v ps)))
                      rest)))
                ((BodyBad m) (Right (ReqBad 400 m)))
                ((BodyTooLarge) (Right (ReqBad 413 "body too large")))))))))))
