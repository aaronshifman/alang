(namespace http.internal)
(def step : (-> HttpParser (! [exn] (Either HttpParser HttpStep)))
  (fn (p)
    (match p
      ((HttpParser hd mx lim buf ph)
        (let ((n (bytes-length buf))
              (wait
                (fn (ph2)
                  (Right (HttpNeedMore (HttpParser hd mx lim buf ph2))))))
          (match ph
            ((Head scan used lines interim)
              (match (cut-line buf scan (- lim used))
                ((None) (wait (Head n used lines interim)))
                ((Some (Err _)) (Right (HttpBad "head too large")))
                ((Some (Ok (Pair l rest)))
                  (let ((u (+ used (- n (bytes-length rest)))))
                    (if (> (bytes-length l) 0)
                      (Left
                        (HttpParser hd
                          mx
                          lim
                          rest
                          (Head 0 u (Cons l lines) interim)))
                      (match (parse-head (reverse lines))
                        ((Err m) (Right (HttpBad m)))
                        ((Ok (Pair old meta))
                          (match meta
                            ((HttpResponse code _ hs _)
                              (if (if (>= code 100)
                                    (if (<= code 199) (not (eq code 101)) false)
                                    false)
                                (if (>= interim 8)
                                  (Right (HttpBad "too many interim responses"))
                                  (Left
                                    (HttpParser hd
                                      mx
                                      lim
                                      rest
                                      (Head 0 0 (Nil) (+ interim 1)))))
                                (match (framing hd old mx code hs)
                                  ((Err s) (Right s))
                                  ((Ok fr)
                                    (Left
                                      (HttpParser hd
                                        mx
                                        lim
                                        rest
                                        (Body meta fr (Nil) 0)))))))))))))))
            ((Body meta fr st total)
              (match (body-step mx lim fr st total buf)
                ((BodyGo b fr2 st2 t2)
                  (Left (HttpParser hd mx lim b (Body meta fr2 st2 t2))))
                ((BodyWait fr2) (wait (Body meta fr2 st total)))
                ((BodyEnd body rest) (Right (HttpDone (finish meta body) rest)))
                ((BodyBad m) (Right (HttpBad m)))
                ((BodyTooLarge) (Right (HttpTooLarge)))))))))))
