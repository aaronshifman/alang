(namespace http.internal)
(def feed-req
  (fn (pr chunks p)
    (match (fold
             (fn (s c)
               (match s
                 ((ReqNeedMore q) (pr c q))
                 ((ReqContinue q) (pr c q))
                 ((ReqDone r rest) (ReqDone r (bytes-append rest c)))
                 (_ s)))
             (ReqNeedMore p)
             chunks)
      ((ReqNeedMore q) (pr #x"" q))
      ((ReqContinue q) (pr #x"" q))
      (s s))))
