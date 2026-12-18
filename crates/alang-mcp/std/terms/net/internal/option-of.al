(namespace net.internal)
(def option-of
  (fn (p)
    (match p
      ((Ok (NetGot x)) (Ok (Some x)))
      ((Ok _) (Ok (None)))
      ((Err e) (Err e)))))
