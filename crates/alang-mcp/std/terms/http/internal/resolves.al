(namespace http.internal)
(def resolves
  (fn (resolve sec m n ps q bsec bm bn bps bq r)
    (let ((u (as-url sec m n ps q))
          (b (as-url bsec bm bn bps bq))
          (seg (as-seg r)))
      (parts u
        (fn (_ h p path qq)
          (parts b
            (fn (bs bh bp bpath bqq)
              (all (fn (x) x)
                (Cons (eq (resolve b (url-show u)) (Ok u))
                  (Cons
                    (eq
                      (resolve b
                        (string-append "//"
                          (string-append (addr-show (NetAddr h p))
                            (target path qq))))
                      (Ok (url-of bs h p path qq)))
                    (Cons
                      (eq (resolve b (target path qq))
                        (Ok (url-of bs bh bp path qq)))
                      (Cons
                        (eq (resolve b (string-append "?" qq))
                          (Ok (url-of bs bh bp bpath qq)))
                        (Cons (eq (resolve b "") (Ok b))
                          (Cons (eq (resolve b (string-append "#" r)) (Ok b))
                            (Cons
                              (eq (resolve b (target seg qq))
                                (Ok
                                  (url-of bs
                                    bh
                                    bp
                                    (string-append (dir-of bps) seg)
                                    qq)))
                              (Nil))))))))))))))))
