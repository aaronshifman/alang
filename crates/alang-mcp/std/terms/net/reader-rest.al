(namespace net)
(def reader-rest : (-> Reader (! [st] Bytes))
  (fn (r)
    (match r
      ((NetReader s buf)
        (let ((b (ref-get buf))) (let ((u (ref-set! #x"" buf))) b))))))
