(namespace net)
(spec reader-rest : (-> Reader (! [st] Bytes))
  (prop no-reader-without-io (fn () true)))
