(namespace http)
(def server-addr : (forall (e) (-> (Server e) (! [io] (Pair String Int))))
  (fn (srv) (match srv ((HttpServer _ _ l _ _ _) (listener-addr l)))))
