(namespace net)
(spec reader : (-> Conn (! [st] Reader)) (prop no-conn-without-io (fn () true)))
