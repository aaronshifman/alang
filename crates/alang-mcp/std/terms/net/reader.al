(namespace net)
(def reader : (-> Conn (! [st] Reader)) (fn (c) (NetReader c (ref #x""))))
