(namespace net)
(def reader : (-> Stream (! [st] Reader)) (fn (s) (NetReader s (ref #x""))))
