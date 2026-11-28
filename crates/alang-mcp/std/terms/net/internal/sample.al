(namespace net.internal)
(def sample (fn (ns) (fold (fn (b n) (bytes-append b (sym n))) #x"" ns)))
