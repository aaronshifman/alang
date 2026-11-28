(namespace net.internal)
(def concat (fn (chunks) (fold bytes-append #x"" chunks)))
