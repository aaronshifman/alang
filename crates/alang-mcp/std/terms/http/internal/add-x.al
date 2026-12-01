(namespace http.internal)
(def add-x (fn (v) (fn (h) (fn (req) (with-header "X-W" v (h req))))))
