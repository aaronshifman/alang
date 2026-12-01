(namespace http.internal)
(def echo (fn (req) (text 200 (req-path req))))
