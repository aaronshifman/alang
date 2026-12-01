(namespace http.internal)
(def echo-id (fn (req) (text 200 (unwrap-or "" (req-param "id" req)))))
