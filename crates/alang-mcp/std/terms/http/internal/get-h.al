(namespace http.internal)
(def get-h (fn (path q) (ReqDone (srv "GET" path q host-h #x"" 1) #x"")))
