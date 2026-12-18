(namespace http)
(def request-parser : (-> Int Int (! [] ReqParser))
  (fn (max-head max-body)
    (ReqParser (max 0 max-head) (max 0 max-body) #x"" (ReqHead 0 0 (Nil)))))
