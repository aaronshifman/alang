(namespace http.internal)
(def finish : (-> Response Bytes Response)
  (fn (meta body)
    (match meta ((HttpResponse s r hs _) (HttpResponse s r hs body)))))
