(namespace http.internal)
(def client-reads
  (fn (method out)
    (option-map (fn (r) (match r ((HttpResponse c _ _ b) (Pair c b))))
      (client-reads-full method out))))
