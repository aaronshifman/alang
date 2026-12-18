(namespace http.internal)
(def feed
  (fn (pr p chunks)
    (match (feed-open pr p chunks) ((HttpNeedMore q) (pr #x"" q)) (s s))))
