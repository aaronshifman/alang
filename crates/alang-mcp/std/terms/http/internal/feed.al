(namespace http.internal)
(def feed (fn (pr p chunks) (match (feed-open pr p chunks) ((HttpNeedMore q) (pr q #x"")) (s s))))
