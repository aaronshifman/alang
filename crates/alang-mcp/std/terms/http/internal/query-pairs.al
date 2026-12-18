(namespace http.internal)
(def query-pairs : (-> String (! [exn] (List (Pair String String))))
  (fn (q)
    (map
      (fn (item)
        (match (string-find "=" item)
          ((Some i)
            (Pair (percent-decode true (substring 0 i item))
              (percent-decode true
                (substring (+ i 1) (string-length item) item))))
          ((None) (Pair (percent-decode true item) ""))))
      (filter (fn (x) (not (eq x ""))) (split "&" q)))))
