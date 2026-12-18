(namespace http.internal)
(law respond-long-streams
  (fn ()
    (let ((xs (map (fn (i) #x"61") (range 0 250))))
      (eq
        (respond-test false
          (http-handler (fn (req) (fold (fn (u b) (write b)) unit xs))))
        (respond-test false (respond-plain 200 (Nil) xs))))))
