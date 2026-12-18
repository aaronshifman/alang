(namespace http.internal)
(data ConnState
  (ConnState Bool
    Int
    (List (Pair Int Stream))
    (Option (Task (Result Unit NetError)))))
