(namespace http)
(data Client
  (HttpClient (Option Bytes) Int Int Int (Mutex (List (Pair String Stream)))))
