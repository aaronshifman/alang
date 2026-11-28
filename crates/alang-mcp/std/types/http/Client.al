(namespace http)
(data Client (HttpClient Int Int Int (Mutex (List (Pair String Conn)))))
