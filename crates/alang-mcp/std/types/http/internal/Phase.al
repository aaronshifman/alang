(namespace http.internal)
(data Phase (Head Int Int (List Bytes)) (Body Response Frame (List (Pair Int Bytes)) Int))
