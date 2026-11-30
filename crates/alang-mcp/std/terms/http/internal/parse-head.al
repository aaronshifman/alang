(namespace http.internal)
(def parse-head : (-> (List Bytes) (! [exn] (Result (Pair Bool Response) String))) (fn (lines) (match lines ((Nil) (Err "bad status line")) ((Cons l hs) (match (status-line l) ((None) (Err "bad status line")) ((Some (Pair code reason)) (match (headers hs) ((None) (Err "bad header")) ((Some h) (Ok (Pair (eq (bytes-get 7 l) 48) (HttpResponse code reason h #x"")))))))))))
