(namespace http)
(spec client-with : (-> Int Int Int (! [async] Client)) (prop examples (fn () (match (client-with 1 2 3) ((HttpClient a b c _) (eq (Pair a (Pair b c)) (Pair 1 (Pair 2 3))))))) (prop fields (fn (r b n) (match (client-with r b n) ((HttpClient r2 b2 n2 m) (if (eq (Pair r (Pair b n)) (Pair r2 (Pair b2 n2))) (eq (idle-count (HttpClient r2 b2 n2 m)) 0) false))))))
