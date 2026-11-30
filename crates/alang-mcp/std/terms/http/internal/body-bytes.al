(namespace http.internal)
(def body-bytes (fn (r) (match r ((SrvResponse _ _ body) (match body ((BodyFull b) b) ((BodyChunks f) (match (fold (fn (acc i) (match acc ((Pair done b) (if done acc (match (f unit) ((None) (Pair true b)) ((Some x) (Pair false (bytes-append b x)))))))) (Pair false #x"") (range 0 1000)) ((Pair _ b) b))))))))
