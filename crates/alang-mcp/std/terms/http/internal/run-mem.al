(namespace http.internal)
(def run-mem (fn (input app) (match (run-reads server-defaults false false (if (eq (bytes-length input) 0) (Nil) (Cons (Got input) (Nil))) app) ((Pair out _) out))))
