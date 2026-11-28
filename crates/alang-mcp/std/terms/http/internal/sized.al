(namespace http.internal)
(def sized (fn (mx fs) (match (map (fn (x) (number 10 x 4611686018427387903)) fs) ((Nil) (Ok (UntilClose))) ((Cons n ns) (if (if (is-none n) true (any (fn (x) (not (eq x n))) ns)) (Err (HttpBad "bad content-length")) (match n ((Some (Some k)) (if (> k mx) (Err (HttpTooLarge)) (Ok (Sized k)))) (_ (Err (HttpTooLarge)))))))))
