(namespace fmt.internal)
(def incr : (-> (List Int) (! [] (List Int)))
  (fn (ds)
    (match (fold-right
             (fn (d acc)
               (match acc
                 ((Pair carry out)
                   (let ((s (+ d carry)))
                     (if (eq s 10)
                       (Pair 1 (Cons 0 out))
                       (Pair 0 (Cons s out)))))))
             (Pair 1 (Nil))
             ds)
      ((Pair carry out) (if (eq carry 1) (Cons 1 out) out)))))
