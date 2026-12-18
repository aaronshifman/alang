(namespace regex.internal)
(def tail-of : (-> String Int (! [exn] (List (Pair Int Int))))
  (fn (s k) (drop k (scalars s))))
