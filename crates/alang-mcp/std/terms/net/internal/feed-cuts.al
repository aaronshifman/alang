(namespace net.internal)
(def feed-cuts
  (fn (cut chunks)
    (match (fold
             (fn (acc chunk)
               (match acc
                 ((Pair (Pair xs stop) buf)
                   (if stop
                     (Pair (Pair xs true) (bytes-append buf chunk))
                     (match (cuts cut (bytes-append buf chunk))
                       ((Pair ys r)
                         (Pair (Pair (append xs ys) (any is-none ys)) r)))))))
             (Pair (Pair (Nil) false) #x"")
             chunks)
      ((Pair (Pair xs _) buf) (Pair xs buf)))))
