(namespace net.internal)
(def feed
  (fn (step chunks)
    (fold
      (fn (acc chunk)
        (match acc
          ((Pair xs buf)
            (match (pieces step (bytes-append buf chunk))
              ((Pair ys r) (Pair (append xs ys) r))))))
      (Pair (Nil) #x"")
      chunks)))
