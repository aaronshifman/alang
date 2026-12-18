(namespace net.internal)
(def join
  (fn (bs) (match bs ((Nil) #x"") ((Cons b (Nil)) b) (_ (join (pairs bs))))))
