(namespace http)
(spec status : (forall (e) (-> Int (! [] (ServerResponse e))))
  (prop empty (fn (c) (resp-is (status c) c (Nil) #x""))))
