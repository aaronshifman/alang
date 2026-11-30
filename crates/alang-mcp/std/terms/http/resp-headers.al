(namespace http)
(def resp-headers : (forall (e) (-> (ServerResponse e) (! [] (List (Pair String String))))) (fn (r) (match r ((SrvResponse _ hs _) hs))))
