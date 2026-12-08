(namespace hashtrie.internal)
(def matcher : (forall (k) (-> (hashtrie.Keys k) k (! [] (-> k (! [] Bool))))) (fn (ks x) (match ks ((hashtrie.KeysOf _ e) (e x)))))
