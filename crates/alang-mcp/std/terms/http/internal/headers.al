(namespace http.internal)
(def headers (fn (ls) (match ls ((Nil) (Some (Nil))) ((Cons l r) (match (header l) ((None) (None)) ((Some h) (option-map (fn (hs) (Cons h hs)) (headers r))))))))
