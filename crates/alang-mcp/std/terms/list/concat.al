(namespace list)
(def concat (fn (xss) (match xss ((Nil) (Nil)) ((Cons xs r) (append xs (concat r))))))
