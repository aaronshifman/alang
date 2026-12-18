(namespace list)
(def concat : (forall (a) (-> (List (List a)) (! [] (List a))))
  (fn (xss) (match xss ((Nil) (Nil)) ((Cons xs r) (append xs (concat r))))))
