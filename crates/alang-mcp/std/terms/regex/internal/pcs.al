(namespace regex.internal)
(def pcs : (-> String (List Int) (! [exn] (Tree Int))) (fn (src pcs) (match (re src) ((RegexOf _ _ _ _ none _) (fold (fn (t pc) (unwrap-or t (visit pc t))) none pcs)))))
