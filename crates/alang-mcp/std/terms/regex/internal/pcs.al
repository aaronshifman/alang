(namespace regex.internal)
(def pcs : (-> String (List Int) (! [exn] (Tree Int))) (fn (src pcs) (match (re src) ((RegexOf _ _ _ _ none) (fold (fn (t pc) (mark pc t)) none pcs)))))
