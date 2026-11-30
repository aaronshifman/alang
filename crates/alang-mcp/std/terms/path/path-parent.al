(namespace path)
(def path-parent : (-> String (! [exn] (Option String))) (fn (s) (match (rev-parts s) ((Cons _ (Cons q rest)) (match (drop-empty (Cons q rest)) ((Nil) (Some "/")) (kept (Some (join "/" (reverse kept)))))) (_ (None)))))
