(namespace http.internal)
(def request-target : (-> String String (! [exn] (Result (Pair String String) Unit))) (fn (m t) (if (eq t "*") (if (eq m "OPTIONS") (Ok (Pair "*" "")) (Err unit)) (if (starts-with "/" t) (Ok (split-target t)) (match (url-parse t) ((Ok u) (parts u (fn (_ _ _ path q) (Ok (Pair path q))))) ((Err _) (Err unit)))))))
