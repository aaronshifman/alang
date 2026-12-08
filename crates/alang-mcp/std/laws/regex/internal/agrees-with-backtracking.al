(namespace regex.internal)
(law agrees-with-backtracking (fn (xs ys) (let ((p (gen-pattern 4 true xs)) (s (gen-input ys))) (match (parse p) ((Ok (Pair ast (Pair g _))) (match (regex-compile p) ((Ok re) (match (bt-find s ast g bt-fuel 0) ((Pair f want) (if (< f 0) true (eq (find-at re s 0 false) want))))) ((Err _) false))) ((Err _) false)))))
