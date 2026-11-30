(namespace json.internal)
(def parses-as : (-> (-> String (! [exn] (Result Json JsonError))) (List (Pair String (Result Json JsonError))) (! [exn] Bool)) (fn (parse cases) (all (fn (p) (match p ((Pair d r) (eq (parse d) r)))) cases)))
