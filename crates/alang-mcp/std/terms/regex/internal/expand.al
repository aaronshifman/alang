(namespace regex.internal)
(def expand : (-> (List Piece) Match (! [exn] String)) (fn (ps m) (join "" (map (fn (p) (match p ((PText t) t) ((PRef k) (unwrap-or "" (match (to-int k) ((Some g) (match-group g m)) ((None) (match-named k m))))))) ps))))
