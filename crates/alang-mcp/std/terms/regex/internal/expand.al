(namespace regex.internal)
(def expand : (-> (List Piece) Match (! [exn] String))
  (fn (ps m)
    (join ""
      (map
        (fn (p)
          (match p
            ((PText t) t)
            ((PGroup g) (unwrap-or "" (match-group g m)))
            ((PName k) (unwrap-or "" (match-named k m)))))
        ps))))
