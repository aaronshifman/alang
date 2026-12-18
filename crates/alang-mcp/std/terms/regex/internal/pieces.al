(namespace regex.internal)
(def pieces : (-> (List Int) (List Int) (List Piece) (! [exn div] (List Piece)))
  (fn (cs lit acc)
    (match cs
      ((Nil) (reverse (Cons (PText (text (reverse lit))) acc)))
      ((Cons c r)
        (if (eq c 36)
          (match r
            ((Cons 36 r2) (pieces r2 (Cons 36 lit) acc))
            (_
              (match (reference r)
                ((Some (Pair name r2))
                  (pieces r2
                    (Nil)
                    (Cons
                      (match (to-int name)
                        ((Some g) (PGroup g))
                        ((None) (PName name)))
                      (Cons (PText (text (reverse lit))) acc))))
                ((None) (pieces r (Cons 36 lit) acc)))))
          (pieces r (Cons c lit) acc))))))
