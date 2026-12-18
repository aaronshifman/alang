(namespace set)
(def set-inter : (forall (a) (-> (Set a) (Set a) (! [] (Set a))))
  (fn (a b)
    (match a
      ((SetOf ma)
        (map-fold (fn (acc x _) (if (set-has x b) (set-add x acc) acc))
          set-empty
          ma)))))
