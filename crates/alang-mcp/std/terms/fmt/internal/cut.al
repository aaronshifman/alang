(namespace fmt.internal)
(def cut : (-> Char (List Char) (! [] (Pair (List Char) (List Char))))
  (fn (c cs)
    (match cs
      ((Nil) (Pair (Nil) (Nil)))
      ((Cons d r)
        (if (eq d c)
          (Pair (Nil) r)
          (match (cut c r) ((Pair a b) (Pair (Cons d a) b))))))))
