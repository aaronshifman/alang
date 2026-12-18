(namespace string.internal)
(def pairs : (-> String (List String) (! [] (List String)))
  (fn (sep xs)
    (match xs
      ((Nil) (Nil))
      ((Cons a r)
        (match r
          ((Nil) xs)
          ((Cons b rest)
            (Cons (string-append a (string-append sep b))
              (pairs sep rest))))))))
