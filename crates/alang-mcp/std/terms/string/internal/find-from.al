(namespace string.internal)
(def find-from : (-> (List Char) Int (List Char) (! [] (Option Int)))
  (fn (nd off xs)
    (match xs
      ((Nil) (None))
      ((Cons x r)
        (if (prefix? nd xs)
          (Some off)
          (find-from nd (+ off (string-length (char->string x))) r))))))
