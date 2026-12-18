(namespace json.internal)
(spec print-error : (-> (List String) (! [] JsonError))
  (prop examples
    (fn ()
      (if (eq (print-error (Cons ".a" (Cons "[1]" (Nil))))
            (JsonError -1 "cannot print NaN or infinity at $.a[1]"))
        (eq (print-error (Nil))
          (JsonError -1 "cannot print NaN or infinity at $"))
        false))))
