(namespace bytes)
(spec bytes-concat : (-> (List Bytes) (! [] Bytes))
  (prop example
    (fn ()
      (eq (bytes-concat (Cons #x"01" (Cons #x"" (Cons #x"0203" (Nil)))))
        #x"010203")))
  (prop is-fold (fn (bs) (eq (bytes-concat bs) (concat-model bs)))))
