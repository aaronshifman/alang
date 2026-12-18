(namespace string)
(spec chars : (-> String (! [exn] (List Char)))
  (prop count (fn (s) (<= (length (chars s)) (string-length s))))
  (prop edges
    (fn ()
      (let ((cs (map int->char (edges)))) (eq (chars (from-chars cs)) cs))))
  (prop example
    (fn ()
      (eq (chars "aé中😀") (Cons #\a (Cons #\é (Cons #\中 (Cons #\😀 (Nil))))))))
  (prop from-chars (fn (s) (eq (from-chars (chars s)) s)))
  (prop of-from-chars (fn (cs) (eq (chars (from-chars cs)) cs))))
