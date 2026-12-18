(namespace string.internal)
(spec chars-from : (-> String Int (! [exn] (List Char)))
  (prop end (fn (s) (eq (chars-from s (string-length s)) (Nil))))
  (prop suffix
    (fn (p s)
      (eq (from-chars (chars-from (string-append p s) (string-length p))) s)))
  (prop whole (fn (s) (eq (from-chars (chars-from s 0)) s))))
