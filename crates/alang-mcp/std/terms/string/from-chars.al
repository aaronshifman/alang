(namespace string)
(def from-chars : (-> (List Char) (! [] String))
  (fn (cs)
    (match cs
      ((Nil) "")
      ((Cons c r) (string-append (char->string c) (from-chars r))))))
