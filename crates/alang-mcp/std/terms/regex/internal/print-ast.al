(namespace regex.internal)
(def print-ast : (-> Ast (! [exn] String))
  (fn (a)
    (match a
      ((AEmpty) "(?:)")
      ((AClass neg rs) (print-class neg rs))
      ((AAssert k) (if (eq k 0) "^" (if (eq k 1) "$" "\\b")))
      ((ACat xs) (print-items "" xs))
      ((AAlt xs) (print-items "|" xs))
      ((ARep lo hi greedy x)
        (string-append
          (match x
            ((AClass _ _) (print-ast x))
            ((AGroup _ _) (print-ast x))
            (_ (string-append "(?:" (string-append (print-ast x) ")"))))
          (print-op lo hi greedy)))
      ((AGroup _ x) (string-append "(" (string-append (print-ast x) ")"))))))
