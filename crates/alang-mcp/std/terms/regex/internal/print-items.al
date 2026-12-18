(namespace regex.internal)
(def print-items : (-> String (List Ast) (! [exn] String))
  (fn (sep xs)
    (match xs
      ((Nil) "")
      ((Cons x r)
        (string-append
          (match x
            ((AAlt _)
              (if (eq sep "")
                (string-append "(?:" (string-append (print-ast x) ")"))
                (print-ast x)))
            (_ (print-ast x)))
          (match r
            ((Nil) "")
            ((Cons _ _) (string-append sep (print-items sep r)))))))))
