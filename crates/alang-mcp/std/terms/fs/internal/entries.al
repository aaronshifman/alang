(namespace fs.internal)
(def entries
  (fn (base names acc)
    (match names
      ((Nil) (Ok acc))
      ((Cons n rest)
        (let ((p (string-append base n)))
          (match (fs-info p)
            ((Err (NotFound)) (entries base rest (Cons p acc)))
            ((Err e) (Err (Pair p e)))
            ((Ok (FileInfo _ is-dir _))
              (if is-dir
                (match (walk p acc)
                  ((Err e) (Err e))
                  ((Ok acc2) (entries base rest acc2)))
                (entries base rest (Cons p acc))))))))))
