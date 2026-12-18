(namespace regex)
(def regex-compile : (-> String (! [exn] (Result Regex RegexError)))
  (fn (src)
    (match (parse src)
      ((Err e) (Err e))
      ((Ok (Pair ast (Pair g names)))
        (match (states ast)
          ((Err e) (Err e))
          ((Ok size)
            (match (build 0 size (IMatch) (program ast))
              ((Pair prog _)
                (Ok
                  (RegexOf src
                    g
                    names
                    prog
                    (no-pcs size)
                    (anchored? ast)))))))))))
