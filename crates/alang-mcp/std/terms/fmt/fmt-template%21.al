(namespace fmt)
(def fmt-template! : (-> String (List String) (! [exn] String))
  (fn (tmpl args)
    (match (fmt-template tmpl args)
      ((Ok s) s)
      ((Err (FmtError i why))
        (panic
          (string-append "fmt-template!: "
            (string-append why (string-append " at byte " (show i)))))))))
