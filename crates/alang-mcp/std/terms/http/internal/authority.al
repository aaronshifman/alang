(namespace http.internal)
(def authority : (-> String Int (! [exn] (Option (Pair String Int))))
  (fn (a d)
    (if (is-some (string-find "@" a))
      (None)
      (let ((ported
              (if (starts-with "[" a)
                (not (ends-with "]" a))
                (is-some (string-find ":" a)))))
        (option-map (fn (x) (match x ((NetAddr h p) (Pair h p))))
          (addr-parse
            (if ported
              a
              (string-append a (string-append ":" (from-int d))))))))))
