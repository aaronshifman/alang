(namespace json.internal)
(def key-seg : (-> String (! [exn] String)) (fn (k) (if (ident? k) (string-append "." k) (join "" (reverse (quoted "[\"" k "\"]" (Nil)))))))
