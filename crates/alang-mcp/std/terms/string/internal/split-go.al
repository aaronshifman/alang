(namespace string.internal)
(def split-go : (-> String
                  (List Char)
                  Int
                  Int
                  Int
                  (List Char)
                  (! [exn] (List String)))
  (fn (s sc sw fstart i xs)
    (match xs
      ((Nil) (Cons (substring fstart i s) (Nil)))
      ((Cons c r)
        (let ((j (+ i (string-length (char->string c)))))
          (if (< i fstart)
            (split-go s sc sw fstart j r)
            (if (prefix? sc xs)
              (Cons (substring fstart i s) (split-go s sc sw (+ i sw) j r))
              (split-go s sc sw fstart j r))))))))
