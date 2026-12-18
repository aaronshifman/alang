(namespace json.internal)
(def pretty : (-> String String Json (List String) (! [exn] (List String)))
  (fn (step nl j acc)
    (match j
      ((JArr xs)
        (match xs
          ((Nil) (Cons "[]" acc))
          ((Cons x r)
            (let ((inner (string-append nl step)))
              (Cons "]"
                (Cons nl
                  (pretty-arr step
                    inner
                    r
                    (pretty step inner x (Cons inner (Cons "[" acc))))))))))
      ((JObj kvs)
        (match kvs
          ((Nil) (Cons "{}" acc))
          ((Cons kv r)
            (let ((inner (string-append nl step)))
              (Cons "}"
                (Cons nl
                  (pretty-obj step
                    inner
                    r
                    (pretty-kv step inner kv (Cons inner (Cons "{" acc))))))))))
      (_ (emit j acc)))))
