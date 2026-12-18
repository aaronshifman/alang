(namespace json.internal)
(def emit : (-> Json (List String) (! [exn] (List String)))
  (fn (j acc)
    (match j
      ((JNull) (Cons "null" acc))
      ((JBool b) (Cons (if b "true" "false") acc))
      ((JInt k) (Cons (show k) acc))
      ((JFloat x) (Cons (show x) acc))
      ((JStr t) (quoted "\"" t "\"" acc))
      ((JArr xs)
        (match xs
          ((Nil) (Cons "[]" acc))
          ((Cons x r) (Cons "]" (emit-arr r (emit x (Cons "[" acc)))))))
      ((JObj kvs)
        (match kvs
          ((Nil) (Cons "{}" acc))
          ((Cons kv r) (Cons "}" (emit-obj r (emit-kv "{\"" kv acc)))))))))
