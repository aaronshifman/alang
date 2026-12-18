(namespace json)
(spec json-get : (-> String Json (! [] (Option Json)))
  (prop example
    (fn ()
      (eq
        (json-get "a"
          (JObj
            (Cons (Pair "a" (JInt 1))
              (Cons (Pair "a" (JInt 2)) (Cons (Pair "b" (JInt 3)) (Nil))))))
        (Some (JInt 2)))))
  (prop last-wins
    (fn (kvs k v)
      (eq (json-get k (JObj (append kvs (Cons (Pair k v) (Nil))))) (Some v))))
  (prop missing
    (fn (kvs k)
      (if (any (fn (p) (match p ((Pair k2 _) (eq k2 k)))) kvs)
        true
        (eq (json-get k (JObj kvs)) (None)))))
  (prop not-an-object
    (fn (j k) (match j ((JObj _) true) (_ (eq (json-get k j) (None))))))
  (prop other-keys-after
    (fn (kvs k v ys)
      (let ((rest (filter (fn (p) (match p ((Pair k2 _) (not (eq k2 k))))) ys)))
        (eq (json-get k (JObj (append kvs (Cons (Pair k v) rest))))
          (Some v))))))
