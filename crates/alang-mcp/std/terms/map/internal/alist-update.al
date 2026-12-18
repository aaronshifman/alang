(namespace map.internal)
(def alist-update
  (fn (f xs k)
    (match (f (alist-get xs k))
      ((None) (alist-remove xs k))
      ((Some v) (alist-put xs k v)))))
