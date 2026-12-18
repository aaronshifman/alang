(namespace map.internal)
(law ops-stay-valid
  (fn (kvs ks)
    (let ((m (map-from-list kvs))
          (xs (alist-from-list kvs))
          (gone
            (append ks
              (map (fn (p) (match p ((Pair k _) k)))
                (filter (fn (p) (match p ((Pair _ v) (< v 0)))) kvs))))
          (up (map (fn (p) (match p ((Pair k _) (Pair k k)))) xs))
          (n (map-from-list up))
          (shapes
            (match ks
              ((Nil)
                (all
                  (fn (c)
                    (match c ((Pair ops pre) (eq (preorder (run ops)) pre))))
                  (shapes)))
              (_ true))))
      (all (fn (b) b)
        (Cons shapes
          (Cons (agrees m xs)
            (Cons
              (agrees (fold (fn (acc k) (map-remove k acc)) m gone)
                (fold alist-remove xs gone))
              (Cons (agrees n up)
                (Cons
                  (agrees (fold (fn (acc k) (map-remove k acc)) n gone)
                    (fold alist-remove up gone))
                  (Nil))))))))))
