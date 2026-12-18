(namespace hashmap)
(law hm-string-keys
  (fn (s t)
    (let ((m
            (hm-from-list
              (Cons (Pair (the String s) 1) (Cons (Pair t 2) (Nil))))))
      (if (eq (hm-get s m) (Some (if (eq s t) 2 1)))
        (if (eq (hm-get t m) (Some 2)) (eq (hm-size m) (if (eq s t) 1 2)) false)
        false))))
