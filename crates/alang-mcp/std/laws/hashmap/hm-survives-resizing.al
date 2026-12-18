(namespace hashmap)
(law hm-survives-resizing
  (fn (n)
    (let ((k (abs (% n 600))) (m (hm-new)))
      (let ((done (fold (fn (u i) (hm-put i (- 0 i) m)) unit (range 0 k))))
        (let ((done
                (fold (fn (u i) (hm-remove (* 2 i) m))
                  unit
                  (range 0 (+ 1 (/ k 2))))))
          (let ((done
                  (fold (fn (u i) (hm-put (* 2 i) i m))
                    unit
                    (range 0 (+ 1 (/ k 2))))))
            (if (eq (hm-size m) (max k (+ 1 (* 2 (/ k 2)))))
              (if (valid m)
                (all
                  (fn (i)
                    (eq (hm-get i m)
                      (Some (if (eq (% i 2) 0) (/ i 2) (- 0 i)))))
                  (range 0 k))
                false)
              false)))))))
