(namespace hashmap.internal)
(def run-ops : (-> (Keys Int) (List Int) (! [st exn div] Bool))
  (fn (ks xs)
    (let ((m (new-with ks)))
      (match (fold
               (fn (acc x)
                 (match acc
                   ((Pair ok model)
                     (let ((k (% x 8)) (c (% (abs x) 10)))
                       (let ((model2
                               (if (< c 5)
                                 (let ((done (hm-put k x m)))
                                   (map-put k x model))
                                 (if (< c 8)
                                   (let ((done (hm-remove k m)))
                                     (map-remove k model))
                                   (if (< c 9)
                                     model
                                     (let ((done (hm-clear m))) map-empty))))))
                         (Pair
                           (if ok
                             (if (if (eq (hm-get k m) (map-get k model2))
                                   (valid m)
                                   false)
                               (if (eq (hm-size m) (map-size model2))
                                 (eq (hm-to-sorted-list m) (map-to-list model2))
                                 false)
                               false)
                             false)
                           model2))))))
               (Pair true map-empty)
               xs)
        ((Pair ok _) ok)))))
