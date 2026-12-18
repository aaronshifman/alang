(namespace http.internal)
(def fields : (-> (List (Pair String String)) String (! [exn] (List String)))
  (fn (hs n)
    (concat-map
      (fn (p)
        (match p
          ((Pair k v)
            (if (if (eq (string-length k) (string-length n))
                  (eq (lower k) n)
                  false)
              (map trim-ows (split "," v))
              (Nil)))))
      hs)))
