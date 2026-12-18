(namespace http.internal)
(def bad-response : (forall (e)
                      (-> (ServerResponse e) (! [exn] (Option String))))
  (fn (r)
    (match r
      ((SrvResponse c hs _)
        (if (if (< c 200) true (> c 599))
          (Some (string-append "status " (from-int c)))
          (option-map
            (fn (p) (match p ((Pair k _) (string-append "header " k))))
            (find
              (fn (p)
                (match p
                  ((Pair k v) (if (token? k) (not (clean-value? v)) true))))
              (without framing-names hs))))))))
