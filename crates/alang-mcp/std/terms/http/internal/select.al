(namespace http.internal)
(def select : (forall (e) (-> String String (Router e) (! [exn] Choice)))
  (fn (method path r)
    (match r
      ((HttpRouter rs)
        (let ((segs (path-segs path)))
          (let ((hits
                  (if (starts-with "/" path)
                    (concat-map
                      (fn (x)
                        (match x
                          ((Pair i (HttpRoute m pat _))
                            (match (route-key pat segs)
                              ((Some kp) (Cons (Pair m (Pair i kp)) (Nil)))
                              ((None) (Nil))))))
                      (enumerate rs))
                    (Nil))))
            (match (best method hits)
              ((Some c) c)
              ((None)
                (match (if (eq method "HEAD") (best "GET" hits) (None))
                  ((Some c) c)
                  ((None)
                    (match hits
                      ((Nil) (NoRoute))
                      ((Cons _ _)
                        (Wrong
                          (allow
                            (map (fn (h) (match h ((Pair m _) m)))
                              hits)))))))))))))))
