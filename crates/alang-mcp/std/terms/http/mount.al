(namespace http)
(def mount : (forall (e) (-> String (Router e) (Router e) (! [exn] (Router e))))
  (fn (prefix sub parent)
    (let ((pre (pattern prefix))
          (bad
            (fn (why)
              (panic
                (string-append "bad mount prefix `"
                  (string-append prefix (string-append "`: " why)))))))
      (if (any (fn (s) (match s ((Rest _) true) (_ false))) pre)
        (bad "it has a *rest segment")
        (if (if (ends-with "/" prefix) (not (eq prefix "/")) false)
          (bad "it ends with /")
          (match sub
            ((HttpRouter rs)
              (match parent
                ((HttpRouter ps)
                  (HttpRouter
                    (append ps
                      (map
                        (fn (rt)
                          (match rt
                            ((HttpRoute m segs h)
                              (let ((all-segs (append pre segs)))
                                (match (seg-problem all-segs)
                                  ((Some why) (bad why))
                                  ((None) (HttpRoute m all-segs h)))))))
                        rs))))))))))))
