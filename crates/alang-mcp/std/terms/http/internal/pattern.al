(namespace http.internal)
(def pattern : (-> String (! [exn] (List Seg)))
  (fn (p)
    (let ((segs
            (map
              (fn (s)
                (if (starts-with ":" s)
                  (Param (substring 1 (string-length s) s))
                  (if (starts-with "*" s)
                    (Rest (substring 1 (string-length s) s))
                    (Lit (percent-decode false s)))))
              (segments p))))
      (match (if (starts-with "/" p)
               (seg-problem segs)
               (Some "it does not start with /"))
        ((Some why)
          (panic
            (string-append "bad route pattern `"
              (string-append p (string-append "`: " why)))))
        ((None) segs)))))
