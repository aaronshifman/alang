(namespace http.internal)
(def resolve-from : (-> Url String (! [exn] (Result Url HttpError)))
  (fn (base r)
    (parts base
      (fn (s h p bpath _)
        (if (has-scheme r)
          (result-map normalized (url-parse r))
          (if (starts-with "//" r)
            (result-map normalized
              (url-parse (string-append (scheme-name s) (string-append ":" r))))
            (if (eq r "")
              (Ok base)
              (if (starts-with "?" r)
                (make-url s h p bpath (substring 1 (string-length r) r))
                (let ((abs (starts-with "/" r)))
                  (match (split-target r)
                    ((Pair path q)
                      (make-url s
                        h
                        p
                        (remove-dots (if abs path (merge bpath path)))
                        q))))))))))))
