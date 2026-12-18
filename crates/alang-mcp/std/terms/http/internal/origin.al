(namespace http.internal)
(def origin
  (fn (u)
    (parts u
      (fn (s h p _ _)
        (string-append (scheme-name s)
          (string-append "://" (addr-show (NetAddr h p))))))))
