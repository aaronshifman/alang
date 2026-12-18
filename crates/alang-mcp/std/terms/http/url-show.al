(namespace http)
(def url-show : (-> Url (! [exn] String))
  (fn (u)
    (parts u
      (fn (s h p path q)
        (string-append (scheme-name s)
          (string-append "://"
            (string-append (host-port h p (default-port s))
              (target path q))))))))
