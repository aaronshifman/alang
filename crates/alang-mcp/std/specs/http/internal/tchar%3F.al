(namespace http.internal)
(spec tchar? : (-> Char (! [exn] Bool))
  (prop ascii
    (fn ()
      (all
        (fn (k)
          (eq (tchar? (int->char k))
            (is-some
              (string-find (char->string (int->char k))
                "!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"))))
        (range 0 128))))
  (prop non-ascii
    (fn ()
      (all (fn (k) (not (tchar? (int->char k))))
        (Cons 128 (Cons 233 (Cons 20013 (Nil))))))))
