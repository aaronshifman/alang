(namespace http.internal)
(def make-url : (-> Scheme
                  String
                  Int
                  String
                  String
                  (! [exn] (Result Url HttpError)))
  (fn (s h p path q)
    (let ((ok (fn (t) (all target-char? (chars t)))))
      (if (ok path)
        (if (ok q) (Ok (url-of s h p path q)) (Err (BadUrl)))
        (Err (BadUrl))))))
