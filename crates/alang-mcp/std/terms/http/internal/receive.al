(namespace http.internal)
(def receive
  (fn (s p seen)
    (match (stream-read 4096 s)
      ((Err e) (Err (Pair (Net e) (eq (bytes-length seen) 0))))
      ((Ok b)
        (let ((eof (eq (bytes-length b) 0))
              (s2
                (if (< (bytes-length seen) 8)
                  (let ((x (bytes-append seen b)))
                    (bytes-slice 0 (min 8 (bytes-length x)) x))
                  seen)))
          (if (if eof (eq (bytes-length seen) 0) false)
            (Err (Pair (Net (Reset)) true))
            (match (parse-response b p)
              ((HttpNeedMore q) (receive s q s2))
              ((HttpDone r rest)
                (Ok
                  (Pair r
                    (if eof false (reusable (eq (bytes-get 7 s2) 48) r rest)))))
              ((HttpBad m) (Err (Pair (BadResponse m) false)))
              ((HttpTooLarge) (Err (Pair (TooLarge) false))))))))))
