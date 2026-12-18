(namespace http)
(spec client-new : (-> Unit (! [async] Client))
  (prop defaults
    (fn ()
      (let ((cl (client-new unit)))
        (match cl
          ((HttpClient ca r b n _)
            (if (eq (Pair ca (Pair r (Pair b n)))
                  (Pair (None) (Pair 5 (Pair 16777216 4))))
              (eq (idle-count cl) 0)
              false)))))))
