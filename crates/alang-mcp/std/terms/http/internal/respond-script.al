(namespace http.internal)
(def respond-script
  (fn (c hs xs fin)
    (fn (req)
      (let ((u (set-status c))
            (u
              (fold (fn (u p) (match p ((Pair k v) (set-header k v)))) unit hs))
            (u (fold (fn (u b) (write b)) unit xs)))
        (if fin (http.finish) unit)))))
