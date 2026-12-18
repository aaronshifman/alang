(namespace http.internal)
(def release
  (fn (cl k s keep)
    (match cl
      ((HttpClient _ _ _ n m)
        (if keep
          (match (with-mutex (fn (xs) (put-idle xs k s n)) m)
            ((Some x) (stream-close x))
            ((None) unit))
          (stream-close s))))))
