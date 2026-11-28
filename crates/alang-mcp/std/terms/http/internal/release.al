(namespace http.internal)
(def release (fn (cl k c keep) (match cl ((HttpClient _ _ n m) (if keep (match (with-mutex m (fn (xs) (put-idle xs k c n))) ((Some x) (tcp-close x)) ((None) unit)) (tcp-close c))))))
