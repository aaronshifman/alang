(namespace net)
(def addr-show : (-> Addr (! [exn] String)) (fn (a) (match a ((NetAddr h p) (let ((hp (string-append ":" (from-int p)))) (match (string-find ":" h) ((Some _) (string-append "[" (string-append h (string-append "]" hp)))) ((None) (string-append h hp))))))))
