(namespace http.internal)
(spec scheme : (-> Url (! [] String))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair u s) (eq (scheme u) s))))
        (Cons (Pair (HttpUrl "h" 443 "/" "") "http")
          (Cons (Pair (HttpsUrl "h" 80 "/" "") "https") (Nil)))))))
