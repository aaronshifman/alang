(namespace http.internal)
(spec log-line : (-> String String Int Int (! [] String))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons (eq (log-line "GET" "/a" 200 3) "GET /a 200 3ms")
          (Cons
            (eq (log-line "DELETE" "/u/a%20b" 404 0) "DELETE /u/a%20b 404 0ms")
            (Cons (eq (log-line "POST" "/" 500 1250) "POST / 500 1250ms")
              (Nil))))))))
