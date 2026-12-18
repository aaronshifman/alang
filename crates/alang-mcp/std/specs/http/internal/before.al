(namespace http.internal)
(spec before : (-> String String (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair (Pair s sep) r) (eq (before s sep) r))))
        (Cons (Pair (Pair "a#b#c" "#") "a")
          (Cons (Pair (Pair "abc" "#") "abc")
            (Cons (Pair (Pair "" "#") "")
              (Cons (Pair (Pair "#a" "#") "")
                (Cons (Pair (Pair "a::b" "::") "a") (Nil)))))))))
  (prop prefix
    (fn (a b)
      (let ((x (replace "#" "" a)))
        (eq (before (string-append x (string-append "#" b)) "#") x)))))
