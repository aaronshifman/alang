(namespace fs.internal)
(spec under : (-> String (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair d r) (eq (under d) r))))
        (Cons (Pair "" "")
          (Cons (Pair "a" "a/")
            (Cons (Pair "a/" "a/")
              (Cons (Pair "/" "/") (Cons (Pair "/x/y" "/x/y/") (Nil)))))))))
  (prop is-path-join
    (fn (d m b)
      (let ((d2 (if b (string-append d "/") d)) (n (replace "/" "_" m)))
        (if (eq n "")
          true
          (eq (string-append (under d2) n) (path-join d2 n)))))))
