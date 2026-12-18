(namespace string)
(spec replace : (-> String String String (! [exn] String))
  (prop empty-old (fn (s new) (eq (replace "" new s) s)))
  (prop examples
    (fn ()
      (if (eq (replace "." "::" "a.b.c") "a::b::c")
        (if (eq (replace "aa" "b" "aaa") "ba")
          (eq (replace "é" "" "héhé") "hh")
          false)
        false)))
  (prop is-split-join
    (fn (s old new) (eq (replace old new s) (join new (split old s)))))
  (prop planted
    (fn (a old b new)
      (let ((s (string-append a (string-append old b))))
        (eq (replace old new s) (join new (split old s)))))))
