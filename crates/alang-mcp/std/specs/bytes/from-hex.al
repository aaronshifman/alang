(namespace bytes)
(spec from-hex : (-> String (! [exn] (Option Bytes)))
  (prop canonical
    (fn (s)
      (match (from-hex s)
        ((None) true)
        ((Some b) (eq (to-hex b) (ascii-lower s))))))
  (prop example (fn () (eq (from-hex "00FFaB9e") (Some #x"00ffab9e"))))
  (prop rejects
    (fn ()
      (all (fn (s) (eq (from-hex s) (None)))
        (Cons "0"
          (Cons "0g"
            (Cons "g0"
              (Cons " 00"
                (Cons "000"
                  (Cons "éé"
                    (Cons "0é"
                      (Cons "é0" (Cons "00:0" (Cons "0/" (Nil))))))))))))))
  (prop round-trip (fn (b) (eq (from-hex (to-hex b)) (Some b))))
  (prop upper (fn (b) (eq (from-hex (ascii-upper (to-hex b))) (Some b)))))
