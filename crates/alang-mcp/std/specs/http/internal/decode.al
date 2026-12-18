(namespace http.internal)
(spec decode : (-> Bytes (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair b r) (eq (decode b) r))))
        (Cons (Pair #x"" "")
          (Cons (Pair #x"61" "a")
            (Cons (Pair #x"c3a9" "é")
              (Cons (Pair #x"e9" "é")
                (Cons (Pair #x"41c3" "AÃ")
                  (Cons
                    (Pair #x"00ff"
                      (from-chars
                        (Cons (int->char 0) (Cons (int->char 255) (Nil)))))
                    (Nil))))))))))
  (prop utf8 (fn (s) (eq (decode (string->bytes s)) s))))
