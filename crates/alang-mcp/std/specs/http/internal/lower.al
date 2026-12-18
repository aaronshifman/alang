(namespace http.internal)
(spec lower : (-> String (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair s r) (eq (lower s) r))))
        (Cons (Pair "" "")
          (Cons (Pair "AZaz09-@[`{" "azaz09-@[`{")
            (Cons (Pair "Content-LENGTH" "content-length")
              (Cons (Pair "ÉéX" "Ééx") (Nil)))))))))
