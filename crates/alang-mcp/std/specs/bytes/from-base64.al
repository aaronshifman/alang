(namespace bytes)
(spec from-base64 : (-> String (! [exn] (Option Bytes)))
  (prop canonical
    (fn (s)
      (match (from-base64 s) ((None) true) ((Some b) (eq (to-base64 b) s)))))
  (prop every-byte
    (fn ()
      (all (fn (b) (eq (from-base64 (to-base64 b)) (Some b))) (every-offset))))
  (prop every-char (fn () (eq (from-base64 alphabet) (Some alphabet-bytes))))
  (prop rejects
    (fn ()
      (all (fn (s) (eq (from-base64 s) (None)))
        (Cons "Zg"
          (Cons "Zg="
            (Cons "Z==="
              (Cons "Zh=="
                (Cons "Zm9="
                  (Cons "Zm9v\n"
                    (Cons "Zm 9v"
                      (Cons "Zg==Zg=="
                        (Cons "=Zm9"
                          (Cons "Zm-v"
                            (Cons "Zm9vé==="
                              (Cons "Zm9vé=="
                                (Cons "Zm=v"
                                  (Cons "Zm9vZm=v"
                                    (Cons "Zm8=Zm9v"
                                      (Cons "Zm 9"
                                        (Cons "Zm9\n" (Nil)))))))))))))))))))))
  (prop rfc4648
    (fn ()
      (eq
        (map from-base64
          (Cons ""
            (Cons "Zg=="
              (Cons "Zm8="
                (Cons "Zm9v"
                  (Cons "Zm9vYg=="
                    (Cons "Zm9vYmE="
                      (Cons "Zm9vYmFy" (Cons "+/8=" (Nil))))))))))
        (Cons (Some #x"")
          (Cons (Some #x"66")
            (Cons (Some #x"666f")
              (Cons (Some #x"666f6f")
                (Cons (Some #x"666f6f62")
                  (Cons (Some #x"666f6f6261")
                    (Cons (Some #x"666f6f626172")
                      (Cons (Some #x"fbff") (Nil))))))))))))
  (prop round-trip (fn (b) (eq (from-base64 (to-base64 b)) (Some b)))))
