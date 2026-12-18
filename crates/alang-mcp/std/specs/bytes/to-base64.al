(namespace bytes)
(spec to-base64 : (-> Bytes (! [exn] String))
  (prop appends
    (fn (a b)
      (let ((a3 (bytes-concat (Cons a (Cons a (Cons a (Nil)))))))
        (eq (to-base64 (bytes-append a3 b))
          (string-append (to-base64 a3) (to-base64 b))))))
  (prop every-byte
    (fn ()
      (all (fn (b) (eq (from-base64 (to-base64 b)) (Some b))) (every-offset))))
  (prop every-char (fn () (eq (to-base64 alphabet-bytes) alphabet)))
  (prop length
    (fn (b)
      (eq (string-length (to-base64 b)) (* 4 (/ (+ (bytes-length b) 2) 3)))))
  (prop rfc4648
    (fn ()
      (eq
        (map to-base64
          (Cons #x""
            (Cons #x"66"
              (Cons #x"666f"
                (Cons #x"666f6f"
                  (Cons #x"666f6f62"
                    (Cons #x"666f6f6261"
                      (Cons #x"666f6f626172" (Cons #x"00ff10" (Nil))))))))))
        (Cons ""
          (Cons "Zg=="
            (Cons "Zm8="
              (Cons "Zm9v"
                (Cons "Zm9vYg=="
                  (Cons "Zm9vYmE="
                    (Cons "Zm9vYmFy" (Cons "AP8Q" (Nil))))))))))))
  (prop tails
    (fn ()
      (eq
        (map to-base64
          (Cons #x"ff" (Cons #x"ffff" (Cons #x"ffffff" (Cons #x"fbff" (Nil))))))
        (Cons "/w==" (Cons "//8=" (Cons "////" (Cons "+/8=" (Nil)))))))))
