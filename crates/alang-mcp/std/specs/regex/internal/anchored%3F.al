(namespace regex.internal)
(spec anchored? : (-> Ast (! [] Bool))
  (prop empty (fn () (not (anchored? (ACat (Nil))))))
  (prop examples
    (fn ()
      (eq
        (map
          (fn (p)
            (match (parse p) ((Ok (Pair a _)) (anchored? a)) ((Err _) false)))
          (Cons "^a"
            (Cons "(^a)b"
              (Cons "(?:^)b"
                (Cons "^"
                  (Cons "a^"
                    (Cons "^a|b"
                      (Cons "" (Cons "$" (Cons "\\b" (Cons "a" (Nil))))))))))))
        (Cons true
          (Cons true
            (Cons true
              (Cons true
                (Cons false
                  (Cons false
                    (Cons false
                      (Cons false (Cons false (Cons false (Nil)))))))))))))))
