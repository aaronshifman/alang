(namespace net.internal)
(spec join : (-> (List Bytes) (! [div] Bytes))
  (prop concat (fn (bs) (eq (join bs) (concat bs))))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair bs r) (eq (join bs) r))))
        (Cons (Pair (Nil) #x"")
          (Cons (Pair (Cons #x"61" (Nil)) #x"61")
            (Cons
              (Pair (Cons #x"61" (Cons #x"" (Cons #x"6263" (Nil)))) #x"616263")
              (Cons
                (Pair
                  (Cons #x"01"
                    (Cons #x"02"
                      (Cons #x"03" (Cons #x"04" (Cons #x"05" (Nil))))))
                  #x"0102030405")
                (Nil)))))))))
