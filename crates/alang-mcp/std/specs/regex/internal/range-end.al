(namespace regex.internal)
(spec range-end : (-> (List (Pair Int Int))
                    (! [] (Option (Pair Int (Pair Int (List (Pair Int Int)))))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (range-end (tail-of "é-zx" 1))
            (Some (Pair 3 (Pair 122 (tail-of "é-zx" 3)))))
          (Cons (eq (range-end (scalars "-]")) (None))
            (Cons (eq (range-end (scalars "-")) (None))
              (Cons (eq (range-end (scalars "z-")) (None))
                (Cons (eq (range-end (Nil)) (None)) (Nil))))))))))
