(namespace regex.internal)
(spec after : (-> String Int Int (! [exn] Int))
  (prop examples
    (fn ()
      (eq
        (map (fn (i) (after "aé😀" 7 i))
          (Cons 0 (Cons 1 (Cons 3 (Cons 7 (Cons 8 (Nil)))))))
        (Cons 1 (Cons 3 (Cons 7 (Cons 8 (Cons 9 (Nil))))))))))
