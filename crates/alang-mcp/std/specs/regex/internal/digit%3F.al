(namespace regex.internal)
(spec digit? : (-> Int (! [] Bool))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (not (digit? 47))
          (Cons (digit? 48)
            (Cons (digit? 57) (Cons (not (digit? 58)) (Nil)))))))))
