(namespace fmt)
(spec fmt-template! : (-> String (List String) (! [exn] String))
  (prop agrees
    (fn (ps a)
      (let ((args (map (fn (p) (string-append "<" p)) ps)))
        (eq (fmt-template! (join "{}" (map escape (Cons a ps))) args)
          (fill-model (Cons a ps) args)))))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (fmt-template! "{}/{}" (Cons "a" (Cons "b" (Nil)))) "a/b")
          (Cons
            (eq (catch-fault (fn () (fmt-template! "{} {}" (Cons "x" (Nil)))))
              (Err
                (Pair "eval.panic"
                  "fmt-template!: more holes than arguments at byte 3")))
            (Cons
              (eq (catch-fault (fn () (fmt-template! "}" (Nil))))
                (Err
                  (Pair "eval.panic"
                    "fmt-template!: a } must be doubled: }} at byte 0")))
              (Nil))))))))
