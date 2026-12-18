(namespace http.internal)
(def seg-problem : (-> (List Seg) (! [exn] (Option String)))
  (fn (segs)
    (let ((names
            (concat-map
              (fn (s)
                (match s
                  ((Lit _) (Nil))
                  ((Param n) (Cons n (Nil)))
                  ((Rest n) (Cons n (Nil)))))
              segs)))
      (if (any (fn (n) (eq n "")) names)
        (Some "a parameter has no name")
        (match (find (fn (s) (match s ((Rest _) true) (_ false)))
                 (take (- (length segs) 1) segs))
          ((Some (Rest n))
            (Some
              (string-append "*" (string-append n " is not the last segment"))))
          (_
            (option-map (fn (n) (string-append "two parameters are named " n))
              (find (fn (n) (> (length (filter (fn (m) (eq m n)) names)) 1))
                names))))))))
