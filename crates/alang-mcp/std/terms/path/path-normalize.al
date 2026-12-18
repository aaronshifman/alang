(namespace path)
(def path-normalize : (-> String (! [exn] String))
  (fn (s)
    (let ((abs (starts-with "/" s))
          (kept
            (fold
              (fn (acc c)
                (if (eq c "")
                  acc
                  (if (eq c ".")
                    acc
                    (if (eq c "..")
                      (match acc
                        ((Cons top r) (if (eq top "..") (Cons ".." acc) r))
                        ((Nil) (if abs acc (Cons ".." acc))))
                      (Cons c acc)))))
              (Nil)
              (split "/" s))))
      (let ((body (join "/" (reverse kept))))
        (if abs (string-append "/" body) (if (eq body "") "." body))))))
