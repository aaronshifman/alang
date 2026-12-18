(namespace fmt)
(def fmt-thousands : (-> Int (! [exn] String))
  (fn (n)
    (let ((g
            (join ","
              (reverse
                (map (fn (c) (from-chars (reverse c)))
                  (chunks 3 (reverse (chars (magnitude n)))))))))
      (if (< n 0) (string-append "-" g) g))))
