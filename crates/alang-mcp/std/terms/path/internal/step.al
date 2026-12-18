(namespace path.internal)
(def step
  (fn (n c)
    (if (eq c "")
      n
      (if (eq c ".")
        n
        (if (eq c "..")
          (if (eq n "/")
            n
            (if (eq n ".")
              ".."
              (if (eq (path-name n) "..")
                (path-join n "..")
                (unwrap-or "." (path-parent n)))))
          (if (eq n ".") c (path-join n c)))))))
