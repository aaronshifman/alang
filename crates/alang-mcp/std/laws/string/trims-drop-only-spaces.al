(namespace string)
(law trims-drop-only-spaces
  (fn (a s b)
    (let ((t
            (string-append (char->string (solid a))
              (string-append s (char->string (solid b))))))
      (if (eq (trim-start (string-append (spaces) t)) t)
        (if (eq (trim-end (string-append t (spaces))) t)
          (if (eq (trim-start t) t) (eq (trim-end t) t) false)
          false)
        false))))
