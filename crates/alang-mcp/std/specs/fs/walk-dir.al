(namespace fs)
(spec walk-dir : (-> String
                   (! [Fs exn div]
                     (Result (List String) (Pair String IoError))))
  (prop a-file
    (fn ()
      (eq (with-memory-fs (fn () (let ((w (fs-write "" "f"))) (walk-dir "f"))))
        (Err (Pair "f" (Other "not a directory"))))))
  (prop lists-every-file
    (fn (ns)
      (let ((ps
              (dedup
                (sort
                  (map
                    (fn (i) (string-append (if (< i 0) "t/s/f" "t/f") (show i)))
                    ns)))))
        (eq (with-memory-fs (fn () (let ((w (touch-all ps))) (walk-dir "t"))))
          (if (eq ps (Nil)) (Err (Pair "t" (NotFound))) (Ok ps)))))))
