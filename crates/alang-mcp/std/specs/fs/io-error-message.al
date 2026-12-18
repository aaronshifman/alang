(namespace fs)
(spec io-error-message : (-> String IoError (! [] String))
  (prop already-exists
    (fn (p)
      (eq (io-error-message p (AlreadyExists))
        (string-append p ": already exists"))))
  (prop examples
    (fn ()
      (all
        (fn (x) (match x ((Pair (Pair p e) r) (eq (io-error-message p e) r))))
        (Cons (Pair (Pair "a.txt" (NotFound)) "a.txt: not found")
          (Cons
            (Pair (Pair "/etc/x" (PermissionDenied))
              "/etc/x: permission denied")
            (Cons (Pair (Pair "d" (AlreadyExists)) "d: already exists")
              (Cons (Pair (Pair "d/" (IsDirectory)) "d/: is a directory")
                (Cons (Pair (Pair "f" (Other "disk full")) "f: disk full")
                  (Cons (Pair (Pair "" (Other "")) ": ") (Nil))))))))))
  (prop is-directory
    (fn (p)
      (eq (io-error-message p (IsDirectory))
        (string-append p ": is a directory"))))
  (prop not-found
    (fn (p)
      (eq (io-error-message p (NotFound)) (string-append p ": not found"))))
  (prop other
    (fn (p m)
      (eq (io-error-message p (Other m))
        (string-append p (string-append ": " m)))))
  (prop permission-denied
    (fn (p)
      (eq (io-error-message p (PermissionDenied))
        (string-append p ": permission denied"))))
  (prop prefix
    (fn (p e) (starts-with (string-append p ": ") (io-error-message p e)))))
