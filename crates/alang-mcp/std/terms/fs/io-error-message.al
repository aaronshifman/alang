(namespace fs)
(def io-error-message : (-> String IoError (! [] String))
  (fn (p e)
    (string-append p
      (string-append ": "
        (match e
          ((NotFound) "not found")
          ((PermissionDenied) "permission denied")
          ((AlreadyExists) "already exists")
          ((IsDirectory) "is a directory")
          ((Other m) m))))))
