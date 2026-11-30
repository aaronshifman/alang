; std.fs: thin io shells over the file builtins (read-file, write-file, append-file, list-dir,
; file-info). The shells do io, so they have no specs (each carries an `io-shell:` note saying
; which builtins it uses); the pure part, io-error-message, is specified.
(namespace std.fs)
(use std.list)
(use std.string)
(use std.path)
(use std.array)

; ---------------------------------------------------------------- io-error-message

(spec io-error-message : (-> String IoError (! [] String))
  (prop not-found (fn (p) (eq (io-error-message p (NotFound)) (string-append p ": not found"))))
  (prop permission-denied (fn (p)
    (eq (io-error-message p (PermissionDenied)) (string-append p ": permission denied"))))
  (prop already-exists (fn (p)
    (eq (io-error-message p (AlreadyExists)) (string-append p ": already exists"))))
  (prop is-directory (fn (p)
    (eq (io-error-message p (IsDirectory)) (string-append p ": is a directory"))))
  (prop other (fn (p m) (eq (io-error-message p (Other m)) (string-append p (string-append ": " m)))))
  (prop prefix (fn (p e) (starts-with (string-append p ": ") (io-error-message p e))))
  (prop examples (fn () (all (fn (x) (match x ((Pair (Pair p e) r) (eq (io-error-message p e) r))))
    (Cons (Pair (Pair "a.txt" (NotFound)) "a.txt: not found")
    (Cons (Pair (Pair "/etc/x" (PermissionDenied)) "/etc/x: permission denied")
    (Cons (Pair (Pair "d" (AlreadyExists)) "d: already exists")
    (Cons (Pair (Pair "d/" (IsDirectory)) "d/: is a directory")
    (Cons (Pair (Pair "f" (Other "disk full")) "f: disk full")
    (Cons (Pair (Pair "" (Other "")) ": ")
    (Nil)))))))))))
(def io-error-message : (-> String IoError (! [] String)) (fn (p e) (string-append p (string-append ": " (match e
  ((NotFound) "not found")
  ((PermissionDenied) "permission denied")
  ((AlreadyExists) "already exists")
  ((IsDirectory) "is a directory")
  ((Other m) m))))))

; ---------------------------------------------------------------- reading and writing

(def read-lines : (-> String (! [io exn] (Result (List String) IoError))) (fn (p) (match (read-file p)
  ((Ok s) (Ok (lines s)))
  ((Err e) (Err e)))))

(def write-lines : (-> (List String) String (! [io exn] (Result Unit IoError))) (fn (xs p) (write-file (unlines xs) p)))

(def append-lines : (-> (List String) String (! [io exn] (Result Unit IoError))) (fn (xs p) (append-file (unlines xs) p)))

(def read-file-string : (-> String (! [io exn] (Result String String))) (fn (p) (match (read-file p)
  ((Ok s) (Ok s))
  ((Err e) (Err (io-error-message p e))))))

; ---------------------------------------------------------------- walk-dir

; What walk-dir puts before each entry name of dir: (string-append (internal.under dir) n) is
; (path-join dir n) for every name a listing gives (not empty, no /), but path-join costs
; O(length of dir) per call (starts-with and ends-with read the whole string), so the walk
; pays that once per directory instead of once per entry.
(spec internal.under : (-> String (! [exn] String))
  (prop is-path-join (fn (d m b) (let ((d2 (if b (string-append d "/") d)) (n (replace "/" "_" m)))
    (if (eq n "") true (eq (string-append (internal.under d2) n) (path-join d2 n))))))
  (prop examples (fn () (all (fn (x) (match x ((Pair d r) (eq (internal.under d) r))))
    (Cons (Pair "" "") (Cons (Pair "a" "a/") (Cons (Pair "a/" "a/") (Cons (Pair "/" "/")
    (Cons (Pair "/x/y" "/x/y/") (Nil))))))))))
(def internal.under (fn (dir) (if (eq dir "") "" (if (ends-with "/" dir) dir (string-append dir "/")))))

; The non-directories under dir (a directory), path-joined to dir, prepended to acc in reverse
; walk order. A name that list-dir gave but file-info reports as NotFound (a dangling symlink,
; or a file removed meanwhile) counts as a non-directory, as in Python's os.walk. Any other
; list-dir or file-info error stops the walk, paired with the path that failed. It recurses on
; paths, not on structure, so it has div: termination rests on the file system (a symlink
; cycle ends in an ELOOP error), which the checker cannot see.
(def internal.walk (fn (dir acc) (match (list-dir dir)
  ((Err e) (Err (Pair dir e)))
  ((Ok names) (internal.entries (internal.under dir) (array-to-list names) acc)))))
(def internal.entries (fn (base names acc) (match names
  ((Nil) (Ok acc))
  ((Cons n rest) (let ((p (string-append base n)))
    (match (file-info p)
      ((Err (NotFound)) (internal.entries base rest (Cons p acc)))
      ((Err e) (Err (Pair p e)))
      ((Ok (FileInfo _ is-dir _))
        (if is-dir
            (match (internal.walk p acc)
              ((Err e) (Err e))
              ((Ok acc2) (internal.entries base rest acc2)))
            (internal.entries base rest (Cons p acc))))))))))

(def walk-dir : (-> String (! [io st exn div] (Result (List String) (Pair String IoError)))) (fn (dir) (match (internal.walk dir (Nil))
  ((Err e) (Err e))
  ((Ok ps) (Ok (sort ps))))))
