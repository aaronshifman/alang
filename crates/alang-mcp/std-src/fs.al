; std.fs: the file system as an effect. Fs's operations mirror the file builtins (read-file,
; read-file-bytes, write-file, write-file-bytes, append-file, list-dir, file-info), except that
; fs-list gives a sorted List, not an Array. with-real-fs runs them with the builtins at a
; program's edge; with-memory-fs runs them over an in-memory map, purely, so code over Fs gets
; properties. The functions below perform Fs, so they run under either handler.
(namespace std.fs)
(use std.list)
(use std.string)
(use std.path)
(use std.array)
(use std.map)
(use std.option)

; ---------------------------------------------------------------- Fs

(effect Fs
  (fs-read : (-> String (Result String IoError)))
  (fs-read-bytes : (-> String (Result Bytes IoError)))
  (fs-write : (-> String String (Result Unit IoError)))
  (fs-write-bytes : (-> Bytes String (Result Unit IoError)))
  (fs-append : (-> String String (Result Unit IoError)))
  (fs-list : (-> String (Result (List String) IoError)))
  (fs-info : (-> String (Result FileInfo IoError)))
  (law write-read (fn (s p) (match (fs-write s p)
    ((Ok _) (eq (fs-read p) (Ok s)))
    ((Err _) true))))
  (law append-read (fn (s t p) (match (fs-write s p)
    ((Ok _) (match (fs-append t p)
      ((Ok _) (eq (fs-read p) (Ok (string-append s t))))
      ((Err _) false)))
    ((Err _) true))))
  (law list-after-write (fn (s i) (let ((n (string-append "f" (show i))))
    (match (fs-write s (string-append "d/" n))
      ((Ok _) (match (fs-list "d") ((Ok ns) (any (fn (m) (eq m n)) ns)) ((Err _) false)))
      ((Err _) true))))))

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

; ---------------------------------------------------------------- with-real-fs

(def with-real-fs : (forall (a e) (-> (-> Unit (! [io st exn Fs | e] a)) (! [io st exn | e] a))) (fn (th) (handle (th unit)
  (fs-read (p k) (k (read-file p)))
  (fs-read-bytes (p k) (k (read-file-bytes p)))
  (fs-write (s p k) (k (write-file s p)))
  (fs-write-bytes (b p k) (k (write-file-bytes b p)))
  (fs-append (s p k) (k (append-file s p)))
  ; Read with array-get rather than array-to-list: a String read from the heap is no function,
  ; so it has no div (array-to-list, over any element type, has).
  (fs-list (p k) (k (match (list-dir p)
    ((Ok a) (Ok (sort (map (fn (i) (array-get i a)) (range 0 (array-length a))))))
    ((Err e) (Err e)))))
  (fs-info (p k) (k (file-info p))))))

; ---------------------------------------------------------------- with-memory-fs

; The model is a Map from path-normalize'd paths to the bytes of the files; directories are
; implicit (see the notes on with-memory-fs).

; The first component of a relative path ("a" for "a/b").
(def internal.first-seg (fn (s) (match (split "/" s) ((Cons x _) x) ((Nil) s))))

; The rest of key k after directory d (both normalized), when k lies strictly under d. Under
; "." lie the relative keys that do not climb out of it (not "..", "../x").
(def internal.below (fn (d k)
  (if (eq d ".")
      (if (starts-with "/" k) (None) (if (eq (internal.first-seg k) "..") (None) (Some k)))
      (let ((u (internal.under d)))
        (if (starts-with u k)
            (if (eq k u) (None) (Some (substring (string-length u) (string-length k) k)))
            (None))))))

; Whether normalized q is a directory of fs: the root ("/" or "."), or holding a file.
(def internal.is-dir (fn (q fs)
  (if (eq q "/") true (if (eq q ".") true (any (fn (k) (is-some (internal.below q k))) (map-keys fs))))))

; Whether normalized q lies under a file of fs (writing there fails, as under a real file).
(def internal.under-file (fn (q fs) (any (fn (k) (is-some (internal.below k q))) (map-keys fs))))

; The names directly under directory d, sorted.
(def internal.children : (forall (a) (-> String (Map String a) (! [exn] (List String)))) (fn (d fs)
  (dedup (sort (concat-map (fn (k) (match (internal.below d k)
                                     ((Some r) (Cons (internal.first-seg r) (Nil)))
                                     ((None) (Nil))))
                           (map-keys fs))))))

(def internal.mem-read : (forall (a) (-> String (Map String a) (! [exn] (Result a IoError)))) (fn (p fs) (let ((q (path-normalize p))) (match (map-get q fs)
  ((Some b) (Ok b))
  ((None) (if (internal.is-dir q fs) (Err (IsDirectory)) (Err (NotFound))))))))

; (Pair result fs2): bytes b written to p, unless p is a directory or lies under a file.
(def internal.mem-write : (forall (a) (-> a String (Map String a) (! [exn] (Pair (Result Unit IoError) (Map String a))))) (fn (b p fs) (let ((q (path-normalize p)))
  (if (internal.is-dir q fs) (Pair (Err (IsDirectory)) fs)
    (if (internal.under-file q fs) (Pair (Err (Other "not a directory")) fs)
      (Pair (Ok unit) (map-put q b fs)))))))

(def internal.mem-list (fn (p fs) (let ((q (path-normalize p)))
  (if (map-has q fs) (Err (Other "not a directory"))
    (if (internal.is-dir q fs) (Ok (internal.children q fs)) (Err (NotFound)))))))

(def internal.mem-info (fn (p fs) (let ((q (path-normalize p))) (match (map-get q fs)
  ((Some b) (Ok (FileInfo (bytes-length b) false 0)))
  ((None) (if (internal.is-dir q fs) (Ok (FileInfo 0 true 0)) (Err (NotFound))))))))

(def with-memory-fs : (forall (a e) (-> (-> Unit (! [exn Fs | e] a)) (! [exn | e] a))) (fn (th) ((handle (th unit)
  (fs-read (p k) (fn (fs) ((k (match (internal.mem-read p fs)
    ((Ok b) (match (bytes->string b) ((Some s) (Ok s)) ((None) (Err (Other "invalid utf-8")))))
    ((Err e) (Err e)))) fs)))
  (fs-read-bytes (p k) (fn (fs) ((k (internal.mem-read p fs)) fs)))
  (fs-write (s p k) (fn (fs) (match (internal.mem-write (string->bytes s) p fs) ((Pair r fs2) ((k r) fs2)))))
  (fs-write-bytes (b p k) (fn (fs) (match (internal.mem-write b p fs) ((Pair r fs2) ((k r) fs2)))))
  (fs-append (s p k) (fn (fs)
    (let ((old (match (map-get (path-normalize p) fs) ((Some b) b) ((None) (string->bytes "")))))
      (match (internal.mem-write (bytes-append old (string->bytes s)) p fs) ((Pair r fs2) ((k r) fs2))))))
  (fs-list (p k) (fn (fs) ((k (internal.mem-list p fs)) fs)))
  (fs-info (p k) (fn (fs) ((k (internal.mem-info p fs)) fs)))
  (return (x) (fn (fs) x)))
  map-empty)))

(conforms with-memory-fs Fs)

; What with-memory-fs's notes say, by example: the conformance rows pass whenever a write fails,
; so this law is what mutates the model's internals (LAW_TARGETS). Paths are normalized; "/" and
; "." are directories even when empty; "." holds the relative paths that do not climb out of it;
; "dz" is not under "d".
(law memory-fs-examples (fn ()
  (if (eq (with-memory-fs (fn () (Pair (fs-list "/") (fs-list ".")))) (Pair (Ok (Nil)) (Ok (Nil))))
      (with-memory-fs (fn () (let ((w1 (fs-write "x" "d/a"))
                                   (w2 (fs-write "n" "./d//n"))
                                   (w3 (fs-write "" "d/s/t"))
                                   (w4 (fs-write "hello" "e"))
                                   (w5 (fs-write-bytes #x"0102" "/r/b"))
                                   (w6 (fs-write "" "../up"))
                                   (w7 (fs-write "" "dz")))
        (all (fn (b) b)
          (Cons (eq (fs-read "./d//a") (Ok "x"))
          (Cons (eq (fs-read "d/n") (Ok "n"))
          (Cons (eq (fs-read "../up") (Ok ""))
          (Cons (eq (fs-read "./d") (Err (IsDirectory)))
          (Cons (eq (fs-read "nope") (Err (NotFound)))
          (Cons (eq (fs-write "y" "./d") (Err (IsDirectory)))
          (Cons (eq (fs-write "y" "./d/a/z") (Err (Other "not a directory")))
          (Cons (eq (fs-list ".") (Ok (Cons "d" (Cons "dz" (Cons "e" (Nil))))))
          (Cons (eq (fs-list "/") (Ok (Cons "r" (Nil))))
          (Cons (eq (fs-list "/r") (Ok (Cons "b" (Nil))))
          (Cons (eq (fs-list "./d/") (Ok (Cons "a" (Cons "n" (Cons "s" (Nil))))))
          (Cons (eq (fs-list "./d/a") (Err (Other "not a directory")))
          (Cons (eq (fs-list "zz") (Err (NotFound)))
          (Cons (eq (fs-info "./e") (Ok (FileInfo 5 false 0)))
          (Cons (eq (fs-info "/r/b") (Ok (FileInfo 2 false 0)))
          (Cons (eq (fs-info "./d") (Ok (FileInfo 0 true 0)))
          (Cons (eq (fs-info "zz") (Err (NotFound)))
          (Nil))))))))))))))))))))))
      false)))

; ---------------------------------------------------------------- reading and writing

; The specs sequence with (let ((w A)) B), not (do A B), which (let ((_ A)) B) also prints as:
; std's sources use none of Y1's keywords, so migrate's check for them never stops at std.

; Whether read-lines gives line x back after write-lines: no \n in it, no trailing \r.
(def internal.plain-line (fn (x) (if (contains "\n" x) false (if (ends-with "\r" x) false true))))

(spec read-lines : (-> String (! [Fs exn] (Result (List String) IoError)))
  (prop missing (fn () (eq (with-memory-fs (fn () (read-lines "nope"))) (Err (NotFound)))))
  (prop directory (fn () (eq (with-memory-fs (fn () (let ((w (fs-write "" "d/f"))) (read-lines "d"))))
    (Err (IsDirectory)))))
  (prop splits (fn (s) (eq (with-memory-fs (fn () (let ((w (fs-write s "f"))) (read-lines "f")))) (Ok (lines s))))))
(def read-lines : (-> String (! [Fs exn] (Result (List String) IoError))) (fn (p) (match (fs-read p)
  ((Ok s) (Ok (lines s)))
  ((Err e) (Err e)))))

(spec write-lines : (-> (List String) String (! [Fs] (Result Unit IoError)))
  (prop reads-back (fn (xs) (if (all internal.plain-line xs)
    (eq (with-memory-fs (fn () (let ((w (write-lines xs "f"))) (read-lines "f")))) (Ok xs))
    true)))
  (prop text (fn (xs) (eq (with-memory-fs (fn () (let ((w (write-lines xs "f"))) (fs-read "f")))) (Ok (unlines xs))))))
(def write-lines : (-> (List String) String (! [Fs] (Result Unit IoError))) (fn (xs p) (fs-write (unlines xs) p)))

(spec append-lines : (-> (List String) String (! [Fs] (Result Unit IoError)))
  (prop appends (fn (xs ys) (if (all internal.plain-line (append xs ys))
    (eq (with-memory-fs (fn () (let ((w (write-lines xs "f")) (a (append-lines ys "f"))) (read-lines "f"))))
        (Ok (append xs ys)))
    true)))
  (prop creates (fn (xs) (eq (with-memory-fs (fn () (let ((w (append-lines xs "f"))) (fs-read "f")))) (Ok (unlines xs))))))
(def append-lines : (-> (List String) String (! [Fs] (Result Unit IoError))) (fn (xs p) (fs-append (unlines xs) p)))

(spec read-file-string : (-> String (! [Fs] (Result String String)))
  (prop reads (fn (s) (eq (with-memory-fs (fn () (let ((w (fs-write s "f"))) (read-file-string "f")))) (Ok s))))
  (prop missing (fn (i) (let ((p (string-append "f" (show i))))
    (eq (with-memory-fs (fn () (read-file-string p))) (Err (io-error-message p (NotFound))))))))
(def read-file-string : (-> String (! [Fs] (Result String String))) (fn (p) (match (fs-read p)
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
; walk order. A name that fs-list gave but fs-info reports as NotFound (a dangling symlink,
; or a file removed meanwhile) counts as a non-directory, as in Python's os.walk. Any other
; fs-list or fs-info error stops the walk, paired with the path that failed. It recurses on
; paths, not on structure, so it has div: termination rests on the file system (a symlink
; cycle ends in an ELOOP error), which the checker cannot see.
(def internal.walk (fn (dir acc) (match (fs-list dir)
  ((Err e) (Err (Pair dir e)))
  ((Ok names) (internal.entries (internal.under dir) names acc)))))
(def internal.entries (fn (base names acc) (match names
  ((Nil) (Ok acc))
  ((Cons n rest) (let ((p (string-append base n)))
    (match (fs-info p)
      ((Err (NotFound)) (internal.entries base rest (Cons p acc)))
      ((Err e) (Err (Pair p e)))
      ((Ok (FileInfo _ is-dir _))
        (if is-dir
            (match (internal.walk p acc)
              ((Err e) (Err e))
              ((Ok acc2) (internal.entries base rest acc2)))
            (internal.entries base rest (Cons p acc))))))))))

; Writes "" to each of ps, in order (walk-dir's spec builds its trees with it).
(def internal.touch-all (fn (ps) (fold (fn (_ p) (fs-write "" p)) (Ok unit) ps)))

(spec walk-dir : (-> String (! [Fs exn div] (Result (List String) (Pair String IoError))))
  (prop lists-every-file (fn (ns) (let ((ps (dedup (sort (map (fn (i) (string-append (if (< i 0) "t/s/f" "t/f") (show i))) ns)))))
    (eq (with-memory-fs (fn () (let ((w (internal.touch-all ps))) (walk-dir "t"))))
        (if (eq ps (Nil)) (Err (Pair "t" (NotFound))) (Ok ps))))))
  (prop a-file (fn () (eq (with-memory-fs (fn () (let ((w (fs-write "" "f"))) (walk-dir "f"))))
    (Err (Pair "f" (Other "not a directory")))))))
(def walk-dir : (-> String (! [Fs exn div] (Result (List String) (Pair String IoError)))) (fn (dir) (match (internal.walk dir (Nil))
  ((Err e) (Err e))
  ((Ok ps) (Ok (sort ps))))))

; walk-dir's spec again, as a law: walk-dir only hands internal.walk's result on sorted, so no
; mutant of its own fits (NO_MUTANTS), and the walk itself, internal.walk and internal.entries,
; is mutated under this law and walk-reports-errors (LAW_TARGETS).
(law walk-lists-every-file (fn (ns)
  (if (eq (with-memory-fs (fn () (let ((w (fs-write "" "f"))) (walk-dir "f"))))
          (Err (Pair "f" (Other "not a directory"))))
      (let ((ps (dedup (sort (map (fn (i) (string-append (if (< i 0) "t/s/f" "t/f") (show i))) ns)))))
        (eq (with-memory-fs (fn () (let ((w (internal.touch-all ps))) (walk-dir "t"))))
            (if (eq ps (Nil)) (Err (Pair "t" (NotFound))) (Ok ps))))
      false)))

; The walk under a stub Fs that gives what with-memory-fs never does: a listed name that
; fs-info reports NotFound (t/a, listed as a file), an entry after a directory (t/c), an fs-info
; error (u/a) and an fs-list error below the top (v/s).
(law walk-reports-errors (fn ()
  (eq (handle (Cons (walk-dir "t") (Cons (walk-dir "u") (Cons (walk-dir "v") (Nil))))
        (fs-read (p k) (k (Err (NotFound))))
        (fs-read-bytes (p k) (k (Err (NotFound))))
        (fs-write (s p k) (k (Err (NotFound))))
        (fs-write-bytes (b p k) (k (Err (NotFound))))
        (fs-append (s p k) (k (Err (NotFound))))
        (fs-list (p k) (k (if (eq p "t") (Ok (Cons "a" (Cons "b" (Cons "c" (Nil)))))
                           (if (eq p "t/b") (Ok (Cons "x" (Nil)))
                           (if (eq p "u") (Ok (Cons "a" (Cons "b" (Nil))))
                           (if (eq p "v") (Ok (Cons "s" (Nil)))
                           (Err (PermissionDenied))))))))
        (fs-info (p k) (k (if (eq p "t/a") (Err (NotFound))
                           (if (eq p "u/a") (Err (PermissionDenied))
                           (if (eq p "t/b") (Ok (FileInfo 0 true 0))
                           (if (eq p "v/s") (Ok (FileInfo 0 true 0))
                           (Ok (FileInfo 0 false 0)))))))))
      (Cons (Ok (Cons "t/a" (Cons "t/b/x" (Cons "t/c" (Nil)))))
      (Cons (Err (Pair "u/a" (PermissionDenied)))
      (Cons (Err (Pair "v/s" (PermissionDenied)))
      (Nil)))))))
