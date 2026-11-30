; std.path: POSIX path strings, `/` only. Pure string functions: nothing here touches the file
; system, so ".." is resolved textually (a symlink is not followed).
(namespace std.path)
(use std.list)
(use std.option)
(use std.string)

; ---------------------------------------------------------------- generated paths

; Properties build paths from this fixed alphabet of components: plain names, names with an
; extension, a hidden name, a trailing dot, a wide char, ".", ".." and "" (which makes "//"
; and trailing slashes).
(def internal.seg (fn (n)
  (unwrap-or ""
             (nth (% (if (< n 0) (- -1 n) n) 8)
                  (Cons "a" (Cons "b.c" (Cons ".d" (Cons "e." (Cons "é" (Cons "." (Cons ".." (Cons "" (Nil)))))))))))))
; s as one component: its slashes become _.
(def internal.name (fn (s) (replace "/" "_" s)))
; s as one component without dots.
(def internal.plain (fn (s) (replace "." "_" (internal.name s))))
; xs without its leading "" elements. The generated properties share it (internal.path uses
; it), so the example-only law parts-examples is what checks it (LAW_TARGETS).
(def internal.drop-empty (fn (xs) (match xs ((Cons "" r) (internal.drop-empty r)) (_ xs))))
; The path of the components ns picks: absolute (a leading /) when abs, else without leading
; "" components (which would make it absolute).
(def internal.path (fn (abs ns) (let ((segs (map internal.seg ns)))
  (if abs (string-append "/" (join "/" segs)) (join "/" (internal.drop-empty segs))))))

; ---------------------------------------------------------------- path-join

(spec path-join : (-> String String (! [exn] String))
  (prop absolute (fn (a b) (eq (path-join a (string-append "/" b)) (string-append "/" b))))
  (prop empty-left (fn (b) (eq (path-join "" b) b)))
  (prop empty-right (fn (a) (eq (path-join a "") a)))
  (prop slash (fn (a n) (let ((b (internal.name n))) (if (eq b "") true
    (eq (path-join (string-append a "/") b) (string-append a (string-append "/" b)))))))
  (prop inserts (fn (m n) (let ((a (internal.name m)) (b (internal.name n))) (if (eq a "") true (if (eq b "") true
    (eq (path-join a b) (string-append a (string-append "/" b))))))))
  (prop ends (fn (abs ns n) (let ((b (internal.name n))) (ends-with b (path-join (internal.path abs ns) b)))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair a b) r) (eq (path-join a b) r))))
    (Cons (Pair (Pair "a" "b") "a/b") (Cons (Pair (Pair "a/" "b") "a/b") (Cons (Pair (Pair "/" "b") "/b")
    (Cons (Pair (Pair "a" "/b") "/b") (Cons (Pair (Pair "" "b") "b") (Cons (Pair (Pair "a" "") "a")
    (Cons (Pair (Pair "" "") "") (Cons (Pair (Pair "a//" "b") "a//b") (Nil)))))))))))))
(def path-join : (-> String String (! [exn] String)) (fn (a b)
  (if (starts-with "/" b) b
    (if (eq a "") b
      (if (eq b "") a
        (if (ends-with "/" a) (string-append a b) (string-append a (string-append "/" b))))))))

; ---------------------------------------------------------------- path-name, path-parent

(spec path-name : (-> String (! [exn] String))
  (prop last (fn (abs ns m) (let ((n (internal.name m)))
    (if (eq n "") true (eq (path-name (path-join (internal.path abs ns) n)) n)))))
  (prop trailing (fn (abs ns) (let ((p (internal.path abs ns)))
    (eq (path-name (string-append p "/")) (path-name p)))))
  (prop no-slash (fn (m) (let ((n (internal.name m))) (eq (path-name n) n))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (path-name s) r))))
    (Cons (Pair "/" "") (Cons (Pair "" "") (Cons (Pair "a/b" "b") (Cons (Pair "a/b//" "b")
    (Cons (Pair "/a" "a") (Cons (Pair "//" "") (Cons (Pair "a/../." ".") (Nil))))))))))))
; The components of s, last first, with the empty ones that trailing slashes make dropped.
(def internal.rev-parts (fn (s) (internal.drop-empty (reverse (split "/" s)))))
(def path-name : (-> String (! [exn] String)) (fn (s) (match (internal.rev-parts s) ((Nil) "") ((Cons n _) n))))

(spec path-parent : (-> String (! [exn] (Option String)))
  (prop child (fn (l m) (let ((a (internal.name l)) (n (internal.name m))) (if (eq a "") true (if (eq n "") true
    (eq (path-parent (string-append a (string-append "/" n))) (Some a)))))))
  (prop root-child (fn (m) (let ((n (internal.name m))) (if (eq n "") true
    (eq (path-parent (string-append "/" n)) (Some "/"))))))
  (prop no-slash (fn (m) (let ((n (internal.name m)))
    (if (eq (path-parent n) (None)) (eq (path-parent (string-append n "/")) (None)) false))))
  (prop prefix (fn (abs ns) (let ((p (internal.path abs ns)) (q (path-parent p)))
    (if (eq (path-parent (string-append p "/")) q)
        (match q ((Some r) (starts-with r p)) ((None) true))
        false))))
  (prop recombines (fn (abs ns) (let ((p (path-normalize (internal.path abs ns))))
    (match (path-parent p) ((Some q) (eq (path-join q (path-name p)) p)) ((None) true)))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (path-parent s) r))))
    (Cons (Pair "/" (None)) (Cons (Pair "" (None)) (Cons (Pair "a" (None)) (Cons (Pair "a/" (None))
    (Cons (Pair "/a" (Some "/")) (Cons (Pair "a/b" (Some "a")) (Cons (Pair "a/b/" (Some "a"))
    (Cons (Pair "a//b" (Some "a")) (Cons (Pair "//a" (Some "/")) (Cons (Pair "/x//y/z" (Some "/x//y"))
    (Nil)))))))))))))))
; Drops the name (the first of the reversed components), then the slashes before it: what is
; left is a prefix of s, or "" when only the root's slashes were left.
(def path-parent : (-> String (! [exn] (Option String))) (fn (s) (match (internal.rev-parts s)
  ((Cons _ (Cons q rest)) (match (internal.drop-empty (Cons q rest))
    ((Nil) (Some "/"))
    (kept (Some (join "/" (reverse kept))))))
  (_ (None)))))

; path-name and path-parent split the path in internal.rev-parts (and internal.drop-empty);
; the gate also mutates those under this law (LAW_TARGETS).
(law parts-examples (fn ()
  (if (all (fn (p) (match p ((Pair s r) (eq (path-name s) r))))
        (Cons (Pair "/" "") (Cons (Pair "a/b//" "b") (Cons (Pair "//x" "x") (Cons (Pair "é" "é") (Nil))))))
      (all (fn (p) (match p ((Pair s r) (eq (path-parent s) r))))
        (Cons (Pair "///" (None)) (Cons (Pair "a/" (None)) (Cons (Pair "//a//" (Some "/"))
        (Cons (Pair "x//y//z//" (Some "x//y")) (Cons (Pair "x/y" (Some "x")) (Nil)))))))
      false)))

; ---------------------------------------------------------------- path-ext

(spec path-ext : (-> String (! [exn] (Option String)))
  (prop ext (fn (abs ns m y) (let ((n (internal.name m)) (x (internal.plain y)))
    (if (eq n "") true (if (eq x "") true
      (eq (path-ext (path-join (internal.path abs ns) (string-append n (string-append "." x)))) (Some x)))))))
  (prop suffix (fn (abs ns) (let ((p (internal.path abs ns)))
    (match (path-ext p) ((Some e) (ends-with (string-append "." e) (path-name p))) ((None) true)))))
  (prop no-dot (fn (m) (let ((n (internal.plain m)))
    (if (eq n "") true (eq (path-ext (string-append "d.e/" n)) (None))))))
  (prop hidden (fn (m) (eq (path-ext (string-append "d.e/." (internal.plain m))) (None))))
  (prop trailing-dot (fn (m) (eq (path-ext (string-append (internal.name m) ".")) (None))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (path-ext s) r))))
    (Cons (Pair "a.txt" (Some "txt")) (Cons (Pair "a.tar.gz" (Some "gz")) (Cons (Pair "dir.d/a" (None))
    (Cons (Pair ".bashrc" (None)) (Cons (Pair "a." (None)) (Cons (Pair "..x" (Some "x"))
    (Cons (Pair "/x/b.c/" (Some "c")) (Cons (Pair "." (None)) (Cons (Pair ".." (None)) (Cons (Pair "" (None))
    (Nil)))))))))))))))
; The fields of the name between dots, last first: the extension is the last one, when there
; is a dot (more than one field), the extension is not empty, and the fields before it are not
; just the empty one in front of a leading dot.
(def path-ext : (-> String (! [exn] (Option String))) (fn (s) (match (reverse (split "." (path-name s)))
  ((Cons x before) (if (eq x "") (None)
    (match before ((Nil) (None)) ((Cons "" (Nil)) (None)) (_ (Some x)))))
  ((Nil) (None)))))

; ---------------------------------------------------------------- path-normalize

; One more component c after the normalized path n, normalized (the model path-normalize's
; spec checks it against, built from the other path functions).
(def internal.step (fn (n c)
  (if (eq c "") n
    (if (eq c ".") n
      (if (eq c "..")
          (if (eq n "/") n
            (if (eq n ".") ".."
              (if (eq (path-name n) "..") (path-join n "..") (unwrap-or "." (path-parent n)))))
          (if (eq n ".") c (path-join n c)))))))

(spec path-normalize : (-> String (! [exn] String))
  (prop step (fn (abs ns k) (let ((n (path-normalize (internal.path abs ns))))
    (eq (path-normalize (internal.path abs (append ns (Cons k (Nil))))) (internal.step n (internal.seg k))))))
  (prop idempotent (fn (abs ns) (let ((n (path-normalize (internal.path abs ns))))
    (if (eq (path-normalize n) n) (eq (starts-with "/" n) abs) false))))
  (prop names (fn (ns) (let ((n (path-normalize (internal.path false ns))))
    (eq (path-normalize (path-join n "x/..")) n))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (path-normalize s) r))))
    (Cons (Pair "" ".") (Cons (Pair "/" "/") (Cons (Pair "." ".") (Cons (Pair "./" ".")
    (Cons (Pair "a//b/./c/" "a/b/c") (Cons (Pair "/a/../.." "/") (Cons (Pair "/.." "/")
    (Cons (Pair "../a/../../b" "../../b") (Cons (Pair "a/.." ".") (Cons (Pair "a/b/../../.." "..")
    (Cons (Pair "//a/./b" "/a/b") (Cons (Pair "x/é/../y" "x/y")
    (Nil)))))))))))))))))
(def path-normalize : (-> String (! [exn] String)) (fn (s)
  (let ((abs (starts-with "/" s))
        (kept (fold (fn (acc c)
                      (if (eq c "") acc
                        (if (eq c ".") acc
                          (if (eq c "..")
                              (match acc
                                ((Cons top r) (if (eq top "..") (Cons ".." acc) r))
                                ((Nil) (if abs acc (Cons ".." acc))))
                              (Cons c acc)))))
                    (Nil) (split "/" s))))
    (let ((body (join "/" (reverse kept))))
      (if abs (string-append "/" body) (if (eq body "") "." body))))))
