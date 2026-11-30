; std.json: JSON values (RFC 8259), their accessors, printing and parsing. Json is transparent:
; every constructor value is valid JSON, and the constructors are the API. Integer literals are
; JInt (63-bit) and every other number JFloat (S5-2); an object is its ordered key list,
; duplicates kept (S5-3). Subject last (S1): `(json-get key j)`, `(json-at i j)`,
; `(json-pretty indent j)`.
(namespace std.json)
(use std.list)
(use std.string)
(use std.map)
(use std.option)
(use std.int)

(data Json (JNull) (JBool Bool) (JInt Int) (JFloat Float) (JStr String) (JArr (List Json)) (JObj (List (Pair String Json))))
; A byte offset into the parsed text (-1 for a print error) and the reason.
(data JsonError (JsonError Int String))

; ---------------------------------------------------------------- accessors

(spec json-get : (-> String Json (! [] (Option Json)))
  (prop last-wins (fn (kvs k v) (eq (json-get k (JObj (append kvs (Cons (Pair k v) (Nil))))) (Some v))))
  (prop missing (fn (kvs k) (if (any (fn (p) (match p ((Pair k2 _) (eq k2 k)))) kvs) true (eq (json-get k (JObj kvs)) (None)))))
  ; a later pair with another key doesn't hide the key's value.
  (prop other-keys-after (fn (kvs k v ys) (let ((rest (filter (fn (p) (match p ((Pair k2 _) (not (eq k2 k))))) ys)))
    (eq (json-get k (JObj (append kvs (Cons (Pair k v) rest)))) (Some v)))))
  (prop not-an-object (fn (j k) (match j ((JObj _) true) (_ (eq (json-get k j) (None))))))
  (prop example (fn () (eq (json-get "a" (JObj (Cons (Pair "a" (JInt 1)) (Cons (Pair "a" (JInt 2)) (Cons (Pair "b" (JInt 3)) (Nil))))))
    (Some (JInt 2))))))
(def json-get : (-> String Json (! [] (Option Json))) (fn (key j)
  (match j
    ((JObj kvs) (fold (fn (acc p) (match p ((Pair k v) (if (eq k key) (Some v) acc)))) (None) kvs))
    (_ (None)))))

(spec json-at : (-> Int Json (! [] (Option Json)))
  (prop is-nth (fn (xs i) (eq (json-at i (JArr xs)) (nth i xs))))
  (prop not-an-array (fn (j i) (match j ((JArr _) true) (_ (eq (json-at i j) (None))))))
  (prop example (fn () (let ((a (JArr (Cons (JInt 1) (Cons (JStr "b") (Nil))))))
    (eq (map (fn (i) (json-at i a)) (Cons -1 (Cons 0 (Cons 1 (Cons 2 (Nil))))))
        (Cons (None) (Cons (Some (JInt 1)) (Cons (Some (JStr "b")) (Cons (None) (Nil))))))))))
(def json-at : (-> Int Json (! [] (Option Json))) (fn (i j) (match j ((JArr xs) (nth i xs)) (_ (None)))))

(spec json-to-map : (-> Json (! [] (Option (Map String Json))))
  ; one entry per distinct key.
  (prop keys (fn (kvs) (eq (option-map map-keys (json-to-map (JObj kvs))) (Some (dedup (sort (map (fn (p) (match p ((Pair k _) k))) kvs)))))))
  (prop agrees-with-get (fn (kvs k) (eq (option-bind (fn (m) (map-get k m)) (json-to-map (JObj kvs))) (json-get k (JObj kvs)))))
  (prop not-an-object (fn (j) (match j ((JObj _) true) (_ (eq (json-to-map j) (None))))))
  (prop example (fn () (eq (option-map map-to-list (json-to-map (JObj (Cons (Pair "b" (JInt 1)) (Cons (Pair "a" (JNull)) (Cons (Pair "b" (JInt 2)) (Nil)))))))
    (Some (Cons (Pair "a" (JNull)) (Cons (Pair "b" (JInt 2)) (Nil))))))))
(def json-to-map : (-> Json (! [] (Option (Map String Json)))) (fn (j) (match j ((JObj kvs) (Some (map-from-list kvs))) (_ (None)))))

(spec json-str : (-> Json (! [] (Option String)))
  (prop str (fn (s) (eq (json-str (JStr s)) (Some s))))
  (prop other (fn (j) (match j ((JStr _) true) (_ (eq (json-str j) (None)))))))
(def json-str : (-> Json (! [] (Option String))) (fn (j) (match j ((JStr s) (Some s)) (_ (None)))))

(spec json-int : (-> Json (! [] (Option Int)))
  (prop int (fn (k) (eq (json-int (JInt k)) (Some k))))
  (prop not-a-float (fn (x) (eq (json-int (JFloat x)) (None))))
  (prop other (fn (j) (match j ((JInt _) true) (_ (eq (json-int j) (None)))))))
(def json-int : (-> Json (! [] (Option Int))) (fn (j) (match j ((JInt k) (Some k)) (_ (None)))))

(spec json-float : (-> Json (! [] (Option Float)))
  (prop float (fn (x) (eq (json-float (JFloat x)) (Some x))))
  (prop int (fn (k) (eq (json-float (JInt k)) (Some (int->float k)))))
  (prop other (fn (j) (match j ((JFloat _) true) ((JInt _) true) (_ (eq (json-float j) (None)))))))
(def json-float : (-> Json (! [] (Option Float))) (fn (j)
  (match j ((JFloat x) (Some x)) ((JInt k) (Some (int->float k))) (_ (None)))))

(spec json-bool : (-> Json (! [] (Option Bool)))
  (prop bool (fn (b) (eq (json-bool (JBool b)) (Some b))))
  (prop other (fn (j) (match j ((JBool _) true) (_ (eq (json-bool j) (None)))))))
(def json-bool : (-> Json (! [] (Option Bool))) (fn (j) (match j ((JBool b) (Some b)) (_ (None)))))

(spec json-arr : (-> Json (! [] (Option (List Json))))
  (prop arr (fn (xs) (eq (json-arr (JArr xs)) (Some xs))))
  (prop other (fn (j) (match j ((JArr _) true) (_ (eq (json-arr j) (None)))))))
(def json-arr : (-> Json (! [] (Option (List Json)))) (fn (j) (match j ((JArr xs) (Some xs)) (_ (None)))))

(spec json-obj : (-> Json (! [] (Option (List (Pair String Json)))))
  (prop obj (fn (kvs) (eq (json-obj (JObj kvs)) (Some kvs))))
  (prop other (fn (j) (match j ((JObj _) true) (_ (eq (json-obj j) (None)))))))
(def json-obj : (-> Json (! [] (Option (List (Pair String Json))))) (fn (j) (match j ((JObj kvs) (Some kvs)) (_ (None)))))

; ---------------------------------------------------------------- finiteness

; The path to the first non-finite JFloat in document order, as segments from j down ("[2]",
; ".x"), or none. Structural, and it builds segments only on the way back up from a find.
(spec internal.bad-path : (-> Json (! [exn] (Option (List String))))
  (prop leaf (fn (x) (eq (internal.bad-path (JFloat x)) (if (is-finite x) (None) (Some (Nil))))))
  (prop scalars (fn (b k s) (all (fn (j) (eq (internal.bad-path j) (None)))
    (Cons (JNull) (Cons (JBool b) (Cons (JInt k) (Cons (JStr s) (Cons (JArr (Nil)) (Cons (JObj (Nil)) (Nil))))))))))
  (prop object (fn (k a l b) (eq (internal.bad-path (JObj (Cons (Pair k a) (Cons (Pair l b) (Nil)))))
    (match (internal.bad-path a)
      ((Some p) (Some (Cons (internal.key-seg k) p)))
      ((None) (option-map (fn (p) (Cons (internal.key-seg l) p)) (internal.bad-path b)))))))
  (prop example (fn () (eq (internal.bad-path (JObj (Cons (Pair "a" (JArr (Cons (JFloat 1.0) (Nil))))
                                                (Cons (Pair "b" (JArr (Cons (JNull) (Cons (JObj (Cons (Pair "c" (JFloat #inf)) (Nil))) (Nil)))))
                                                (Cons (Pair "d" (JFloat #nan)) (Nil))))))
    (Some (Cons ".b" (Cons "[1]" (Cons ".c" (Nil))))))))
  (prop keys (fn () (eq (internal.bad-path (JObj (Cons (Pair "a.b" (JObj (Cons (Pair "" (JArr (Cons (JObj (Cons (Pair "q\"\n" (JFloat #inf)) (Nil))) (Nil)))) (Nil)))) (Nil))))
    (Some (Cons "[\"a.b\"]" (Cons "[\"\"]" (Cons "[0]" (Cons "[\"q\\\"\\n\"]" (Nil))))))))))
(def internal.bad-path : (-> Json (! [exn] (Option (List String)))) (fn (j)
  (match j
    ((JFloat x) (if (is-finite x) (None) (Some (Nil))))
    ((JArr xs) (internal.bad-arr xs 0))
    ((JObj kvs) (internal.bad-obj kvs))
    (_ (None)))))
; xs's first bad path, xs starting at index i.
(def internal.bad-arr : (-> (List Json) Int (! [exn] (Option (List String)))) (fn (xs i)
  (match xs
    ((Nil) (None))
    ((Cons x r) (match (internal.bad-path x)
      ((Some p) (Some (Cons (string-append "[" (string-append (show i) "]")) p)))
      ((None) (internal.bad-arr r (+ i 1))))))))
(def internal.bad-obj : (-> (List (Pair String Json)) (! [exn] (Option (List String)))) (fn (kvs)
  (match kvs
    ((Nil) (None))
    ((Cons kv r) (match kv ((Pair k v) (match (internal.bad-path v)
      ((Some p) (Some (Cons (internal.key-seg k) p)))
      ((None) (internal.bad-obj r)))))))))
; Whether c may start a JavaScript-style identifier key: an ASCII letter, _ or $.
(spec internal.ident-start? : (-> Char (! [] Bool))
  (prop ascii (fn () (eq (from-chars (filter internal.ident-start? (map int->char (range 0 128))))
    "$ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz")))
  (prop non-ascii (fn () (if (internal.ident-start? #\é) false (not (internal.ident-start? (int->char 256)))))))
(def internal.ident-start? : (-> Char (! [] Bool)) (fn (c) (let ((n (char->int c)))
  (if (if (<= 97 n) (<= n 122) false) true
  (if (if (<= 65 n) (<= n 90) false) true
  (if (eq n 95) true (eq n 36)))))))
; Whether k matches [A-Za-z_$][A-Za-z0-9_$]*, so a path can name it as .k.
(spec internal.ident? : (-> String (! [exn] Bool))
  (prop examples (fn () (eq (map internal.ident? (Cons "" (Cons "a" (Cons "Z_9$" (Cons "$" (Cons "_1" (Cons "1a" (Cons "a.b" (Cons "a b" (Cons "aé" (Cons "a-b" (Cons "a/" (Cons "a:" (Cons "a09" (Nil)))))))))))))))
    (Cons false (Cons true (Cons true (Cons true (Cons true (Cons false (Cons false (Cons false (Cons false (Cons false (Cons false (Cons false (Cons true (Nil)))))))))))))))))
  (prop digits-after (fn (k) (let ((d (int->char (+ 48 (% (bit-and k 15) 10)))))
    (if (internal.ident? (string-append "a" (char->string d))) (not (internal.ident? (char->string d))) false)))))
(def internal.ident? : (-> String (! [exn] Bool)) (fn (k)
  (match (chars k)
    ((Nil) false)
    ((Cons c r) (if (internal.ident-start? c)
      (all (fn (d) (if (internal.ident-start? d) true (let ((n (char->int d))) (if (<= 48 n) (<= n 57) false)))) r)
      false)))))
; A key's path segment: .k for an identifier key, else ["k"] with k escaped as a JSON string.
(spec internal.key-seg : (-> String (! [exn] String))
  (prop shape (fn (k) (eq (internal.key-seg k)
    (if (internal.ident? k) (string-append "." k) (string-append "[" (string-append (internal.quote-model k) "]"))))))
  (prop examples (fn () (eq (map internal.key-seg (Cons "a" (Cons "_x$1" (Cons "a.b" (Cons "" (Cons "q\"\n" (Cons "1" (Nil))))))))
    (Cons ".a" (Cons "._x$1" (Cons "[\"a.b\"]" (Cons "[\"\"]" (Cons "[\"q\\\"\\n\"]" (Cons "[\"1\"]" (Nil)))))))))))
(def internal.key-seg : (-> String (! [exn] String)) (fn (k)
  (if (internal.ident? k) (string-append "." k) (join "" (reverse (internal.quoted "[\"" k "\"]" (Nil)))))))
; Whether j holds no NaN or infinity, so it prints.
(spec internal.finite? : (-> Json (! [exn] Bool))
  (prop agrees (fn (j) (eq (internal.finite? j) (all is-finite (internal.floats j)))))
  (prop examples (fn () (if (internal.finite? (JArr (Cons (JFloat 1.0) (Nil)))) (not (internal.finite? (JArr (Cons (JFloat #nan) (Nil))))) false))))
(def internal.finite? : (-> Json (! [exn] Bool)) (fn (j) (match (internal.bad-path j) ((None) true) ((Some _) false))))
; The print error for a bad path.
(spec internal.print-error : (-> (List String) (! [] JsonError))
  (prop examples (fn () (if (eq (internal.print-error (Cons ".a" (Cons "[1]" (Nil)))) (JsonError -1 "cannot print NaN or infinity at $.a[1]"))
    (eq (internal.print-error (Nil)) (JsonError -1 "cannot print NaN or infinity at $")) false))))
(def internal.print-error : (-> (List String) (! [] JsonError)) (fn (segs)
  (JsonError -1 (string-append "cannot print NaN or infinity at $" (join "" segs)))))

; For the properties: NaN, inf or -inf, picked by k.
(def internal.non-finite : (-> Int (! [] Float)) (fn (k) (match (bit-and k 3) (0 #nan) (1 #inf) (_ #-inf))))
; For the properties: every JFloat in j, in document order.
(def internal.floats : (-> Json (! [] (List Float))) (fn (j)
  (match j
    ((JFloat x) (Cons x (Nil)))
    ((JArr xs) (internal.floats-of xs))
    ((JObj kvs) (internal.floats-of-obj kvs))
    (_ (Nil)))))
(def internal.floats-of : (-> (List Json) (! [] (List Float))) (fn (xs)
  (match xs ((Nil) (Nil)) ((Cons x r) (append (internal.floats x) (internal.floats-of r))))))
(def internal.floats-of-obj : (-> (List (Pair String Json)) (! [] (List Float))) (fn (kvs)
  (match kvs ((Nil) (Nil)) ((Cons kv r) (match kv ((Pair _ v) (append (internal.floats v) (internal.floats-of-obj r))))))))

; ---------------------------------------------------------------- printing

(def internal.hex : String "0123456789abcdef")
; The escape for char code c in a JSON string: `"` and `\`, the short forms of \b \t \n \f \r,
; and \u00XX for the other controls; none for every other char, which is written as it is.
; (quote-go skips the call for c > 92, which is never escaped.)
(spec internal.esc : (-> Int (! [exn] (Option String)))
  (prop controls (fn () (eq (join "" (map (fn (c) (match (internal.esc c) ((Some t) t) ((None) "?"))) (range 0 32)))
    "\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\b\\t\\n\\u000b\\f\\r\\u000e\\u000f\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\\u0018\\u0019\\u001a\\u001b\\u001c\\u001d\\u001e\\u001f")))
  (prop quote-and-backslash (fn () (if (eq (internal.esc 34) (Some "\\\"")) (eq (internal.esc 92) (Some "\\\\")) false)))
  (prop plain (fn (k) (let ((c (+ 32 (bit-and k 1048575))))
    (if (eq c 34) true (if (eq c 92) true (eq (internal.esc c) (None)))))))
  (prop around (fn () (eq (map internal.esc (Cons 31 (Cons 32 (Cons 33 (Cons 35 (Cons 91 (Cons 93 (Cons 127 (Nil)))))))))
    (Cons (Some "\\u001f") (Cons (None) (Cons (None) (Cons (None) (Cons (None) (Cons (None) (Cons (None) (Nil))))))))))))
(def internal.esc : (-> Int (! [exn] (Option String))) (fn (c)
  (if (eq c 92) (Some "\\\\")
  (if (eq c 34) (Some "\\\"")
  (if (>= c 32) (None)
  (if (eq c 10) (Some "\\n") (if (eq c 13) (Some "\\r") (if (eq c 9) (Some "\\t") (if (eq c 8) (Some "\\b") (if (eq c 12) (Some "\\f")
    (Some (string-append (if (< c 16) "\\u000" "\\u001") (substring (% c 16) (+ (% c 16) 1) internal.hex)))))))))))))

; Pieces (reversed, prepended to acc) of s's quoted body from byte offset i, b being s's bytes,
; the last one ending with close; start begins the current run of plain bytes, which is cut with
; one substring at the next escape or the end. Escaped chars are ASCII, so every cut is at a char
; boundary, and a non-ASCII char's bytes (all >= 128) are plain.
; total: i grows by 1 on every call and the recursion stops once i >= n, n the length of the
; finite string s.
(def internal.quote-go : (-> String Bytes Int String Int Int (List String) (! [exn div] (List String))) (fn (s b n close start i acc)
  (if (>= i n) (Cons (string-append (substring start n s) close) acc)
    (let ((c (bytes-get i b)))
      (if (> c 92) (internal.quote-go s b n close start (+ i 1) acc)
        (match (internal.esc c)
          ((Some t) (internal.quote-go s b n close (+ i 1) (+ i 1) (Cons t (Cons (substring start i s) acc))))
          ((None) (internal.quote-go s b n close start (+ i 1) acc))))))))
(assume-total internal.quote-go)
; s quoted between open and close (which hold the quotes and any punctuation around them), as
; reversed pieces prepended to acc: an escape-free s is two pieces.
(def internal.quoted : (-> String String String (List String) (! [exn] (List String))) (fn (open s close acc)
  (internal.quote-go s (string->bytes s) (string-length s) close 0 0 (Cons open acc))))

; j printed compactly, as reversed pieces prepended to acc.
(def internal.emit : (-> Json (List String) (! [exn] (List String))) (fn (j acc)
  (match j
    ((JNull) (Cons "null" acc))
    ((JBool b) (Cons (if b "true" "false") acc))
    ((JInt k) (Cons (show k) acc))
    ((JFloat x) (Cons (show x) acc))
    ((JStr t) (internal.quoted "\"" t "\"" acc))
    ((JArr xs) (match xs
      ((Nil) (Cons "[]" acc))
      ((Cons x r) (Cons "]" (internal.emit-arr r (internal.emit x (Cons "[" acc)))))))
    ((JObj kvs) (match kvs
      ((Nil) (Cons "{}" acc))
      ((Cons kv r) (Cons "}" (internal.emit-obj r (internal.emit-kv "{\"" kv acc)))))))))
(def internal.emit-arr : (-> (List Json) (List String) (! [exn] (List String))) (fn (xs acc)
  (match xs ((Nil) acc) ((Cons x r) (internal.emit-arr r (internal.emit x (Cons "," acc)))))))
; A key and its value, after lead (the opening brace or comma, and the key's opening quote).
(def internal.emit-kv : (-> String (Pair String Json) (List String) (! [exn] (List String))) (fn (lead kv acc)
  (match kv ((Pair k v) (internal.emit v (internal.quoted lead k "\":" acc))))))
(def internal.emit-obj : (-> (List (Pair String Json)) (List String) (! [exn] (List String))) (fn (kvs acc)
  (match kvs ((Nil) acc) ((Cons kv r) (internal.emit-obj r (internal.emit-kv ",\"" kv acc))))))

; j printed with indentation, as reversed pieces prepended to acc: step is one level's spaces and
; nl the line break plus the current level's spaces (built once per container, not per line).
(def internal.pretty : (-> String String Json (List String) (! [exn] (List String))) (fn (step nl j acc)
  (match j
    ((JArr xs) (match xs
      ((Nil) (Cons "[]" acc))
      ((Cons x r) (let ((inner (string-append nl step)))
        (Cons "]" (Cons nl (internal.pretty-arr step inner r (internal.pretty step inner x (Cons inner (Cons "[" acc))))))))))
    ((JObj kvs) (match kvs
      ((Nil) (Cons "{}" acc))
      ((Cons kv r) (let ((inner (string-append nl step)))
        (Cons "}" (Cons nl (internal.pretty-obj step inner r (internal.pretty-kv step inner kv (Cons inner (Cons "{" acc))))))))))
    (_ (internal.emit j acc)))))
(def internal.pretty-arr : (-> String String (List Json) (List String) (! [exn] (List String))) (fn (step nl xs acc)
  (match xs ((Nil) acc) ((Cons x r) (internal.pretty-arr step nl r (internal.pretty step nl x (Cons nl (Cons "," acc))))))))
(def internal.pretty-kv : (-> String String (Pair String Json) (List String) (! [exn] (List String))) (fn (step nl kv acc)
  (match kv ((Pair k v) (internal.pretty step nl v (internal.quoted "\"" k "\": " acc))))))
(def internal.pretty-obj : (-> String String (List (Pair String Json)) (List String) (! [exn] (List String))) (fn (step nl kvs acc)
  (match kvs ((Nil) acc) ((Cons kv r) (internal.pretty-obj step nl r (internal.pretty-kv step nl kv (Cons nl (Cons "," acc))))))))

; ---------------------------------------------------------------- printing models

; The models the printing properties and laws compare with: whole strings built by direct
; concatenation, char by char for string bodies.
(def internal.quote-model : (-> String (! [exn] String)) (fn (s)
  (string-append "\"" (string-append (join "" (map (fn (c) (match (internal.esc (char->int c)) ((Some t) t) ((None) (char->string c)))) (chars s))) "\""))))
(def internal.print-model : (-> Json (! [exn] String)) (fn (j)
  (match j
    ((JNull) "null")
    ((JBool b) (if b "true" "false"))
    ((JInt k) (show k))
    ((JFloat x) (show x))
    ((JStr s) (internal.quote-model s))
    ((JArr xs) (string-append "[" (string-append (internal.print-model-arr xs) "]")))
    ((JObj kvs) (string-append "{" (string-append (internal.print-model-obj kvs) "}"))))))
(def internal.print-model-arr : (-> (List Json) (! [exn] String)) (fn (xs)
  (match xs ((Nil) "") ((Cons x r) (string-append (internal.print-model x)
    (match r ((Nil) "") ((Cons _ _) (string-append "," (internal.print-model-arr r)))))))))
(def internal.print-model-obj : (-> (List (Pair String Json)) (! [exn] String)) (fn (kvs)
  (match kvs ((Nil) "") ((Cons kv r) (match kv ((Pair k v)
    (string-append (internal.quote-model k) (string-append ":" (string-append (internal.print-model v)
      (match r ((Nil) "") ((Cons _ _) (string-append "," (internal.print-model-obj r)))))))))))))
; pad is the current level's spaces and step one level's.
(def internal.pretty-model : (-> String String Json (! [exn] String)) (fn (step pad j)
  (match j
    ((JArr xs) (match xs ((Nil) "[]") ((Cons _ _)
      (string-append "[" (string-append (internal.pretty-model-arr step (string-append pad step) xs) (string-append "\n" (string-append pad "]")))))))
    ((JObj kvs) (match kvs ((Nil) "{}") ((Cons _ _)
      (string-append "{" (string-append (internal.pretty-model-obj step (string-append pad step) kvs) (string-append "\n" (string-append pad "}")))))))
    (_ (internal.print-model j)))))
(def internal.pretty-model-arr : (-> String String (List Json) (! [exn] String)) (fn (step pad xs)
  (match xs ((Nil) "") ((Cons x r) (string-append "\n" (string-append pad (string-append (internal.pretty-model step pad x)
    (match r ((Nil) "") ((Cons _ _) (string-append "," (internal.pretty-model-arr step pad r)))))))))))
(def internal.pretty-model-obj : (-> String String (List (Pair String Json)) (! [exn] String)) (fn (step pad kvs)
  (match kvs ((Nil) "") ((Cons kv r) (match kv ((Pair k v)
    (string-append "\n" (string-append pad (string-append (internal.quote-model k) (string-append ": " (string-append (internal.pretty-model step pad v)
      (match r ((Nil) "") ((Cons _ _) (string-append "," (internal.pretty-model-obj step pad r)))))))))))))))
; t without the spaces and line breaks outside its JSON strings.
(def internal.strip-layout : (-> String (! [exn] String)) (fn (t)
  (match (fold (fn (st c) (match st ((Pair mode out)
      (if (eq mode 2) (Pair 1 (Cons c out))
      (if (eq mode 1) (Pair (if (eq c #\\) 2 (if (eq c #\") 0 1)) (Cons c out))
      (if (if (eq c #\space) true (eq c #\newline)) st (Pair (if (eq c #\") 1 0) (Cons c out))))))))
      (Pair 0 (Nil)) (chars t))
    ((Pair _ out) (from-chars (reverse out))))))
; For the properties: a, b and c inside arrays and objects nested three deep, so non-empty
; containers come first, later and last in arrays and as the values of first, second and third
; members.
(def internal.nest : (-> Json Json Json (! [] Json)) (fn (a b c)
  (JObj (Cons (Pair "a" (JArr (Cons (JObj (Cons (Pair "b" a) (Cons (Pair "c" (JArr (Cons b (Nil)))) (Nil))))
                              (Cons (JArr (Cons (JArr (Cons c (Nil))) (Nil))) (Cons a (Nil))))))
        (Cons (Pair "d" (JObj (Cons (Pair "e" (JObj (Cons (Pair "f" b) (Nil)))) (Cons (Pair "g" (JArr (Nil))) (Nil)))))
        (Cons (Pair "h" (JArr (Cons c (Cons (JArr (Cons b (Nil))) (Nil)))))
        (Nil)))))))
; The text of a printed result, or "" for an error.
(def internal.ok-text : (-> (Result String JsonError) (! [] String)) (fn (r) (match r ((Ok t) t) ((Err _) ""))))

(spec json-print : (-> Json (! [exn] (Result String JsonError)))
  (prop finite-prints (fn (j) (eq (match (json-print j) ((Ok _) true) ((Err _) false)) (internal.finite? j))))
  (prop is-model (fn (j) (match (json-print j) ((Ok t) (eq t (internal.print-model j))) ((Err _) true))))
  (prop error-path (fn (j) (eq (match (json-print j) ((Ok _) (None)) ((Err e) (Some e)))
    (option-map internal.print-error (internal.bad-path j)))))
  ; a non-finite float under a key and an index (k picks NaN, inf or -inf).
  (prop non-finite (fn (k) (eq (json-print (JObj (Cons (Pair "a" (JArr (Cons (JNull) (Cons (JFloat (internal.non-finite k)) (Nil))))) (Nil))))
    (Err (JsonError -1 "cannot print NaN or infinity at $.a[1]")))))
  ; S5-2: a finite float prints as show does, with a fraction or an exponent, and reads back.
  (prop floats (fn (x) (if (is-finite x)
    (let ((t (internal.ok-text (json-print (JFloat x)))))
      (if (eq t (show x)) (if (if (contains "." t) true (contains "e" t)) (eq (string->float t) (Some x)) false) false))
    true)))
  (prop edge-floats (fn () (eq (map (fn (x) (internal.ok-text (json-print (JFloat x)))) (Cons -0.0 (Cons 5.0e-324 (Cons 1.7976931348623157e308 (Cons 1.0e300 (Cons 1.0e16 (Nil)))))))
    (Cons "-0.0" (Cons "5.0e-324" (Cons "1.7976931348623157e308" (Cons "1.0e300" (Cons "1.0e16" (Nil)))))))))
  (prop strings (fn (s) (eq (json-print (JStr s)) (Ok (internal.quote-model s)))))
  (prop examples (fn () (eq (json-print (JObj (Cons (Pair "a\n" (JArr (Cons (JInt -1) (Cons (JFloat 2.5) (Cons (JStr "é\"\\") (Cons (JBool false) (Cons (JBool true) (Cons (JNull) (Nil))))))))) (Cons (Pair "b" (JObj (Nil))) (Cons (Pair "" (JArr (Nil))) (Nil))))))
    (Ok "{\"a\\n\":[-1,2.5,\"é\\\"\\\\\",false,true,null],\"b\":{},\"\":[]}"))))
  (prop control-chars (fn () (eq (json-print (JStr (from-chars (map int->char (Cons 0 (Cons 8 (Cons 9 (Cons 12 (Cons 31 (Cons 127 (Nil)))))))))))
    (Ok (string-append "\"\\u0000\\b\\t\\f\\u001f" (string-append (char->string (int->char 127)) "\""))))))
  (prop runs (fn () (eq (json-print (JStr "ab\"cd\\\\ef\ngh😀ij\t")) (Ok "\"ab\\\"cd\\\\\\\\ef\\ngh😀ij\\t\"")))))
(def json-print : (-> Json (! [exn] (Result String JsonError))) (fn (j)
  (match (internal.bad-path j)
    ((Some segs) (Err (internal.print-error segs)))
    ((None) (Ok (join "" (reverse (internal.emit j (Nil)))))))))

(spec json-pretty : (-> Int Json (! [exn] (Result String JsonError)))
  (prop compact-below-zero (fn (k j) (eq (json-pretty (- 0 (bit-and k 7)) j) (json-print j))))
  ; only layout differs from json-print, and errors alike.
  (prop layout-only (fn (k j) (let ((w (+ 1 (bit-and k 7))))
    (eq (match (json-pretty w j) ((Ok t) (Ok (internal.strip-layout t))) ((Err e) (Err e))) (json-print j)))))
  (prop is-model (fn (k j) (let ((w (+ 1 (bit-and k 7))))
    (match (json-pretty w j) ((Ok t) (eq t (internal.pretty-model (repeat w " ") "" j))) ((Err _) (not (internal.finite? j)))))))
  (prop example (fn () (eq (json-pretty 2 (JObj (Cons (Pair "a" (JArr (Cons (JInt 1) (Cons (JInt 2) (Nil))))) (Cons (Pair "b" (JObj (Nil))) (Nil)))))
    (Ok "{\n  \"a\": [\n    1,\n    2\n  ],\n  \"b\": {}\n}"))))
  (prop nested (fn () (eq (json-pretty 1 (JArr (Cons (JObj (Cons (Pair "k" (JArr (Cons (JStr "x\n") (Nil)))) (Cons (Pair "l" (JNull)) (Nil)))) (Cons (JArr (Nil)) (Cons (JFloat 1.5) (Nil))))))
    (Ok "[\n {\n  \"k\": [\n   \"x\\n\"\n  ],\n  \"l\": null\n },\n [],\n 1.5\n]"))))
  (prop scalar (fn () (eq (json-pretty 4 (JStr "a")) (Ok "\"a\""))))
  (prop indent-3 (fn () (eq (json-pretty 3 (JObj (Cons (Pair "a" (JArr (Cons (JObj (Cons (Pair "b" (JInt 1)) (Nil))) (Nil)))) (Nil))))
    (Ok "{\n   \"a\": [\n      {\n         \"b\": 1\n      }\n   ]\n}"))))
  ; the indent is at most 10, as in JSON.stringify.
  (prop clamped (fn (k j) (let ((a (JArr (Cons j (Nil))))) (eq (json-pretty (+ 10 (bit-and k 63)) a) (json-pretty 10 a)))))
  (prop clamped-at-10 (fn () (eq (json-pretty 12 (JArr (Cons (JInt 1) (Nil)))) (Ok "[\n          1\n]"))))
  (prop non-finite (fn (k) (eq (json-pretty 2 (JArr (Cons (JInt 1) (Cons (JObj (Cons (Pair "x" (JFloat (internal.non-finite k))) (Nil))) (Nil)))))
    (Err (JsonError -1 "cannot print NaN or infinity at $[1].x"))))))
(def json-pretty : (-> Int Json (! [exn] (Result String JsonError))) (fn (indent j)
  (if (<= indent 0) (json-print j)
    (match (internal.bad-path j)
      ((Some segs) (Err (internal.print-error segs)))
      ((None) (Ok (join "" (reverse (internal.pretty (repeat (min indent 10) " ") "\n" j (Nil))))))))))

; ---------------------------------------------------------------- parsing

; The parser walks byte offsets into the text s, reading b: s's bytes and then one 0 byte, a
; sentinel at offset n (s's length) that ends every scan (it is not whitespace, a digit, a hex
; digit or a string's plain byte), so no read needs a bounds check and none goes past it.
; Structure, digits and escapes are ASCII, and a string's plain run is cut with substring only at
; a quote or a backslash (ASCII bytes; every byte of a non-ASCII char is >= 128), so every cut is
; at a char boundary. Each step returns the value and the offset after it, or the error at the
; offset where the problem was found.

(def internal.fail : (forall (a) (-> Int String (! [] (Result a JsonError)))) (fn (i why) (Err (JsonError i why))))
; Whether offset i is the sentinel's, the end of the text.
(def internal.end? : (-> Bytes Int (! [] Bool)) (fn (b i) (>= (+ i 1) (bytes-length b))))
; The offset of the first byte from i that is not JSON whitespace (space, \t, \n, \r).
; total: each call returns, or recurses at i + 1 after a whitespace byte at i; the sentinel at
; the end of the finite b is not whitespace, so there are at most (bytes-length b) - i calls.
(def internal.ws : (-> Bytes Int (! [exn div] Int)) (fn (b i)
  (let ((c (bytes-get i b)))
    (if (if (eq c 32) true (if (eq c 10) true (if (eq c 13) true (eq c 9)))) (internal.ws b (+ i 1)) i))))
(assume-total internal.ws)
; The offset of the first byte from i that is not an ASCII digit.
; total: as internal.ws: each call returns, or recurses at i + 1 after a digit at i, and the
; sentinel is not a digit.
(def internal.digits : (-> Bytes Int (! [exn div] Int)) (fn (b i)
  (let ((c (bytes-get i b))) (if (if (<= 48 c) (<= c 57) false) (internal.digits b (+ i 1)) i))))
(assume-total internal.digits)
; Whether byte c is an ASCII digit.
(def internal.digit? : (-> Int (! [] Bool)) (fn (c) (if (<= 48 c) (<= c 57) false)))
; A hex digit's value (either case), or -1.
(def internal.hexval : (-> Int (! [] Int)) (fn (c)
  (if (if (<= 48 c) (<= c 57) false) (- c 48)
  (if (if (<= 97 c) (<= c 102) false) (- c 87)
  (if (if (<= 65 c) (<= c 70) false) (- c 55) -1)))))
; The four hex digits at i as a number, or none. Each byte is read only after the one before it
; was a hex digit, so no read passes the sentinel.
(def internal.hex4 : (-> Bytes Int (! [exn] (Option Int))) (fn (b i)
  (let ((h1 (internal.hexval (bytes-get i b))))
    (if (< h1 0) (None) (let ((h2 (internal.hexval (bytes-get (+ i 1) b))))
    (if (< h2 0) (None) (let ((h3 (internal.hexval (bytes-get (+ i 2) b))))
    (if (< h3 0) (None) (let ((h4 (internal.hexval (bytes-get (+ i 3) b))))
    (if (< h4 0) (None) (Some (+ (* 4096 h1) (+ (* 256 h2) (+ (* 16 h3) h4))))))))))))))
; The \u escape whose u is at i (after a backslash at i - 1): the text it stands for and the
; offset after it. A high surrogate must be followed by a \u low surrogate, and the pair is one
; char. Errors are at the backslash.
(def internal.escape : (-> Bytes Int (! [exn] (Result (Pair String Int) JsonError))) (fn (b i)
  (match (internal.hex4 b (+ i 1))
    ((None) (internal.fail (- i 1) "bad \\u escape"))
    ((Some u)
      (if (if (<= 55296 u) (<= u 56319) false)
        (match (if (if (eq (bytes-get (+ i 5) b) 92) (eq (bytes-get (+ i 6) b) 117) false) (internal.hex4 b (+ i 7)) (None))
          ((Some l) (if (if (<= 56320 l) (<= l 57343) false)
            (Ok (Pair (char->string (int->char (+ 65536 (+ (* 1024 (- u 55296)) (- l 56320))))) (+ i 11)))
            (internal.fail (- i 1) "lone surrogate")))
          ((None) (internal.fail (- i 1) "lone surrogate")))
        (if (if (<= 56320 u) (<= u 57343) false) (internal.fail (- i 1) "lone surrogate")
          (Ok (Pair (char->string (int->char u)) (+ i 5)))))))))
; A string's body from i to its closing quote: start begins the current plain run, and pieces
; holds the earlier runs and escapes, reversed. A plain run is cut with one substring, at an
; escape (unless it is empty) or the closing quote. \" \\ and \/ stand for the byte after the
; backslash, so the next run starts there; the other short escapes push their text, and \u goes
; through internal.escape.
; total: each call returns, or recurses at a larger offset (i + 1 past a plain byte, i + 2 past a
; short escape, or the offset after a \u escape, which is past i) into the same finite b; the
; sentinel is a control byte, where the call returns.
(def internal.str-go : (-> String Bytes Int Int (List String) (! [exn div] (Result (Pair String Int) JsonError))) (fn (s b start i pieces)
  (let ((c (bytes-get i b)))
    (if (> c 92) (internal.str-go s b start (+ i 1) pieces)
    (if (> c 34)
      (if (eq c 92)
        (let ((done (if (eq start i) pieces (Cons (substring start i s) pieces))))
          (let ((k (+ i 2)))
            (match (bytes-get (+ i 1) b)
              (110 (internal.str-go s b k k (Cons "\n" done)))
              (34 (internal.str-go s b (+ i 1) k done))
              (92 (internal.str-go s b (+ i 1) k done))
              (116 (internal.str-go s b k k (Cons "\t" done)))
              (117 (match (internal.escape b (+ i 1))
                ((Err e) (Err e))
                ((Ok (Pair t j)) (internal.str-go s b j j (Cons t done)))))
              (47 (internal.str-go s b (+ i 1) k done))
              (114 (internal.str-go s b k k (Cons "\r" done)))
              (98 (internal.str-go s b k k (Cons (char->string (int->char 8)) done)))
              (102 (internal.str-go s b k k (Cons (char->string (int->char 12)) done)))
              (_ (internal.fail i "bad escape")))))
        (internal.str-go s b start (+ i 1) pieces))
    (if (eq c 34) (Ok (Pair (join "" (reverse (Cons (substring start i s) pieces))) (+ i 1)))
    (if (< c 32) (internal.fail i (if (internal.end? b i) "unterminated string" "control character in string"))
      (internal.str-go s b start (+ i 1) pieces))))))))
(assume-total internal.str-go)
; The number at i (RFC 8259's grammar): an integer that fits in 63 bits is JInt, and anything
; else JFloat; a float too large for a Float is an error.
(def internal.number : (-> String Bytes Int (! [exn] (Result (Pair Json Int) JsonError))) (fn (s b i)
  (let ((neg (eq (bytes-get i b) 45)))
    (let ((a (if neg (+ i 1) i)))
      (let ((c0 (bytes-get a b)))
        (if (internal.digit? c0)
          (internal.number-rest s b i neg (if (eq c0 48) (+ a 1) (internal.digits b a)))
          (internal.fail i "bad number")))))))
; The number at i (negative when neg) whose integer part ends at w: a fraction or an exponent
; may follow, or it is an integer. (It takes neg rather than the digits' start: with both i and
; the start in scope, a mutant swapping them where they are equal would survive.)
(def internal.number-rest : (-> String Bytes Int Bool Int (! [exn] (Result (Pair Json Int) JsonError))) (fn (s b i neg w)
  (let ((c (bytes-get w b)))
    (if (eq c 46)
      (let ((k (internal.digits b (+ w 1))))
        (if (eq k (+ w 1)) (internal.fail k "bad number") (internal.exponent s b i k)))
    (if (if (eq c 101) true (eq c 69)) (internal.exponent s b i w)
      (match (internal.negated b w (if neg (+ i 1) i) 0)
        ; v = -2^62 negates to +2^62, which doesn't fit in 63 bits.
        ((Some v) (if neg (Ok (Pair (JInt v) w))
          (if (eq v -4611686018427387904) (internal.float-at s i w) (Ok (Pair (JInt (- 0 v)) w)))))
        ((None) (internal.float-at s i w))))))))
; The number at i, read up to k: an exponent may follow.
(def internal.exponent : (-> String Bytes Int Int (! [exn] (Result (Pair Json Int) JsonError))) (fn (s b i k)
  (let ((c (bytes-get k b)))
    (if (if (eq c 101) true (eq c 69))
      (let ((sg (let ((c1 (bytes-get (+ k 1) b))) (if (if (eq c1 43) true (eq c1 45)) (+ k 2) (+ k 1)))))
        (let ((d (bytes-get sg b)))
          (if (internal.digit? d) (internal.float-at s i (internal.digits b sg)) (internal.fail sg "bad number"))))
      (internal.float-at s i k)))))
; The number from i to end as a Float, or an error when it is too large for one. string->float
; reads every JSON number (the grammar is a subset of its own), so its None arm is unreachable;
; #inf there would read as out of range. (A fail there instead would hold mutants no input
; reaches.)
(def internal.float-at : (-> String Int Int (! [exn] (Result (Pair Json Int) JsonError))) (fn (s i end)
  (let ((x (match (string->float (substring i end s)) ((Some x) x) ((None) #inf))))
    (if (is-finite x) (Ok (Pair (JFloat x) end)) (internal.fail i "number out of range")))))
; The integer whose digits run from i to end, accumulated negated in acc (as std.string.to-int
; does, so -2^62 fits), or none when it is below -2^62.
; total: i grows by 1 on every call and the recursion stops once i >= end.
(def internal.negated : (-> Bytes Int Int Int (! [exn div] (Option Int))) (fn (b end i acc)
  (if (< i end)
    ; -461168601842738790 is ceil(-2^62 / 10): below it, acc * 10 is below -2^62 (and would wrap).
    (if (< acc -461168601842738790) (None)
      (let ((t (* acc 10)) (d (- (bytes-get i b) 48)))
        (if (< t (+ -4611686018427387904 d)) (None) (internal.negated b end (+ i 1) (- t d)))))
    (Some acc))))
(assume-total internal.negated)
(def internal.true-bytes : Bytes #x"74727565")
(def internal.false-bytes : Bytes #x"66616c7365")
(def internal.null-bytes : Bytes #x"6e756c6c")
; The literal w (the bytes of true, false or null) at i, standing for v. When the text ends inside
; a prefix of w, the error is the end of input, at the end.
(def internal.word : (-> Bytes Int Bytes Json (! [exn] (Result (Pair Json Int) JsonError))) (fn (b i w v)
  (let ((k (+ i (bytes-length w))) (n (- (bytes-length b) 1)))
    (if (<= k n)
      (if (eq (bytes-slice i k b) w) (Ok (Pair v k)) (internal.fail i "unexpected character"))
      (if (eq (bytes-slice i n b) (bytes-slice 0 (- n i) w))
        (internal.fail n "unexpected end of input")
        (internal.fail i "unexpected character"))))))
; The value at i, d containers being open around it.
; total: value, elems and members call each other at offsets into the same finite b that never
; decrease, and every cycle value -> elems/members -> value consumes a [, {, , or : byte, so
; every chain of calls moves forward and ends by the sentinel.
(def internal.value : (-> String Bytes Int Int (! [exn div] (Result (Pair Json Int) JsonError))) (fn (s b d i)
  (match (bytes-get i b)
    (123 (if (>= d 512) (internal.fail i "nesting deeper than 512") (internal.members s b (+ d 1) (internal.ws b (+ i 1)) (Nil) true)))
    (91 (if (>= d 512) (internal.fail i "nesting deeper than 512") (internal.elems s b (+ d 1) (internal.ws b (+ i 1)) (Nil) true)))
    (34 (match (internal.str-go s b (+ i 1) (+ i 1) (Nil)) ((Err e) (Err e)) ((Ok (Pair t k)) (Ok (Pair (JStr t) k)))))
    (116 (internal.word b i internal.true-bytes (JBool true)))
    (102 (internal.word b i internal.false-bytes (JBool false)))
    (110 (internal.word b i internal.null-bytes (JNull)))
    (45 (internal.number s b i))
    (c (if (internal.digit? c) (internal.number s b i)
         (internal.fail i (if (internal.end? b i) "unexpected end of input" "unexpected character")))))))
; An array's elements from i, acc holding the earlier ones reversed; first while none is read.
; total: as internal.value.
(def internal.elems : (-> String Bytes Int Int (List Json) Bool (! [exn div] (Result (Pair Json Int) JsonError))) (fn (s b d i acc first)
  (if (if first (eq (bytes-get i b) 93) false) (Ok (Pair (JArr (Nil)) (+ i 1)))
    (match (internal.value s b d i)
      ((Err e) (Err e))
      ((Ok (Pair v k)) (let ((k2 (internal.ws b k)))
        (match (bytes-get k2 b)
          (44 (internal.elems s b d (internal.ws b (+ k2 1)) (Cons v acc) false))
          (93 (Ok (Pair (JArr (reverse (Cons v acc))) (+ k2 1))))
          (_ (internal.fail k2 "expected ',' or ']'")))))))))
; An object's members from i, acc holding the earlier ones reversed; first while none is read.
; total: as internal.value.
(def internal.members : (-> String Bytes Int Int (List (Pair String Json)) Bool (! [exn div] (Result (Pair Json Int) JsonError))) (fn (s b d i acc first)
  (let ((c (bytes-get i b)))
    (if (if first (eq c 125) false) (Ok (Pair (JObj (Nil)) (+ i 1)))
    (if (not (eq c 34)) (internal.fail i "expected a string key")
      (match (internal.str-go s b (+ i 1) (+ i 1) (Nil))
        ((Err e) (Err e))
        ((Ok (Pair key k)) (let ((k2 (internal.ws b k)))
          (if (not (eq (bytes-get k2 b) 58)) (internal.fail k2 "expected ':'")
            (match (internal.value s b d (internal.ws b (+ k2 1)))
              ((Err e) (Err e))
              ((Ok (Pair v k3)) (let ((k4 (internal.ws b k3)))
                (match (bytes-get k4 b)
                  (44 (internal.members s b d (internal.ws b (+ k4 1)) (Cons (Pair key v) acc) false))
                  (125 (Ok (Pair (JObj (reverse (Cons (Pair key v) acc))) (+ k4 1))))
                  (_ (internal.fail k4 "expected ',' or '}'")))))))))))))))
(assume-total internal.value)
(assume-total internal.elems)
(assume-total internal.members)

(def json-parse : (-> String (! [exn] (Result Json JsonError))) (fn (s)
  (let ((b (bytes-append (string->bytes s) #x"00")))
    (match (internal.value s b 0 (internal.ws b 0))
      ((Err e) (Err e))
      ((Ok (Pair v k)) (let ((k2 (internal.ws b k))) (if (internal.end? b k2) (Ok v) (internal.fail k2 "trailing characters"))))))))

; ---------------------------------------------------------------- parsing fixtures

; For the properties: the string of these char codes.
(def internal.from-codes : (-> (List Int) (! [exn] String)) (fn (cs) (from-chars (map int->char cs))))
; For the properties (parse being json-parse): whether each document parses to its result.
(def internal.parses-as : (-> (-> String (! [exn] (Result Json JsonError))) (List (Pair String (Result Json JsonError))) (! [exn] Bool)) (fn (parse cases)
  (all (fn (p) (match p ((Pair d r) (eq (parse d) r)))) cases)))
; For the properties: whether j reads back from its text, printed with indent w (compactly for
; w <= 0); a j that doesn't print must be non-finite.
(def internal.round-trips : (-> (-> String (! [exn] (Result Json JsonError))) Int Json (! [exn] Bool)) (fn (parse w j)
  (match (json-pretty w j) ((Ok t) (eq (parse t) (Ok j))) ((Err _) (not (internal.finite? j))))))
; For the properties: s as a JSON string with every char written as a \u escape (a surrogate
; pair above U+FFFF), in lower-case hex.
(def internal.u-escaped : (-> String (! [exn] String)) (fn (s)
  (let ((u4 (fn (u) (string-append "\\u" (join "" (map (fn (k) (let ((d (bit-and (shift-right-logical k u) 15))) (substring d (+ d 1) internal.hex)))
                (Cons 12 (Cons 8 (Cons 4 (Cons 0 (Nil)))))))))))
    (string-append "\"" (string-append (join "" (map (fn (c) (let ((u (char->int c)))
        (if (< u 65536) (u4 u)
          (let ((v (- u 65536))) (string-append (u4 (+ 55296 (shift-right-logical 10 v))) (u4 (+ 56320 (bit-and v 1023))))))))
      (chars s))) "\"")))))
; For the properties: the parse of a document nested d deep: open is one level's opening text,
; mid the innermost value and close one level's closing text.
(def internal.nested : (-> (-> String (! [exn] (Result Json JsonError))) Int String String String (! [exn] (Result Json JsonError))) (fn (parse d open mid close)
  (parse (string-append (repeat d open) (string-append mid (repeat d close))))))
; For the properties: whether each nested document parses (want none) or is refused (want the
; error).
(def internal.nests : (-> (List (Pair (Result Json JsonError) (Option JsonError))) (! [] Bool)) (fn (cases)
  (all (fn (p) (match p ((Pair r want) (eq (match r ((Ok _) (None)) ((Err e) (Some e))) want)))) cases)))
; For the properties: 512 arrays may be open at once, and the 513th [ (or {) is refused at its
; offset. Arrays and objects are split so that each fits one trial's steps.
(def internal.array-depth-holds : (-> (-> String (! [exn] (Result Json JsonError))) (! [exn] Bool)) (fn (parse)
  (internal.nests
    (Cons (Pair (internal.nested parse 512 "[" "" "]") (None))
    (Cons (Pair (internal.nested parse 513 "[" "" "]") (Some (JsonError 512 "nesting deeper than 512")))
    (Cons (Pair (internal.nested parse 513 "[0," "1" "]") (Some (JsonError 1536 "nesting deeper than 512")))
    (Cons (Pair (internal.nested parse 600 "[{\"k\": " "[]" "}]") (Some (JsonError 1792 "nesting deeper than 512")))
    (Nil))))))))
; For the properties: as internal.array-depth-holds, for objects.
(def internal.object-depth-holds : (-> (-> String (! [exn] (Result Json JsonError))) (! [exn] Bool)) (fn (parse)
  (internal.nests
    (Cons (Pair (internal.nested parse 512 "{\"a\":" "1" "}") (None))
    (Cons (Pair (internal.nested parse 513 "{\"a\":" "1" "}") (Some (JsonError 2560 "nesting deeper than 512")))
    (Cons (Pair (internal.nested parse 513 "{\"a\":0,\"b\":" "1" "}") (Some (JsonError 5632 "nesting deeper than 512")))
    (Nil)))))))

(def internal.number-cases : (-> Unit (! [] (List (Pair String (Result Json JsonError))))) (fn ()
  (Cons (Pair "0" (Ok (JInt 0)))
  (Cons (Pair "1" (Ok (JInt 1)))
  (Cons (Pair "-0" (Ok (JInt 0)))
  (Cons (Pair "10" (Ok (JInt 10)))
  (Cons (Pair "999999999999999" (Ok (JInt 999999999999999)))
  (Cons (Pair "-999999999999999" (Ok (JInt -999999999999999)))
  (Cons (Pair "1234567890123456" (Ok (JInt 1234567890123456)))
  (Cons (Pair "9007199254740993" (Ok (JInt 9007199254740993)))
  (Cons (Pair "4611686018427387903" (Ok (JInt 4611686018427387903)))
  (Cons (Pair "-4611686018427387904" (Ok (JInt -4611686018427387904)))
  (Cons (Pair "4611686018427387904" (Ok (JFloat 4.611686018427388e18)))
  (Cons (Pair "-4611686018427387905" (Ok (JFloat -4.611686018427388e18)))
  (Cons (Pair "4611686018427387910" (Ok (JFloat 4.611686018427388e18)))
  (Cons (Pair "-4611686018427387910" (Ok (JFloat -4.611686018427388e18)))
  (Cons (Pair "46116860184273879030" (Ok (JFloat 4.611686018427388e19)))
  (Cons (Pair "-12" (Ok (JInt -12)))
  (Cons (Pair "123456789012345678901234567890" (Ok (JFloat 1.2345678901234568e29)))
  (Cons (Pair "1.0" (Ok (JFloat 1.0)))
  (Cons (Pair "-0.0" (Ok (JFloat -0.0)))
  (Cons (Pair "0.5" (Ok (JFloat 0.5)))
  (Cons (Pair "1e2" (Ok (JFloat 100.0)))
  (Cons (Pair "1e9" (Ok (JFloat 1.0e9)))
  (Cons (Pair "1E+2" (Ok (JFloat 100.0)))
  (Cons (Pair "1E-2" (Ok (JFloat 0.01)))
  (Cons (Pair "-1.5e-3" (Ok (JFloat -0.0015)))
  (Cons (Pair "2.5e+0" (Ok (JFloat 2.5)))
  (Cons (Pair "5e-324" (Ok (JFloat 5.0e-324)))
  (Cons (Pair "1e-400" (Ok (JFloat 0.0)))
  (Cons (Pair "1e-999999999" (Ok (JFloat 0.0)))
  (Cons (Pair "0e99999999999999999999" (Ok (JFloat 0.0)))
  (Cons (Pair "1.7976931348623157e308" (Ok (JFloat 1.7976931348623157e308)))
  (Cons (Pair "[4611686018427387904,-4611686018427387905,46116860184273879030]" (Ok (JArr (Cons (JFloat 4.611686018427388e18) (Cons (JFloat -4.611686018427388e18) (Cons (JFloat 4.611686018427388e19) (Nil)))))))
  (Cons (Pair "[-1,20,3.25,-4e1]" (Ok (JArr (Cons (JInt -1) (Cons (JInt 20) (Cons (JFloat 3.25) (Cons (JFloat -40.0) (Nil)))))))) (Nil))))))))))))))))))))))))))))))))))))

(def internal.string-cases : (-> Unit (! [exn] (List (Pair String (Result Json JsonError))))) (fn ()
  (Cons (Pair "\"\"" (Ok (JStr "")))
  (Cons (Pair "\"x\\u00e9\\ud83d\\ude00\\n\"" (Ok (JStr "xé😀\n")))
  (Cons (Pair "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\"" (Ok (JStr (internal.from-codes (Cons 34 (Cons 92 (Cons 47 (Cons 8 (Cons 12 (Cons 10 (Cons 13 (Cons 9 (Nil)))))))))))))
  (Cons (Pair "\"a\\\"b\\\\c\\/d\\\\\\\\\"" (Ok (JStr "a\"b\\c/d\\\\")))
  (Cons (Pair "\"\\nab\\n\"" (Ok (JStr "\nab\n")))
  (Cons (Pair "\"ab\\tcd\\rcd\\bcd\\fcd\\ncd\\/cd\\\"cd\\\\cd\\u0041cd\"" (Ok (JStr (string-append "ab\tcd\rcd" (string-append (internal.from-codes (Cons 8 (Nil))) (string-append "cd" (string-append (internal.from-codes (Cons 12 (Nil))) "cd\ncd/cd\"cd\\cdAcd")))))))
  ; escapes at offset 92 (the backslash's byte), after runs that start elsewhere and there.
  (Cons (Pair (string-append "\"" (string-append (repeat 91 "x") "\\n\"")) (Ok (JStr (string-append (repeat 91 "x") "\n"))))
  (Cons (Pair (string-append "\"" (string-append (repeat 89 "x") "\\nyy\\n\"")) (Ok (JStr (string-append (repeat 89 "x") "\nyy\n"))))
  (Cons (Pair "\"\\u0041\\u00E9\\u00e9\\u0100\\u2000\\uFFFF\\uabcd\\uABCD\"" (Ok (JStr (internal.from-codes (Cons 65 (Cons 233 (Cons 233 (Cons 256 (Cons 8192 (Cons 65535 (Cons 43981 (Cons 43981 (Nil)))))))))))))
  (Cons (Pair "\"\\ud800\\udc00\\udbff\\udfff\\ud7ff\\ue000\"" (Ok (JStr (internal.from-codes (Cons 65536 (Cons 1114111 (Cons 55295 (Cons 57344 (Nil)))))))))
  (Cons (Pair "\"a\\u0000b\\u001F\"" (Ok (JStr (internal.from-codes (Cons 97 (Cons 0 (Cons 98 (Cons 31 (Nil)))))))))
  (Cons (Pair "\"\\\\u0041\"" (Ok (JStr "\\u0041")))
  (Cons (Pair (string-append "\"é😀 ]#!" (string-append (internal.from-codes (Cons 127 (Cons 8232 (Nil)))) "\"")) (Ok (JStr (string-append "é😀 ]#!" (internal.from-codes (Cons 127 (Cons 8232 (Nil))))))))
  (Cons (Pair "[\"a\\tb\",\"\",\"\\\"\"]" (Ok (JArr (Cons (JStr "a\tb") (Cons (JStr "") (Cons (JStr "\"") (Nil))))))) (Nil)))))))))))))))))

(def internal.structure-cases : (-> Unit (! [] (List (Pair String (Result Json JsonError))))) (fn ()
  (Cons (Pair " \t\n\r[ 1 ,\t2\n]\r\n" (Ok (JArr (Cons (JInt 1) (Cons (JInt 2) (Nil))))))
  (Cons (Pair "{\"a\":1,\"b\":2,\"a\":3}" (Ok (JObj (Cons (Pair "a" (JInt 1)) (Cons (Pair "b" (JInt 2)) (Cons (Pair "a" (JInt 3)) (Nil)))))))
  (Cons (Pair "{ \"a\" : [ true , false , null ] ,\n\"\":{}}" (Ok (JObj (Cons (Pair "a" (JArr (Cons (JBool true) (Cons (JBool false) (Cons (JNull) (Nil)))))) (Cons (Pair "" (JObj (Nil))) (Nil))))))
  (Cons (Pair "[[],{},[[]],[{}]]" (Ok (JArr (Cons (JArr (Nil)) (Cons (JObj (Nil)) (Cons (JArr (Cons (JArr (Nil)) (Nil))) (Cons (JArr (Cons (JObj (Nil)) (Nil))) (Nil))))))))
  (Cons (Pair "true" (Ok (JBool true)))
  (Cons (Pair "false" (Ok (JBool false)))
  (Cons (Pair " null " (Ok (JNull)))
  (Cons (Pair "[ ]" (Ok (JArr (Nil))))
  (Cons (Pair "{ }" (Ok (JObj (Nil)))) (Nil))))))))))))

; The errors: the offset where each problem was found and why.
(def internal.error-cases : (-> Unit (! [exn] (List (Pair String (Result Json JsonError))))) (fn ()
  (let ((nul (internal.from-codes (Cons 0 (Nil)))))
    (map (fn (p) (match p ((Pair d (Pair i why)) (Pair d (Err (JsonError i why))))))
      (Cons (Pair "" (Pair 0 "unexpected end of input"))
      (Cons (Pair " " (Pair 1 "unexpected end of input"))
      (Cons (Pair "[" (Pair 1 "unexpected end of input"))
      (Cons (Pair "[1,]" (Pair 3 "unexpected character"))
      (Cons (Pair "[\"é\",]" (Pair 6 "unexpected character"))
      (Cons (Pair "{\"a\":}" (Pair 5 "unexpected character"))
      (Cons (Pair "01" (Pair 1 "trailing characters"))
      (Cons (Pair "-01" (Pair 2 "trailing characters"))
      (Cons (Pair "[] x" (Pair 3 "trailing characters"))
      (Cons (Pair "1." (Pair 2 "bad number"))
      (Cons (Pair "-" (Pair 0 "bad number"))
      (Cons (Pair "[-]" (Pair 1 "bad number"))
      (Cons (Pair "-a" (Pair 0 "bad number"))
      (Cons (Pair "-/" (Pair 0 "bad number"))
      (Cons (Pair "-:" (Pair 0 "bad number"))
      (Cons (Pair "1.e2" (Pair 2 "bad number"))
      (Cons (Pair "[1e]" (Pair 3 "bad number"))
      (Cons (Pair "1e+" (Pair 3 "bad number"))
      (Cons (Pair "1.5E-" (Pair 5 "bad number"))
      (Cons (Pair "1e/" (Pair 2 "bad number"))
      (Cons (Pair "1e:" (Pair 2 "bad number"))
      (Cons (Pair "1e400" (Pair 0 "number out of range"))
      (Cons (Pair "[-1e400]" (Pair 1 "number out of range"))
      (Cons (Pair "1e999999999" (Pair 0 "number out of range"))
      (Cons (Pair (string-append "1" (repeat 400 "0")) (Pair 0 "number out of range"))
      (Cons (Pair "\"\\ud83d\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\ude00\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\udfff\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\udc00\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\udc00\\udc00\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\ud83dxudc00\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\ud83d\\Udc00\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\ud83dx\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\ud83d\\x\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\ud83d\\u0041\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\ud800\\udbff\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"\\ud800\\ue000\"" (Pair 1 "lone surrogate"))
      (Cons (Pair "\"ab\\ud800\\u12\"" (Pair 3 "lone surrogate"))
      (Cons (Pair "[1 2]" (Pair 3 "expected ',' or ']'"))
      (Cons (Pair "[1" (Pair 2 "expected ',' or ']'"))
      (Cons (Pair "{\"a\":1 \"b\":2}" (Pair 7 "expected ',' or '}'"))
      (Cons (Pair "{\"a\":1" (Pair 6 "expected ',' or '}'"))
      (Cons (Pair "{\"a\" 1}" (Pair 5 "expected ':'"))
      (Cons (Pair "{\"a\"" (Pair 4 "expected ':'"))
      (Cons (Pair "{1:2}" (Pair 1 "expected a string key"))
      (Cons (Pair "{\"a\":1,}" (Pair 7 "expected a string key"))
      (Cons (Pair "{" (Pair 1 "expected a string key"))
      (Cons (Pair "\"\t\"" (Pair 1 "control character in string"))
      (Cons (Pair (string-append "\"a" (string-append nul "\"")) (Pair 2 "control character in string"))
      (Cons (Pair (string-append "\"" (string-append (internal.from-codes (Cons 31 (Nil))) "\"")) (Pair 1 "control character in string"))
      (Cons (Pair "\"abc" (Pair 4 "unterminated string"))
      (Cons (Pair "{\"a" (Pair 3 "unterminated string"))
      (Cons (Pair "\"\\x\"" (Pair 1 "bad escape"))
      (Cons (Pair "\"😀\\x\"" (Pair 5 "bad escape"))
      (Cons (Pair "\"\\" (Pair 1 "bad escape"))
      (Cons (Pair "\"\\u12g4\"" (Pair 1 "bad \\u escape"))
      (Cons (Pair "\"\\ug234\"" (Pair 1 "bad \\u escape"))
      (Cons (Pair "\"\\u1g34\"" (Pair 1 "bad \\u escape"))
      (Cons (Pair "\"\\u123g\"" (Pair 1 "bad \\u escape"))
      (Cons (Pair "\"\\u12" (Pair 1 "bad \\u escape"))
      (Cons (Pair "tr" (Pair 2 "unexpected end of input"))
      (Cons (Pair "[f" (Pair 2 "unexpected end of input"))
      (Cons (Pair "nul" (Pair 3 "unexpected end of input"))
      (Cons (Pair "fals" (Pair 4 "unexpected end of input"))
      (Cons (Pair "[tru" (Pair 4 "unexpected end of input"))
      (Cons (Pair "trué" (Pair 0 "unexpected character"))
      (Cons (Pair "[tru]" (Pair 1 "unexpected character"))
      (Cons (Pair (string-append (internal.from-codes (Cons 65279 (Nil))) "[]") (Pair 0 "unexpected character"))
      (Cons (Pair "nx" (Pair 0 "unexpected character"))
      (Cons (Pair "[tx" (Pair 1 "unexpected character"))
      (Cons (Pair "NaN" (Pair 0 "unexpected character"))
      (Cons (Pair "Infinity" (Pair 0 "unexpected character"))
      (Cons (Pair "+1" (Pair 0 "unexpected character"))
      (Cons (Pair ".5" (Pair 0 "unexpected character"))
      (Cons (Pair "'a'" (Pair 0 "unexpected character"))
      (Cons (Pair "/" (Pair 0 "unexpected character"))
      (Cons (Pair ":" (Pair 0 "unexpected character"))
      (Cons (Pair (string-append "[" (string-append nul "]")) (Pair 1 "unexpected character")) (Nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

; Documents that parse, for the reparse property.
(def internal.corpus : (-> Unit (! [] (List String))) (fn ()
  (Cons " {\"a\": [1, 2.5, -0, 1e2, true, null, \"x\\u00e9\\ud83d\\ude00\\n\"], \"a\": {}} "
  (Cons "[]"
  (Cons "{}"
  (Cons "[[[]]]"
  (Cons "\"\""
  (Cons "  0  "
  (Cons "{\"\":\"\"}"
  (Cons "[1e-7,-1.5E3]"
  (Cons "{\"id\":7,\"name\":\"item 7 é\",\"tags\":[\"a\",\"b\\n\"],\"v\":7.5}" (Nil))))))))))))

(spec internal.ws : (-> Bytes Int (! [exn] Int))
  ; the bytes it skips are exactly JSON's four whitespace bytes.
  (prop skips (fn () (eq (filter (fn (c) (eq (internal.ws (string->bytes (internal.from-codes (Cons c (Cons 0 (Nil))))) 0) 1)) (range 0 128))
    (Cons 9 (Cons 10 (Cons 13 (Cons 32 (Nil))))))))
  (prop run (fn () (eq (internal.ws (string->bytes (internal.from-codes (Cons 120 (Cons 32 (Cons 9 (Cons 10 (Cons 13 (Cons 32 (Cons 120 (Cons 0 (Nil))))))))))) 1) 6))))
(spec internal.digits : (-> Bytes Int (! [exn] Int))
  (prop skips (fn () (eq (filter (fn (c) (eq (internal.digits (string->bytes (internal.from-codes (Cons c (Cons 0 (Nil))))) 0) 1)) (range 0 128))
    (range 48 58))))
  (prop run (fn () (eq (internal.digits (string->bytes (internal.from-codes (Cons 45 (Cons 48 (Cons 57 (Cons 53 (Cons 46 (Cons 0 (Nil))))))))) 1) 4))))
(spec internal.digit? : (-> Int (! [] Bool))
  (prop digits (fn () (eq (filter internal.digit? (range -1 256)) (range 48 58)))))
(spec internal.hexval : (-> Int (! [] Int))
  (prop hex-digits (fn () (eq (filter (fn (c) (>= (internal.hexval c) 0)) (range -1 256))
    (append (range 48 58) (append (range 65 71) (range 97 103))))))
  (prop values (fn () (eq (map internal.hexval (append (range 48 58) (append (range 65 71) (range 97 103))))
    (append (range 0 16) (range 10 16)))))
  (prop others (fn () (let ((hex (append (range 48 58) (append (range 65 71) (range 97 103)))))
    (all (fn (c) (if (any (fn (h) (eq h c)) hex) true (eq (internal.hexval c) -1))) (range -1 256))))))

(spec json-parse : (-> String (! [exn] (Result Json JsonError)))
  ; guard: the Err arm, as non-finite j don't print.
  (prop round-trip (fn (j) (internal.round-trips json-parse 0 j)))
  (prop pretty-round-trip (fn (k j) (internal.round-trips json-parse (+ 1 (bit-and k 7)) j)))
  (prop nested-round-trip (fn (a b c) (internal.round-trips json-parse 0 (internal.nest a b c))))
  (prop strings (fn (s) (eq (json-parse (internal.ok-text (json-print (JStr s)))) (Ok (JStr s)))))
  (prop u-escapes (fn (s) (eq (json-parse (internal.u-escaped s)) (Ok (JStr s)))))
  (prop control-strings (fn (cs) (let ((s (from-chars (map (fn (c) (int->char (bit-and (char->int c) 31))) cs))))
    (eq (json-parse (internal.ok-text (json-print (JStr s)))) (Ok (JStr s))))))
  ; a value's text inside whitespace, and followed by anything else, which is refused there.
  (prop surrounded (fn (j) (match (json-print j) ((Ok t)
      (if (eq (json-parse (string-append " \t\n\r" (string-append t "\r\n\t "))) (Ok j))
        (eq (json-parse (string-append t " x")) (Err (JsonError (+ 1 (string-length t)) "trailing characters")))
        false))
    ((Err _) true))))
  ; json-parse is total: any text gives Ok or Err (an exn raised inside fails the property), and
  ; so does any prefix of a printed value, cut at a char.
  (prop any-text (fn (s) (match (json-parse s) ((Ok _) true) ((Err _) true))))
  (prop prefixes (fn (k j) (match (json-print j)
    ((Ok t) (match (json-parse (from-chars (take (bit-and k 63) (chars t)))) ((Ok _) true) ((Err _) true)))
    ((Err _) true))))
  (prop reparse (fn () (all (fn (d) (match (json-parse d) ((Ok j) (eq (json-parse (internal.ok-text (json-print j))) (Ok j))) ((Err _) false)))
    (internal.corpus))))
  (prop numbers (fn () (internal.parses-as json-parse (internal.number-cases))))
  (prop strings-escapes (fn () (internal.parses-as json-parse (internal.string-cases))))
  ; S5-3: objects keep their keys' order and duplicates.
  (prop structure (fn () (internal.parses-as json-parse (internal.structure-cases))))
  (prop errors (fn () (internal.parses-as json-parse (internal.error-cases))))
  ; 512 containers may be open at once; the 513th [ or { is refused at its offset.
  (prop depth (fn () (internal.array-depth-holds json-parse)))
  (prop deep-objects (fn () (internal.object-depth-holds json-parse))))

; ---------------------------------------------------------------- laws

; The printers agree with their models on every finite value (the internals they reach are
; mutated through these laws).
(law print-is-model (fn (a b c) (all (fn (j) (if (internal.finite? j) (eq (json-print j) (Ok (internal.print-model j))) true))
  (Cons a (Cons (internal.nest a b c) (Nil))))))
(law pretty-is-model (fn (k a b c) (let ((w (+ 1 (bit-and k 3))))
  (all (fn (j) (if (internal.finite? j) (eq (json-pretty w j) (Ok (internal.pretty-model (repeat w " ") "" j))) true))
    (Cons a (Cons (internal.nest a b c) (Nil)))))))
; s, and s past a long plain run between escapes back to back.
(law quote-is-model (fn (s k) (all (fn (t) (eq (join "" (reverse (internal.quoted "{\"" t "\":" (Nil))))
    (string-append "{" (string-append (internal.quote-model t) ":"))))
  (Cons s (Cons (string-append (repeat (+ 93 (bit-and k 63)) "x") (string-append "\"\n" (string-append s "\t\\"))) (Nil))))))
; bad-path's walks: the first bad element of an array or object, its index or key in front.
(law bad-path-composes (fn (a b k xs) (let ((first (fn (p q) (match (internal.bad-path a) ((Some r) (Some (Cons p r))) ((None) (option-map (fn (r) (Cons q r)) (internal.bad-path b)))))))
  (if (eq (internal.bad-path (JArr (Cons a (Cons b (Nil))))) (first "[0]" "[1]"))
    (if (eq (internal.bad-path (JObj (Cons (Pair "x" a) (Cons (Pair "y" b) (Nil))))) (first ".x" ".y"))
      (if (eq (internal.bad-path (JArr (append (map (fn (x) (JInt x)) xs) (Cons (JFloat (internal.non-finite k)) (Nil)))))
              (Some (Cons (string-append "[" (string-append (show (length xs)) "]")) (Nil))))
        (eq (internal.bad-path (JObj (append (map (fn (x) (Pair (show x) (JInt x))) xs) (Cons (Pair "k" (JArr (Cons (JFloat (internal.non-finite k)) (Nil)))) (Nil)))))
            (Some (Cons ".k" (Cons "[0]" (Nil)))))
        false)
      false)
    false))))
; The parser's internals, through the fixed cases and generated values read back from their
; compact and indented text. These laws repeat json-parse's properties on purpose: adequacy
; mutates only a spec's own subject, so the internals are mutated through the laws (LAW_TARGETS).
(law parse-fixtures (fn () (if (internal.parses-as json-parse (append (internal.number-cases) (append (internal.string-cases)
    (append (internal.structure-cases) (internal.error-cases)))))
  (all (fn (d) (match (json-parse d) ((Ok j) (internal.round-trips json-parse 0 j)) ((Err _) false))) (internal.corpus))
  false)))
; The depth bound, through the parser's recursion.
(law parse-array-depth (fn () (internal.array-depth-holds json-parse)))
(law parse-object-depth (fn () (internal.object-depth-holds json-parse)))
(law parse-round-trips (fn (k a b c s) (if (internal.round-trips json-parse (bit-and k 3) (internal.nest a b c))
  (eq (json-parse (internal.ok-text (json-print (JStr s)))) (Ok (JStr s)))
  false)))
