; std.json: JSON values (RFC 8259), their accessors and printing. Json is transparent: every
; constructor value is valid JSON, and the constructors are the API. Integer literals are JInt
; (63-bit) and every other number JFloat (S5-2); an object is its ordered key list, duplicates
; kept (S5-3). Subject last (S1): `(json-get key j)`, `(json-at i j)`, `(json-pretty indent j)`.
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
