; std.bytes: Bytes helpers: hex and base64 text, concatenation, search, splitting and a
; constant-time comparison. Offsets are byte offsets, as in the builtins (bytes-length,
; bytes-get, bytes-slice). The decoders read their text through string->bytes and look each
; byte up in a 256-entry table, so a non-ASCII char is just bytes outside the alphabet: no
; string operation is given an offset inside a char.
(namespace std.bytes)
(use std.list)
(use std.string)
(use std.int)

; ---------------------------------------------------------------- internals

; Every byte value in order: pure code builds Bytes by slicing it (no st).
(def internal.table : Bytes #x"000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")

; The one byte v, for v in 0..=255.
(spec internal.byte : (-> Int (! [exn] Bytes))
  (prop one (fn (k) (eq (bytes-length (internal.byte (bit-and k 255))) 1)))
  (prop value (fn (k) (let ((v (bit-and k 255))) (eq (bytes-get 0 (internal.byte v)) v))))
  (prop every (fn () (eq (map (fn (v) (bytes-get 0 (internal.byte v))) (range 0 256)) (range 0 256)))))
(def internal.byte : (-> Int (! [exn] Bytes)) (fn (v) (bytes-slice v (+ v 1) internal.table)))

; The model the concatenation properties compare with: a left fold of bytes-append.
(def internal.concat-model : (-> (List Bytes) (! [] Bytes)) (fn (bs) (fold (fn (acc b) (bytes-append acc b)) #x"" bs)))
; One level of a balanced concatenation: (a b c d e) -> (ab cd e).
(spec internal.pairs : (-> (List Bytes) (! [] (List Bytes)))
  (prop half (fn (bs) (let ((n (length bs)) (m (length (internal.pairs bs))))
    (if (eq (* 2 m) n) true (eq (- (* 2 m) 1) n)))))
  (prop concats-alike (fn (bs) (eq (internal.concat-model (internal.pairs bs)) (internal.concat-model bs))))
  (prop example (fn () (eq (internal.pairs (Cons #x"01" (Cons #x"02" (Cons #x"03" (Nil))))) (Cons #x"0102" (Cons #x"03" (Nil)))))))
(def internal.pairs : (-> (List Bytes) (! [] (List Bytes))) (fn (bs) (match bs ((Nil) (Nil))
  ((Cons a r) (match r ((Nil) bs) ((Cons b rest) (Cons (bytes-append a b) (internal.pairs rest))))))))
; total: pairs maps a list of two or more to one of ceil(n/2) < n.
(def internal.concat : (-> (List Bytes) (! [div] Bytes)) (fn (bs) (match bs ((Nil) #x"")
  ((Cons a r) (match r ((Nil) a) ((Cons _ _) (internal.concat (internal.pairs bs))))))))
(assume-total internal.concat)

; (f i) (f (+ i step)) … for count indices: (map f (range …)) without building the range, which
; keeps the encoders within the eval budget on large inputs.
(spec internal.map-strided : (forall (a e) (-> (-> Int (! e a)) Int Int Int (! e (List a))))
  (prop model (fn (i k s) (let ((count (- (bit-and k 15) 2)) (step (- (bit-and s 7) 3)) (f (fn (x) (+ (* 3 x) 1))))
    (eq (internal.map-strided f i count step) (map (fn (j) (f (+ i (* step j)))) (range 0 count))))))
  (prop examples (fn () (if (eq (internal.map-strided (fn (x) x) 5 3 2) (Cons 5 (Cons 7 (Cons 9 (Nil)))))
    (if (eq (internal.map-strided (fn (x) x) 5 0 2) (Nil)) (eq (internal.map-strided (fn (x) x) 5 -1 2) (Nil)) false) false))))
; total: count falls by one on every call and the recursion stops once count <= 0, so there are
; max(0, count) calls, whatever i and step are (i + step may wrap, but it never decides when to
; stop).
(def internal.map-strided : (forall (a e) (-> (-> Int (! e a)) Int Int Int (! [div | e] (List a)))) (fn (f i count step)
  (if (< 0 count) (let ((x (f i))) (Cons x (internal.map-strided f (+ i step) (- count 1) step))) (Nil))))
(assume-total internal.map-strided)

; The char codes of s.
(def internal.codes : (-> String (! [exn] (List Int))) (fn (s) (map char->int (chars s))))
; The index of c in xs, or none when it is not there.
(def internal.position : (-> Int Int (List Int) (! [] Int)) (fn (none c xs)
  (match (find (fn (p) (match p ((Pair _ x) (eq x c)))) (enumerate xs)) ((Some (Pair i _)) i) ((None) none))))

; For each byte, its value as a hex digit (either case), or 16.
(def internal.hex-values : Bytes #x"10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101000010203040506070809101010101010100a0b0c0d0e0f10101010101010101010101010101010101010101010101010100a0b0c0d0e0f101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010")
; The model: c's index in the lowercase digits; failing that, its index in the uppercase ones;
; failing that, 16 (the inner position is the outer one's value when c is not found).
(spec internal.hex-values : Bytes
  (prop model (fn () (let ((lower (internal.codes "0123456789abcdef")) (upper (internal.codes "0123456789ABCDEF")))
    (eq (map (fn (c) (bytes-get c internal.hex-values)) (range 0 256))
        (map (fn (c) (internal.position (internal.position 16 c upper) c lower)) (range 0 256)))))))
; Each byte's two lowercase hex digits, in order: the hex text of byte v is at 2v.
(spec internal.hex-pairs : String
  (prop model (fn () (let ((d "0123456789abcdef"))
    (eq internal.hex-pairs (join "" (map (fn (v) (let ((hi (/ v 16)) (lo (% v 16)))
      (string-append (substring hi (+ hi 1) d) (substring lo (+ lo 1) d)))) (range 0 256))))))))
(def internal.hex-pairs : String "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")

; RFC 4648 §4's alphabet: the char for each 6-bit value.
(def internal.alphabet : String "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/")
; For each byte, its 6-bit value as a base64 char, or 64 for any other byte ('=' included).
(def internal.b64-values : Bytes #x"404040404040404040404040404040404040404040404040404040404040404040404040404040404040403e4040403f3435363738393a3b3c3d40404040404040000102030405060708090a0b0c0d0e0f101112131415161718194040404040401a1b1c1d1e1f202122232425262728292a2b2c2d2e2f3031323340404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040")
(spec internal.b64-values : Bytes
  (prop model (fn () (let ((xs (internal.codes internal.alphabet)))
    (eq (map (fn (c) (bytes-get c internal.b64-values)) (range 0 256)) (map (fn (c) (internal.position 64 c xs)) (range 0 256)))))))
; The 48 bytes whose base64 is internal.alphabet: every char once, in order.
(def internal.alphabet-bytes : Bytes #x"00108310518720928b30d38f41149351559761969b71d79f8218a39259a7a29aabb2dbafc31cb3d35db7e39ebbf3dfbf")
; The base64 char for the 6-bit value k.
(def internal.b64char : (-> Int (! [exn] String)) (fn (k) (substring k (+ k 1) internal.alphabet)))

; s with A-F lowercased: the text to-hex gives back for a hex string.
(def internal.ascii-lower : (-> String (! [exn] String)) (fn (s) (from-chars (map (fn (c)
  (let ((k (char->int c))) (if (if (<= 65 k) (<= k 70) false) (int->char (+ k 32)) c))) (chars s)))))
; s with a-f uppercased.
(def internal.ascii-upper : (-> String (! [exn] String)) (fn (s) (from-chars (map (fn (c)
  (let ((k (char->int c))) (if (if (<= 97 k) (<= k 102) false) (int->char (- k 32)) c))) (chars s)))))
; Every byte value at each of the three offsets of a base64 group.
(def internal.every-offset : (-> Unit (! [] (List Bytes))) (fn ()
  (Cons internal.table (Cons (bytes-append #x"00" internal.table) (Cons (bytes-append #x"0000" internal.table) (Nil))))))
; The first offset of n in h at or after i, or None (also when i is past the end).
(def internal.index-model-from : (-> Bytes Bytes Int (! [exn] (Option Int))) (fn (n h i)
  (if (< (bytes-length h) i) (None)
    (match (internal.index-model n (bytes-slice i (bytes-length h) h)) ((Some j) (Some (+ i j))) ((None) (None))))))
; The first offset of n in h, or None: the model of bytes-index-of.
(def internal.index-model : (-> Bytes Bytes (! [exn] (Option Int))) (fn (n h)
  (find (fn (i) (bytes-starts-with n (bytes-slice i (bytes-length h) h))) (range 0 (+ (bytes-length h) 1)))))

; ---------------------------------------------------------------- hex

(spec to-hex : (-> Bytes (! [exn] String))
  (prop example (fn () (eq (to-hex #x"00ff10a5") "00ff10a5")))
  (prop empty (fn () (eq (to-hex #x"") "")))
  (prop every-byte (fn () (eq (from-hex (to-hex internal.table)) (Some internal.table))))
  (prop length (fn (b) (eq (string-length (to-hex b)) (* 2 (bytes-length b)))))
  (prop appends (fn (a b) (eq (to-hex (bytes-append a b)) (string-append (to-hex a) (to-hex b))))))
(def to-hex : (-> Bytes (! [exn] String)) (fn (b)
  (join "" (internal.map-strided (fn (i) (let ((v (* 2 (bytes-get i b)))) (substring v (+ v 2) internal.hex-pairs)))
    0 (bytes-length b) 1))))

(spec from-hex : (-> String (! [exn] (Option Bytes)))
  (prop round-trip (fn (b) (eq (from-hex (to-hex b)) (Some b))))
  (prop upper (fn (b) (eq (from-hex (internal.ascii-upper (to-hex b))) (Some b))))
  (prop example (fn () (eq (from-hex "00FFaB9e") (Some #x"00ffab9e"))))
  (prop canonical (fn (s) (match (from-hex s) ((None) true) ((Some b) (eq (to-hex b) (internal.ascii-lower s))))))
  (prop rejects (fn () (all (fn (s) (eq (from-hex s) (None)))
    (Cons "0" (Cons "0g" (Cons "g0" (Cons " 00" (Cons "000" (Cons "éé" (Cons "0é" (Cons "é0" (Cons "00:0" (Cons "0/" (Nil)))))))))))))))
; A pair that is not two hex digits gives #x"" instead of its byte, so the result comes out short;
; so does an odd length (the last char is in no pair).
(def from-hex : (-> String (! [exn] (Option Bytes))) (fn (s)
  (let ((t (string->bytes s)))
    (let ((n (bytes-length t)))
      (let ((out (bytes-concat (internal.map-strided (fn (i)
              (let ((hi (bytes-get (bytes-get i t) internal.hex-values)) (lo (bytes-get (bytes-get (+ i 1) t) internal.hex-values)))
                (if (< hi 16) (if (< lo 16) (internal.byte (+ (* 16 hi) lo)) #x"") #x"")))
            0 (/ n 2) 2))))
        (if (eq (* 2 (bytes-length out)) n) (Some out) (None)))))))

; ---------------------------------------------------------------- base64

(spec to-base64 : (-> Bytes (! [exn] String))
  (prop rfc4648 (fn () (eq (map to-base64 (Cons #x"" (Cons #x"66" (Cons #x"666f" (Cons #x"666f6f" (Cons #x"666f6f62" (Cons #x"666f6f6261" (Cons #x"666f6f626172" (Cons #x"00ff10" (Nil))))))))))
    (Cons "" (Cons "Zg==" (Cons "Zm8=" (Cons "Zm9v" (Cons "Zm9vYg==" (Cons "Zm9vYmE=" (Cons "Zm9vYmFy" (Cons "AP8Q" (Nil))))))))))))
  (prop every-char (fn () (eq (to-base64 internal.alphabet-bytes)
    internal.alphabet)))
  (prop every-byte (fn () (all (fn (b) (eq (from-base64 (to-base64 b)) (Some b))) (internal.every-offset))))
  (prop tails (fn () (eq (map to-base64 (Cons #x"ff" (Cons #x"ffff" (Cons #x"ffffff" (Cons #x"fbff" (Nil))))))
    (Cons "/w==" (Cons "//8=" (Cons "////" (Cons "+/8=" (Nil))))))))
  (prop length (fn (b) (eq (string-length (to-base64 b)) (* 4 (/ (+ (bytes-length b) 2) 3)))))
  (prop appends (fn (a b) (let ((a3 (bytes-concat (Cons a (Cons a (Cons a (Nil)))))))
    (eq (to-base64 (bytes-append a3 b)) (string-append (to-base64 a3) (to-base64 b)))))))
; Each group of 3 bytes x0 x1 x2 is 4 chars of 6 bits each; a last group of 1 or 2 bytes has
; zero bits after them and ends in == or =.
(def to-base64 : (-> Bytes (! [exn] String)) (fn (b)
  (let ((n (bytes-length b)))
    (join "" (internal.map-strided (fn (i)
      (let ((x0 (bytes-get i b)) (rest (- n i)))
        (let ((c0 (internal.b64char (/ x0 4))) (h1 (* 16 (% x0 4))))
          (if (< rest 2) (string-append c0 (string-append (internal.b64char h1) "=="))
            (let ((x1 (bytes-get (+ i 1) b)))
              (let ((c1 (internal.b64char (+ h1 (/ x1 16)))) (h2 (* 4 (% x1 16))))
                (if (< rest 3) (string-append c0 (string-append c1 (string-append (internal.b64char h2) "=")))
                  (let ((x2 (bytes-get (+ i 2) b)))
                    (string-append c0 (string-append c1 (string-append (internal.b64char (+ h2 (/ x2 64)))
                      (internal.b64char (% x2 64)))))))))))))
      0 (/ (+ n 2) 3) 3)))))

(spec from-base64 : (-> String (! [exn] (Option Bytes)))
  (prop round-trip (fn (b) (eq (from-base64 (to-base64 b)) (Some b))))
  (prop canonical (fn (s) (match (from-base64 s) ((None) true) ((Some b) (eq (to-base64 b) s)))))
  (prop rfc4648 (fn () (eq (map from-base64 (Cons "" (Cons "Zg==" (Cons "Zm8=" (Cons "Zm9v" (Cons "Zm9vYg==" (Cons "Zm9vYmE=" (Cons "Zm9vYmFy" (Cons "+/8=" (Nil))))))))))
    (Cons (Some #x"") (Cons (Some #x"66") (Cons (Some #x"666f") (Cons (Some #x"666f6f") (Cons (Some #x"666f6f62") (Cons (Some #x"666f6f6261")
      (Cons (Some #x"666f6f626172") (Cons (Some #x"fbff") (Nil))))))))))))
  (prop every-byte (fn () (all (fn (b) (eq (from-base64 (to-base64 b)) (Some b))) (internal.every-offset))))
  (prop every-char (fn () (eq (from-base64 internal.alphabet)
    (Some internal.alphabet-bytes))))
  (prop rejects (fn () (all (fn (s) (eq (from-base64 s) (None)))
    (Cons "Zg" (Cons "Zg=" (Cons "Z===" (Cons "Zh==" (Cons "Zm9=" (Cons "Zm9v\n" (Cons "Zm 9v" (Cons "Zg==Zg==" (Cons "=Zm9"
    (Cons "Zm-v" (Cons "Zm9vé===" (Cons "Zm9vé==" (Cons "Zm=v" (Cons "Zm9vZm=v" (Cons "Zm8=Zm9v" (Cons "Zm 9" (Cons "Zm9\n" (Nil))))))))))))))))))))))
; A group of 4 chars holds k bytes: 3, or in the last group 2 (xxx=) or 1 (xx==); its = chars
; are read as A (code 65), which is 0. The bits past those k bytes (the low bits of the last char
; before the =) must be zero, so each Bytes has exactly one encoding. A group that is not valid
; gives #x"" instead of its bytes, so the result comes out short.
(def from-base64 : (-> String (! [exn] (Option Bytes))) (fn (s)
  (let ((t (string->bytes s)))
    (let ((n (bytes-length t)))
      (if (eq (% n 4) 0)
        (let ((m (- n 4)))
          (let ((pads (if (eq n 0) 0 (if (eq (bytes-get (+ m 3) t) 61) (if (eq (bytes-get (+ m 2) t) 61) 2 1) 0))))
            (let ((out (bytes-concat (internal.map-strided (fn (i)
                    (let ((k (if (eq i m) (- 3 pads) 3)))
                      (let ((v0 (bytes-get (bytes-get i t) internal.b64-values))
                            (v1 (bytes-get (bytes-get (+ i 1) t) internal.b64-values))
                            (v2 (bytes-get (if (< k 2) 65 (bytes-get (+ i 2) t)) internal.b64-values))
                            (v3 (bytes-get (if (< k 3) 65 (bytes-get (+ i 3) t)) internal.b64-values)))
                        (if (< v0 64) (if (< v1 64) (if (< v2 64) (if (< v3 64)
                          (let ((w (+ (* 262144 v0) (+ (* 4096 v1) (+ (* 64 v2) v3)))))
                            (if (eq (% w (if (< k 2) 65536 (if (< k 3) 256 1))) 0)
                              (bytes-slice 0 k (bytes-append (internal.byte (/ w 65536))
                                (bytes-append (internal.byte (% (/ w 256) 256)) (internal.byte (% w 256)))))
                              #x""))
                          #x"") #x"") #x"") #x""))))
                  0 (/ n 4) 4))))
              (if (eq (bytes-length out) (- (* 3 (/ n 4)) pads)) (Some out) (None)))))
        (None))))))

; ---------------------------------------------------------------- concat, search, split, compare

; is-fold says what concat-is-fold says: a public term needs a spec prop, and only the law's run
; mutates internal.concat and internal.pairs (LAW_TARGETS).
(spec bytes-concat : (-> (List Bytes) (! [] Bytes))
  (prop is-fold (fn (bs) (eq (bytes-concat bs) (internal.concat-model bs))))
  (prop example (fn () (eq (bytes-concat (Cons #x"01" (Cons #x"" (Cons #x"0203" (Nil))))) #x"010203"))))
; Pairwise, so each byte is copied about log2 (length bs) times, not once per later part.
(def bytes-concat : (-> (List Bytes) (! [] Bytes)) (fn (bs) (internal.concat bs)))
; bytes-concat's work is in internal.concat and internal.pairs; the gate also mutates them under
; this law (LAW_TARGETS).
(law concat-is-fold (fn (bs) (eq (bytes-concat bs) (internal.concat-model bs))))

(spec bytes-split-at : (-> Int Bytes (! [exn] (Pair Bytes Bytes)))
  (prop rejoins (fn (b i) (match (bytes-split-at i b) ((Pair x y) (eq (bytes-append x y) b)))))
  (prop left-length (fn (b i) (match (bytes-split-at i b) ((Pair x _)
    (eq (bytes-length x) (if (< i 0) 0 (if (> i (bytes-length b)) (bytes-length b) i)))))))
  (prop small (fn (b k) (let ((i (- (bit-and k 7) 2))) (match (bytes-split-at i b) ((Pair x _)
    (eq (bytes-length x) (if (< i 0) 0 (if (> i (bytes-length b)) (bytes-length b) i))))))))
  (prop examples (fn () (if (eq (bytes-split-at 1 #x"010203") (Pair #x"01" #x"0203"))
    (if (eq (bytes-split-at -1 #x"0102") (Pair #x"" #x"0102")) (eq (bytes-split-at 5 #x"0102") (Pair #x"0102" #x"")) false) false))))
(def bytes-split-at : (-> Int Bytes (! [exn] (Pair Bytes Bytes))) (fn (i b)
  (let ((n (bytes-length b)))
    (let ((j (clamp 0 n i)))
      (Pair (bytes-slice 0 j b) (bytes-slice j n b))))))

(spec bytes-starts-with : (-> Bytes Bytes (! [exn] Bool))
  (prop prefix (fn (p b) (bytes-starts-with p (bytes-append p b))))
  (prop model (fn (b p) (eq (bytes-starts-with p b)
    (if (<= (bytes-length p) (bytes-length b)) (eq (bytes-slice 0 (bytes-length p) b) p) false))))
  (prop examples (fn () (if (bytes-starts-with #x"" #x"01") (if (not (bytes-starts-with #x"0102" #x"01"))
    (not (bytes-starts-with #x"02" #x"0102")) false) false))))
; The first (length prefix) bytes of b (all of b when it is shorter) are prefix.
(def bytes-starts-with : (-> Bytes Bytes (! [exn] Bool)) (fn (prefix b)
  (match (bytes-split-at (bytes-length prefix) b) ((Pair x _) (eq x prefix)))))

; The first offset >= i at which needle occurs in b, or None; it stops at the first match.
(spec internal.index-from : (-> Bytes Bytes Int (! [exn] (Option Int)))
  (prop model (fn (h n k) (let ((i (bit-and k 7)))
    (eq (internal.index-from n h i) (internal.index-model-from n h i)))))
  (prop planted (fn (a n b k) (let ((i (bit-and k 7)) (h (bytes-append a (bytes-append n b))))
    (eq (internal.index-from n h i) (internal.index-model-from n h i)))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair n (Pair h i)) r) (eq (internal.index-from n h i) r))))
    (Cons (Pair (Pair #x"" (Pair #x"" 0)) (Some 0)) (Cons (Pair (Pair #x"0a" (Pair #x"" 0)) (None))
    (Cons (Pair (Pair #x"0a" (Pair #x"610a620a" 0)) (Some 1)) (Cons (Pair (Pair #x"0a" (Pair #x"610a620a" 2)) (Some 3))
    (Cons (Pair (Pair #x"0a" (Pair #x"610a620a" 4)) (None)) (Cons (Pair (Pair #x"6161" (Pair #x"616161" 0)) (Some 0))
    (Cons (Pair (Pair #x"0d0a" (Pair #x"0d0d0a" 0)) (Some 1)) (Cons (Pair (Pair #x"0d0a" (Pair #x"0d" 0)) (None))
    (Cons (Pair (Pair #x"ab" (Pair #x"ab" 1)) (None)) (Cons (Pair (Pair #x"" (Pair #x"ab" 1)) (Some 1))
    (Cons (Pair (Pair #x"" (Pair #x"ab" 2)) (None)) (Nil))))))))))))))))
; total: each call returns, or recurses with i + 1; it returns None once i + (bytes-length needle)
; > (bytes-length b), so it makes at most (bytes-length b) - (bytes-length needle) - i + 2 calls
; (one when i is already past the end).
(def internal.index-from : (-> Bytes Bytes Int (! [exn div] (Option Int))) (fn (needle b i)
  (let ((j (+ i (bytes-length needle))))
    (if (< (bytes-length b) j) (None)
      (if (eq (bytes-slice i j b) needle) (Some i) (internal.index-from needle b (+ i 1)))))))
(assume-total internal.index-from)

(spec bytes-index-of : (-> Bytes Bytes (! [exn] (Option Int)))
  (prop model (fn (h n) (eq (bytes-index-of n h) (internal.index-model n h))))
  (prop inside (fn (a n b) (match (bytes-index-of n (bytes-append a (bytes-append n b)))
    ((Some i) (<= i (bytes-length a))) ((None) false))))
  (prop examples (fn () (eq (map (fn (p) (match p ((Pair n h) (bytes-index-of n h))))
    (Cons (Pair #x"0203" #x"0102030203") (Cons (Pair #x"03" #x"010203") (Cons (Pair #x"0102" #x"0102")
    (Cons (Pair #x"" #x"") (Cons (Pair #x"0103" #x"010203") (Cons (Pair #x"010203" #x"0102") (Nil))))))))
    (Cons (Some 1) (Cons (Some 2) (Cons (Some 0) (Cons (Some 0) (Cons (None) (Cons (None) (Nil)))))))))))
(def bytes-index-of : (-> Bytes Bytes (! [exn] (Option Int))) (fn (needle b) (internal.index-from needle b 0)))

(spec bytes-eq-ct : (-> Bytes Bytes (! [exn] Bool))
  (prop is-eq (fn (a b) (eq (bytes-eq-ct a b) (eq a b))))
  (prop reflexive (fn (a) (bytes-eq-ct a a)))
  (prop one-byte-differs (fn (a b x) (let ((k (bit-and x 255)) (c (bytes-append a (bytes-append (internal.byte 0) b))))
    (eq (bytes-eq-ct c (bytes-append a (bytes-append (internal.byte k) b))) (eq k 0)))))
  (prop examples (fn () (if (not (bytes-eq-ct #x"000001" #x"000000")) (if (not (bytes-eq-ct #x"0101" #x"0000"))
    (if (not (bytes-eq-ct #x"01" #x"0101")) (bytes-eq-ct #x"" #x"") false) false) false))))
; When the lengths agree it reads every byte of both, whatever they hold: the differences are
; or-ed together and tested once at the end.
(def bytes-eq-ct : (-> Bytes Bytes (! [exn] Bool)) (fn (a b)
  (let ((n (bytes-length a)))
    (if (eq n (bytes-length b))
      (eq (fold (fn (d i) (bit-or d (bit-xor (bytes-get i a) (bytes-get i b)))) 0 (range 0 n)) 0)
      false))))
