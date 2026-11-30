; std.char: ASCII character classes and case mapping. Other characters are never digits,
; letters or upper case, and to-upper/to-lower leave them unchanged.
(namespace std.char)
(use std.list)

; Models for the properties: each class as the list of its characters, and every ASCII code.
(def internal.digits "0123456789")
(def internal.uppers "ABCDEFGHIJKLMNOPQRSTUVWXYZ")
(def internal.lowers "abcdefghijklmnopqrstuvwxyz")
; Space, tab, newline, carriage return; VT (11) and FF (12) have no string escape.
(def internal.spaces " \t\n\r")
(def internal.codes (fn () (range 0 128)))

; Whether c is one of the characters of s.
(def internal.in? (fn (c s) (any (fn (i) (eq (string-char-at i s) c)) (range 0 (string-length s)))))
; The character of `to` at c's index in `from`, or c when `from` does not have it.
(def internal.translate (fn (c from to)
  (match (find (fn (i) (eq (string-char-at i from) c)) (range 0 (string-length from)))
    ((Some i) (string-char-at i to))
    ((None) c))))

(spec is-digit : (-> Char (! [] Bool))
  (prop ascii (fn () (all (fn (n) (let ((c (int->char n))) (eq (is-digit c) (internal.in? c internal.digits))))
                          (internal.codes))))
  (prop not-alpha (fn (c) (if (is-digit c) (not (is-alpha c)) true)))
  (prop non-ascii (fn () (not (is-digit #\é)))))
(def is-digit : (-> Char (! [] Bool)) (fn (c) (let ((n (char->int c))) (if (>= n 48) (<= n 57) false))))

(spec is-alpha : (-> Char (! [] Bool))
  (prop ascii (fn () (all (fn (n) (let ((c (int->char n)))
                            (eq (is-alpha c) (if (internal.in? c internal.uppers) true (internal.in? c internal.lowers)))))
                          (internal.codes))))
  (prop cased (fn (c) (eq (is-alpha c) (if (is-upper c) true (is-upper (to-upper c))))))
  (prop non-ascii (fn () (if (is-alpha #\é) false (not (is-alpha (int->char 192)))))))
(def is-alpha : (-> Char (! [] Bool)) (fn (c) (let ((n (char->int c)))
  (if (>= n 97) (<= n 122) (if (>= n 65) (<= n 90) false)))))

(spec is-upper : (-> Char (! [] Bool))
  (prop ascii (fn () (all (fn (n) (let ((c (int->char n))) (eq (is-upper c) (internal.in? c internal.uppers))))
                          (internal.codes))))
  (prop alpha (fn (c) (if (is-upper c) (is-alpha c) true)))
  (prop non-ascii (fn () (if (is-upper (int->char 192)) false (not (is-upper #\é))))))
(def is-upper : (-> Char (! [] Bool)) (fn (c) (let ((n (char->int c))) (if (>= n 65) (<= n 90) false))))

(spec is-space : (-> Char (! [] Bool))
  (prop ascii (fn () (all (fn (n) (let ((c (int->char n)))
                            (eq (is-space c) (if (internal.in? c internal.spaces) true (if (eq n 11) true (eq n 12))))))
                          (internal.codes))))
  (prop non-ascii (fn () (if (is-space (int->char 160)) false (not (is-space (int->char 8195)))))))
(def is-space : (-> Char (! [] Bool)) (fn (c) (let ((n (char->int c))) (if (eq n 32) true (if (>= n 9) (<= n 13) false)))))

(spec to-upper : (-> Char (! [exn] Char))
  (prop ascii (fn () (all (fn (n) (let ((c (int->char n)))
                            (eq (to-upper c) (internal.translate c internal.lowers internal.uppers))))
                          (internal.codes))))
  (prop idempotent (fn (c) (eq (to-upper (to-upper c)) (to-upper c))))
  (prop after-lower (fn (c) (eq (to-upper (to-lower c)) (to-upper c))))
  (prop non-ascii-fixed (fn (c) (if (>= (char->int c) 128) (eq (to-upper c) c) true)))
  (prop non-ascii (fn () (if (eq (to-upper #\é) #\é) (eq (to-upper (int->char 192)) (int->char 192)) false))))
(def to-upper : (-> Char (! [exn] Char)) (fn (c) (let ((n (char->int c)))
  (if (>= n 97) (if (<= n 122) (int->char (- n 32)) c) c))))

(spec to-lower : (-> Char (! [exn] Char))
  (prop ascii (fn () (all (fn (n) (let ((c (int->char n)))
                            (eq (to-lower c) (internal.translate c internal.uppers internal.lowers))))
                          (internal.codes))))
  (prop idempotent (fn (c) (eq (to-lower (to-lower c)) (to-lower c))))
  (prop after-upper (fn (c) (eq (to-lower (to-upper c)) (to-lower c))))
  (prop non-ascii-fixed (fn (c) (if (>= (char->int c) 128) (eq (to-lower c) c) true)))
  (prop non-ascii (fn () (if (eq (to-lower #\é) #\é) (eq (to-lower (int->char 192)) (int->char 192)) false))))
(def to-lower : (-> Char (! [exn] Char)) (fn (c) (let ((n (char->int c)))
  (if (>= n 65) (if (<= n 90) (int->char (+ n 32)) c) c))))
