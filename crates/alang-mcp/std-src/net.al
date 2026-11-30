; std.net: addresses, byte splitting, Streams (plain or TLS), a buffered reader over a Stream,
; connect-within, tls-connect-within and serve, over the socket builtins (tcp-connect,
; tcp-listen, tcp-accept, tcp-read, tcp-write, tcp-close, listener-close) and the TLS builtins
; (tls-connect, tls-read, tls-write, tls-close). The pure core (addresses and splitting) is
; specified; the shells do io, so they have no specs (each carries an `io-shell:` note saying
; which builtins it uses).
(namespace std.net)
(use std.list)
(use std.option)
(use std.string)
(use std.char)
(use std.int)

; A generated Int n as one of 0 .. m - 1 (m > 0); abs would leave the least Int negative.
(def internal.below (fn (n m) (% (if (< n 0) (- -1 n) n) m)))

; ---------------------------------------------------------------- addresses

; A host (a name or an IP literal, without brackets) and a port.
(data Addr (NetAddr String Int))

; Whether c may appear in a host: not a control byte, space, DEL, [ or ]. The builtins answer
; (Err (HostNotFound)) for a host with a byte <= 0x20 or 0x7f without asking the resolver.
(spec internal.host-char? : (-> Char (! [] Bool))
  (prop examples (fn () (all (fn (p) (match p ((Pair n r) (eq (internal.host-char? (int->char n)) r))))
    (Cons (Pair 0 false) (Cons (Pair 9 false) (Cons (Pair 10 false) (Cons (Pair 31 false)
    (Cons (Pair 32 false) (Cons (Pair 33 true) (Cons (Pair 58 true) (Cons (Pair 90 true)
    (Cons (Pair 91 false) (Cons (Pair 92 true) (Cons (Pair 93 false) (Cons (Pair 97 true)
    (Cons (Pair 126 true) (Cons (Pair 127 false) (Cons (Pair 128 true) (Cons (Pair 233 true)
    (Cons (Pair 20013 true) (Nil))))))))))))))))))))))
(def internal.host-char? (fn (c) (let ((k (char->int c)))
  (if (<= k 32) false (if (eq k 127) false (if (eq c #\[) false (not (eq c #\]))))))))

; A port: one or more ASCII digits, at most 65535. No sign, leading zeros allowed.
(spec internal.port : (-> String (! [exn] (Option Int)))
  (prop shown (fn (n) (let ((p (internal.below n 65536))) (eq (internal.port (from-int p)) (Some p)))))
  (prop zeros (fn (n) (let ((p (internal.below n 65536))) (eq (internal.port (string-append "00" (from-int p))) (Some p)))))
  (prop too-big (fn (n) (let ((p (+ 65536 (internal.below n 1000000))))
    (eq (internal.port (from-int p)) (None)))))
  (prop non-digit (fn (n c) (if (is-digit c) true
    (eq (internal.port (string-append (from-int (internal.below n 65536)) (char->string c))) (None)))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (internal.port s) r))))
    (Cons (Pair "0" (Some 0)) (Cons (Pair "65535" (Some 65535)) (Cons (Pair "080" (Some 80))
    (Cons (Pair "65536" (None)) (Cons (Pair "" (None)) (Cons (Pair "-1" (None)) (Cons (Pair "+1" (None))
    (Cons (Pair "-0" (None)) (Cons (Pair " 1" (None)) (Cons (Pair "99999999999999999999999" (None))
    (Nil)))))))))))))))
(def internal.port (fn (s) (match (chars s)
  ((Nil) (None))
  (cs (if (all is-digit cs)
          (match (to-int s) ((Some n) (if (<= n 65535) (Some n) (None))) ((None) (None)))
          (None))))))

; A generated string as a valid host: each char a host may not hold becomes x, and "" is "h".
(def internal.as-host (fn (s) (let ((h (from-chars (map (fn (c) (if (internal.host-char? c) c #\x)) (chars s)))))
  (if (eq h "") "h" h))))

(spec addr-show : (-> Addr (! [exn] String))
  (prop plain (fn (m n) (let ((h (replace ":" "-" (internal.as-host m))))
    (eq (addr-show (NetAddr h n)) (string-append h (string-append ":" (from-int n)))))))
  (prop bracketed (fn (a b n) (let ((h (string-append a (string-append ":" b))))
    (eq (addr-show (NetAddr h n)) (string-append "[" (string-append h (string-append "]:" (from-int n))))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair a r) (eq (addr-show a) r))))
    (Cons (Pair (NetAddr "localhost" 8080) "localhost:8080") (Cons (Pair (NetAddr "1.2.3.4" 80) "1.2.3.4:80")
    (Cons (Pair (NetAddr "::1" 80) "[::1]:80") (Cons (Pair (NetAddr "h" 0) "h:0")
    (Cons (Pair (NetAddr "::" 65535) "[::]:65535") (Nil))))))))))
(def addr-show : (-> Addr (! [exn] String)) (fn (a) (match a ((NetAddr h p)
  (let ((hp (string-append ":" (from-int p))))
    (match (string-find ":" h)
      ((Some _) (string-append "[" (string-append h (string-append "]" hp))))
      ((None) (string-append h hp))))))))

(spec addr-parse : (-> String (! [exn] (Option Addr)))
  (prop round-trip (fn (m n) (let ((a (NetAddr (internal.as-host m) (internal.below n 65536))))
    (eq (addr-parse (addr-show a)) (Some a)))))
  (prop bad-port (fn (m n) (let ((h (internal.as-host m)))
    (eq (addr-parse (addr-show (NetAddr h (+ 65536 (internal.below n 1000000))))) (None)))))
  (prop bad-host-char (fn (a b n c) (if (internal.host-char? c) true
    (let ((h (string-append (internal.as-host a) (string-append (char->string c) (internal.as-host b)))))
      (eq (addr-parse (string-append "[" (string-append h (string-append "]:" (from-int (internal.below n 65536))))))
          (None))))))
  (prop unbracketed-colon (fn (a b n) (let ((h (string-append (internal.as-host a) (string-append ":" (internal.as-host b)))))
    (eq (addr-parse (string-append h (string-append ":" (from-int (internal.below n 65536))))) (None)))))
  (prop rejects (fn () (all (fn (s) (eq (addr-parse s) (None)))
    (Cons "" (Cons "h" (Cons "h:" (Cons ":80" (Cons "h:65536" (Cons "h:-1" (Cons "h:+1" (Cons "::1:80"
    (Cons "[::1]" (Cons "[::1:80" (Cons "a b:1" (Cons "[]:80" (Cons "[::1]80" (Cons "[::1]x:80"
    (Cons "[a[b]:1" (Cons "a]b:1" (Cons "h:1:2" (Cons "h:8 0" (Cons "a\tb:1" (Nil)))))))))))))))))))))))
  (prop accepts (fn () (all (fn (p) (match p ((Pair s r) (eq (addr-parse s) (Some r)))))
    (Cons (Pair "localhost:8080" (NetAddr "localhost" 8080)) (Cons (Pair "1.2.3.4:80" (NetAddr "1.2.3.4" 80))
    (Cons (Pair "[::1]:80" (NetAddr "::1" 80)) (Cons (Pair "h:0" (NetAddr "h" 0))
    (Cons (Pair "[h]:1" (NetAddr "h" 1)) (Cons (Pair "é:65535" (NetAddr "é" 65535))
    (Cons (Pair "[fe80::1%en0]:443" (NetAddr "fe80::1%en0" 443)) (Nil))))))))))))
(def addr-parse : (-> String (! [exn] (Option Addr))) (fn (s)
  (let ((make (fn (h p) (if (eq h "") (None)
                          (if (all internal.host-char? (chars h))
                              (option-map (fn (n) (NetAddr h n)) (internal.port p))
                              (None)))))
        (n (string-length s)))
    (if (starts-with "[" s)
        (match (string-find "]" s)
          ((None) (None))
          ((Some i) (if (starts-with ":" (substring (+ i 1) n s))
                        (make (substring 1 i s) (substring (+ i 2) n s))
                        (None))))
        (match (string-find ":" s)
          ((None) (None))
          ((Some i) (make (substring 0 i s) (substring (+ i 1) n s))))))))

; ---------------------------------------------------------------- byte splitting

; The first offset j >= i where d occurs in b (j + |d| <= |b|), or None.
(spec internal.find-from : (-> Bytes Bytes Int (! [exn] (Option Int)))
  (prop model (fn (ns ms k) (let ((b (internal.sample ns)) (d (internal.sample ms)))
    (let ((i (internal.below k (+ 1 (bytes-length b)))))
      (eq (internal.find-from b d i) (internal.find-model b d i))))))
  (prop planted (fn (a d c) (let ((b (bytes-append a (bytes-append d c))))
    (eq (internal.find-from b d 0) (internal.find-model b d 0)))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair b (Pair d i)) r) (eq (internal.find-from b d i) r))))
    (Cons (Pair (Pair #x"" (Pair #x"" 0)) (Some 0)) (Cons (Pair (Pair #x"" (Pair #x"0a" 0)) (None))
    (Cons (Pair (Pair #x"610a620a" (Pair #x"0a" 0)) (Some 1)) (Cons (Pair (Pair #x"610a620a" (Pair #x"0a" 2)) (Some 3))
    (Cons (Pair (Pair #x"610a620a" (Pair #x"0a" 4)) (None)) (Cons (Pair (Pair #x"616161" (Pair #x"6161" 0)) (Some 0))
    (Cons (Pair (Pair #x"0d0d0a" (Pair #x"0d0a" 0)) (Some 1)) (Cons (Pair (Pair #x"0d" (Pair #x"0d0a" 0)) (None))
    (Cons (Pair (Pair #x"ab" (Pair #x"ab" 1)) (None)) (Cons (Pair (Pair #x"ab" (Pair #x"" 1)) (Some 1))
    (Nil)))))))))))))))
(def internal.find-from (fn (b d i) (let ((j (+ i (bytes-length d))))
  (if (> j (bytes-length b)) (None)
    (if (eq (bytes-slice i j b) d) (Some i) (internal.find-from b d (+ i 1)))))))
(assume-total internal.find-from)
; total: each call either returns or recurses with i + 1, and it returns once i + |d| > |b|; so
; it makes at most |b| - |d| - i + 2 calls (one when i is already past the end).

; Model: the first offset of range i .. |b| - |d| where d occurs.
(def internal.find-model (fn (b d i) (let ((k (bytes-length d)))
  (find (fn (j) (eq (bytes-slice j (+ j k) b) d)) (range i (+ 1 (- (bytes-length b) k)))))))
; Bytes from generated Ints over a small alphabet: \n, \r, a and 0xff, so the delimiters come up.
(def internal.sym (fn (n) (let ((k (internal.below n 4)))
  (if (eq k 0) #x"0a" (if (eq k 1) #x"0d" (if (eq k 2) #x"61" #x"ff"))))))
(def internal.sample (fn (ns) (fold (fn (b n) (bytes-append b (internal.sym n))) #x"" ns)))
; The same alphabet without \n.
(def internal.sample-no-nl (fn (ns) (fold (fn (b n) (bytes-append b (let ((k (internal.below n 3)))
  (if (eq k 0) #x"0d" (if (eq k 1) #x"61" #x"ff"))))) #x"" ns)))
; b without one trailing \r.
(def internal.drop-cr (fn (b) (let ((n (bytes-length b)))
  (if (eq n 0) b (if (eq (bytes-get (- n 1) b) 13) (bytes-slice 0 (- n 1) b) b)))))

(spec split-line : (-> Bytes (! [exn] (Option (Pair Bytes Bytes))))
  (prop model (fn (ns) (let ((b (internal.sample ns)))
    (eq (split-line b)
        (match (internal.find-model b #x"0a" 0)
          ((None) (None))
          ((Some i) (Some (Pair (internal.drop-cr (bytes-slice 0 i b))
                                (bytes-slice (+ i 1) (bytes-length b) b)))))))))
  (prop planted (fn (ns ms) (let ((l (internal.sample-no-nl ns)) (r (internal.sample ms)))
    (eq (split-line (bytes-append l (bytes-append #x"0a" r))) (Some (Pair (internal.drop-cr l) r))))))
  (prop crlf (fn (ns ms) (let ((l (internal.sample-no-nl ns)) (r (internal.sample ms)))
    (eq (split-line (bytes-append l (bytes-append #x"0d0a" r))) (Some (Pair l r))))))
  (prop no-newline (fn (ns) (eq (split-line (internal.sample-no-nl ns)) (None))))
  (prop examples (fn () (all (fn (p) (match p ((Pair b r) (eq (split-line b) r))))
    (Cons (Pair #x"" (None)) (Cons (Pair #x"616263" (None)) (Cons (Pair #x"0a" (Some (Pair #x"" #x"")))
    (Cons (Pair #x"0d0a" (Some (Pair #x"" #x""))) (Cons (Pair #x"0d0d0a" (Some (Pair #x"0d" #x"")))
    (Cons (Pair #x"610d0a62630a" (Some (Pair #x"61" #x"62630a"))) (Cons (Pair #x"610d620a" (Some (Pair #x"610d62" #x"")))
    (Cons (Pair #x"0a0a" (Some (Pair #x"" #x"0a"))) (Cons (Pair #x"0d" (None)) (Nil))))))))))))))
(def split-line : (-> Bytes (! [exn] (Option (Pair Bytes Bytes)))) (fn (b) (match (internal.find-from b #x"0a" 0)
  ((None) (None))
  ((Some i) (let ((e (if (> i 0) (if (eq (bytes-get (- i 1) b) 13) (- i 1) i) i)))
    (Some (Pair (bytes-slice 0 e b) (bytes-slice (+ i 1) (bytes-length b) b))))))))

(spec take-exact : (-> Int Bytes (! [exn] (Option (Pair Bytes Bytes))))
  (prop append (fn (a b) (eq (take-exact (bytes-length a) (bytes-append a b)) (Some (Pair a b)))))
  (prop rejoins (fn (b k) (let ((n (internal.below k (+ 1 (bytes-length b)))))
    (match (take-exact n b)
      ((Some (Pair x y)) (if (eq (bytes-length x) n) (eq (bytes-append x y) b) false))
      ((None) false)))))
  (prop too-long (fn (b k) (eq (take-exact (+ (bytes-length b) (+ 1 (internal.below k 10))) b) (None))))
  (prop negative (fn (b k) (eq (take-exact (- -1 (internal.below k 10)) b) (None))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair b n) r) (eq (take-exact n b) r))))
    (Cons (Pair (Pair #x"" 0) (Some (Pair #x"" #x""))) (Cons (Pair (Pair #x"" 1) (None))
    (Cons (Pair (Pair #x"" -1) (None)) (Cons (Pair (Pair #x"6162" 0) (Some (Pair #x"" #x"6162")))
    (Cons (Pair (Pair #x"6162" 1) (Some (Pair #x"61" #x"62"))) (Cons (Pair (Pair #x"6162" 2) (Some (Pair #x"6162" #x"")))
    (Cons (Pair (Pair #x"6162" 3) (None)) (Nil))))))))))))
(def take-exact : (-> Int Bytes (! [exn] (Option (Pair Bytes Bytes)))) (fn (n b) (let ((k (bytes-length b)))
  (if (< n 0) (None)
    (if (> n k) (None) (Some (Pair (bytes-slice 0 n b) (bytes-slice n k b))))))))

(spec split-until : (-> Bytes Bytes (! [exn] (Option (Pair Bytes Bytes))))
  (prop model (fn (ns ms) (let ((b (internal.sample ns)) (d (internal.sample ms)))
    (eq (split-until d b)
        (if (eq (bytes-length d) 0) (None)
          (match (internal.find-model b d 0)
            ((None) (None))
            ((Some i) (Some (Pair (bytes-slice 0 i b) (bytes-slice (+ i (bytes-length d)) (bytes-length b) b))))))))))
  (prop planted (fn (ns m ms) (let ((d (bytes-append (internal.sym m) #x"0a")) (a (internal.sample-no-nl ns))
                                    (c (internal.sample ms)))
    (eq (split-until d (bytes-append a (bytes-append d c))) (Some (Pair a c))))))
  (prop rejoins (fn (b d) (match (split-until d b)
    ((Some (Pair x y)) (eq (bytes-append x (bytes-append d y)) b))
    ((None) true))))
  (prop empty-delim (fn (b) (eq (split-until #x"" b) (None))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair b d) r) (eq (split-until d b) r))))
    (Cons (Pair (Pair #x"" #x"0d0a") (None)) (Cons (Pair (Pair #x"61" #x"") (None))
    (Cons (Pair (Pair #x"610d0a62" #x"0d0a") (Some (Pair #x"61" #x"62"))) (Cons (Pair (Pair #x"0d0a" #x"0d0a") (Some (Pair #x"" #x"")))
    (Cons (Pair (Pair #x"616161" #x"6161") (Some (Pair #x"" #x"61"))) (Cons (Pair (Pair #x"610d" #x"0d0a") (None))
    (Cons (Pair (Pair #x"0d0d0a0d0a" #x"0d0a") (Some (Pair #x"0d" #x"0d0a"))) (Nil))))))))))))
(def split-until : (-> Bytes Bytes (! [exn] (Option (Pair Bytes Bytes)))) (fn (d b) (let ((k (bytes-length d)))
  (if (eq k 0) (None)
    (match (internal.find-from b d 0)
      ((None) (None))
      ((Some i) (Some (Pair (bytes-slice 0 i b) (bytes-slice (+ i k) (bytes-length b) b)))))))))

; ---------------------------------------------------------------- chunk independence

; Every complete piece step takes off b, in order, and what is left.
(def internal.pieces (fn (step b) (match (step b)
  ((None) (Pair (Nil) b))
  ((Some (Pair x rest)) (match (internal.pieces step rest) ((Pair xs r) (Pair (Cons x xs) r)))))))
; What a reader gives when the bytes come in these chunks: each is appended to the buffer, then
; every complete piece is taken off it.
(def internal.feed (fn (step chunks)
  (fold (fn (acc chunk) (match acc ((Pair xs buf) (match (internal.pieces step (bytes-append buf chunk))
                                                    ((Pair ys r) (Pair (append xs ys) r))))))
        (Pair (Nil) #x"") chunks)))
(def internal.concat (fn (chunks) (fold bytes-append #x"" chunks)))
; However the stream is cut into chunks, a reader gets the same lines and the same rest.
(law internal.lines-chunk-independent (fn (nss) (let ((chunks (map internal.sample nss)))
  (eq (internal.pieces split-line (internal.concat chunks)) (internal.feed split-line chunks)))))
(law internal.until-chunk-independent (fn (nss) (let ((chunks (map internal.sample nss))
                                            (step (fn (b) (split-until #x"0d0a" b))))
  (eq (internal.pieces step (internal.concat chunks)) (internal.feed step chunks)))))

; ---------------------------------------------------------------- bounded cuts

; The pure steps of the readers. A cut looks at a buffer b and says what a read makes of it:
; None, it needs more bytes; (Some (Ok (Pair piece rest))), a piece; (Some (Err unit)), the
; piece is longer than m bytes (it cannot fit, whatever comes next). The delimiter search
; starts at offset i: the caller passes where the last search on a shorter buffer stopped, so
; a piece that arrives in many reads costs time linear in its length. It is correct whenever
; no delimiter starts before i.

; A line is the bytes before the first \n, without one \r before it. Without a \n, the line
; is already too long once b holds more than m + 1 bytes (the next byte could be a \n after a
; \r), so a bounded reader never grows the buffer past m + 2 bytes. m < 0 is too long at once.
; The arithmetic is on the buffer's side (|b| - 1 > m), so m near the largest Int cannot wrap.
(spec internal.line-cut : (-> Bytes Int Int (! [exn] (Option (Result (Pair Bytes Bytes) Unit))))
  (prop model (fn (ns k) (let ((b (internal.sample ns)))
    (let ((m (internal.below k (+ 3 (bytes-length b)))))
      (eq (internal.line-cut b m 0)
          (match (split-line b)
            ((Some (Pair l r)) (if (<= (bytes-length l) m) (Some (Ok (Pair l r))) (Some (Err unit))))
            ((None) (if (> (- (bytes-length b) 1) m) (Some (Err unit)) (None)))))))))
  (prop boundary (fn (ns ms) (let ((l (internal.sample-no-nl ns)) (r (internal.sample ms)))
    (let ((b (bytes-append l (bytes-append #x"0d0a" r))) (n (bytes-length l)))
      (if (eq (internal.line-cut b n 0) (Some (Ok (Pair l r))))
          (if (> n 0) (eq (internal.line-cut b (- n 1) 0) (Some (Err unit))) true)
          false)))))
  (prop resumes (fn (ns ms k) (let ((a (internal.sample-no-nl ns)) (c (internal.sample ms)))
    (let ((b (bytes-append a c)) (m (internal.below k 12)))
      (eq (internal.line-cut b m (bytes-length a)) (internal.line-cut b m 0))))))
  (prop negative (fn (b k) (eq (internal.line-cut b (- -1 (internal.below k 10)) 0) (Some (Err unit)))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair b (Pair m i)) r) (eq (internal.line-cut b m i) r))))
    (Cons (Pair (Pair #x"" (Pair 0 0)) (None)) (Cons (Pair (Pair #x"61" (Pair 0 0)) (None))
    (Cons (Pair (Pair #x"6161" (Pair 0 0)) (Some (Err unit))) (Cons (Pair (Pair #x"610d" (Pair 1 0)) (None))
    (Cons (Pair (Pair #x"610d0a" (Pair 1 0)) (Some (Ok (Pair #x"61" #x"")))) (Cons (Pair (Pair #x"610a" (Pair 0 0)) (Some (Err unit)))
    (Cons (Pair (Pair #x"0a62" (Pair 0 0)) (Some (Ok (Pair #x"" #x"62")))) (Cons (Pair (Pair #x"61610a" (Pair 2 2)) (Some (Ok (Pair #x"6161" #x""))))
    (Cons (Pair (Pair #x"0d0d0a" (Pair 1 1)) (Some (Ok (Pair #x"0d" #x"")))) (Cons (Pair (Pair #x"616161" (Pair 1 0)) (Some (Err unit)))
    (Cons (Pair (Pair #x"0a" (Pair -1 0)) (Some (Err unit)))
    (Cons (Pair (Pair #x"61620d" (Pair 4611686018427387903 0)) (None))
    (Cons (Pair (Pair #x"61620d0a63" (Pair 4611686018427387903 0)) (Some (Ok (Pair #x"6162" #x"63")))) (Nil))))))))))))))))))
(def internal.line-cut (fn (b m i) (if (< m 0) (Some (Err unit))
  (match (internal.find-from b #x"0a" i)
    ((Some j) (let ((e (if (if (> j 0) (eq (bytes-get (- j 1) b) 13) false) (- j 1) j)))
      (if (<= e m) (Some (Ok (Pair (bytes-slice 0 e b) (bytes-slice (+ j 1) (bytes-length b) b)))) (Some (Err unit)))))
    ((None) (if (> (- (bytes-length b) 1) m) (Some (Err unit)) (None)))))))

; A piece is the bytes before the first occurrence of d (non-empty). Without one, the piece is
; already too long once b holds more than m + |d| - 1 bytes (an occurrence could start no
; earlier than |b| - |d| + 1), so a bounded reader never grows the buffer past m + |d| bytes.
; The test is |b| - |d| >= m, on the buffer's side, so m near the largest Int cannot wrap.
(spec internal.until-cut : (-> Bytes Bytes Int Int (! [exn] (Option (Result (Pair Bytes Bytes) Unit))))
  (prop model (fn (ns x ms k) (let ((b (internal.sample ns)) (d (bytes-append (internal.sym x) (internal.sample ms))))
    (let ((m (internal.below k (+ 3 (bytes-length b)))))
      (eq (internal.until-cut b d m 0)
          (match (split-until d b)
            ((Some (Pair a c)) (if (<= (bytes-length a) m) (Some (Ok (Pair a c))) (Some (Err unit))))
            ((None) (if (>= (- (bytes-length b) (bytes-length d)) m) (Some (Err unit)) (None)))))))))
  (prop boundary (fn (ns x ms) (let ((a (internal.sample-no-nl ns)) (d (bytes-append (internal.sym x) #x"0a"))
                                     (c (internal.sample ms)))
    (let ((b (bytes-append a (bytes-append d c))) (n (bytes-length a)))
      (if (eq (internal.until-cut b d n 0) (Some (Ok (Pair a c))))
          (if (> n 0) (eq (internal.until-cut b d (- n 1) 0) (Some (Err unit))) true)
          false)))))
  (prop resumes (fn (ns x ms qs k) (let ((a (internal.sample ns)) (d (bytes-append (internal.sym x) (internal.sample ms)))
                                         (c (internal.sample qs)))
    (let ((b (bytes-append a c)) (m (internal.below k 12)) (i (- (bytes-length a) (- (bytes-length d) 1))))
      (match (split-until d a)
        ((Some _) true)
        ((None) (eq (internal.until-cut b d m (if (< i 0) 0 i)) (internal.until-cut b d m 0))))))))
  (prop negative (fn (b d k) (eq (internal.until-cut b d (- -1 (internal.below k 10)) 0) (Some (Err unit)))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair b (Pair m i)) r) (eq (internal.until-cut b #x"0d0a" m i) r))))
    (Cons (Pair (Pair #x"" (Pair 0 0)) (None)) (Cons (Pair (Pair #x"0d" (Pair 0 0)) (None))
    (Cons (Pair (Pair #x"610d" (Pair 0 0)) (Some (Err unit))) (Cons (Pair (Pair #x"610d" (Pair 1 0)) (None))
    (Cons (Pair (Pair #x"61610d" (Pair 1 0)) (Some (Err unit))) (Cons (Pair (Pair #x"610d0a62" (Pair 1 0)) (Some (Ok (Pair #x"61" #x"62"))))
    (Cons (Pair (Pair #x"610d0a" (Pair 0 0)) (Some (Err unit))) (Cons (Pair (Pair #x"0d0a" (Pair 0 0)) (Some (Ok (Pair #x"" #x""))))
    (Cons (Pair (Pair #x"61610d0a" (Pair 2 1)) (Some (Ok (Pair #x"6161" #x"")))) (Cons (Pair (Pair #x"0d0a" (Pair -1 0)) (Some (Err unit)))
    (Cons (Pair (Pair #x"61620d" (Pair 4611686018427387903 0)) (None))
    (Cons (Pair (Pair #x"61620d0a63" (Pair 4611686018427387903 0)) (Some (Ok (Pair #x"6162" #x"63")))) (Nil)))))))))))))))))
(def internal.until-cut (fn (b d m i) (let ((k (bytes-length d)))
  (if (< m 0) (Some (Err unit))
    (match (internal.find-from b d i)
      ((Some j) (if (<= j m) (Some (Ok (Pair (bytes-slice 0 j b) (bytes-slice (+ j k) (bytes-length b) b)))) (Some (Err unit))))
      ((None) (if (>= (- (bytes-length b) k) m) (Some (Err unit)) (None))))))))

; Every piece cut takes off b, in order, stopping after a too-long one, and what is left.
(def internal.cuts (fn (cut b) (match (cut b)
  ((None) (Pair (Nil) b))
  ((Some (Err u)) (Pair (Cons (None) (Nil)) b))
  ((Some (Ok (Pair x rest))) (match (internal.cuts cut rest) ((Pair xs r) (Pair (Cons (Some x) xs) r)))))))
; The same, with the bytes in these chunks: each is appended to the buffer, then every piece is
; cut off it; after a too-long piece, chunks are only appended.
(def internal.feed-cuts (fn (cut chunks)
  (match (fold (fn (acc chunk) (match acc ((Pair (Pair xs stop) buf)
           (if stop (Pair (Pair xs true) (bytes-append buf chunk))
             (match (internal.cuts cut (bytes-append buf chunk))
               ((Pair ys r) (Pair (Pair (append xs ys) (any is-none ys)) r)))))))
         (Pair (Pair (Nil) false) #x"") chunks)
    ((Pair (Pair xs _) buf) (Pair xs buf)))))
; However the stream is cut into chunks, a bounded reader gets the same pieces, the same
; too-long verdict, and the same rest.
(law internal.line-cut-chunk-independent (fn (k nss) (let ((chunks (map internal.sample nss)) (m (internal.below k 8)))
  (eq (internal.cuts (fn (b) (internal.line-cut b m 0)) (internal.concat chunks))
      (internal.feed-cuts (fn (b) (internal.line-cut b m 0)) chunks)))))
(law internal.until-cut-chunk-independent (fn (k nss) (let ((chunks (map internal.sample nss)) (m (internal.below k 8)))
  (eq (internal.cuts (fn (b) (internal.until-cut b #x"0d0a" m 0)) (internal.concat chunks))
      (internal.feed-cuts (fn (b) (internal.until-cut b #x"0d0a" m 0)) chunks)))))

; The bytes of bs joined, by joining neighbours pairwise until one is left: each byte is
; copied about log2 (length bs) times, where appending one chunk at a time copies the whole
; prefix for every chunk.
(spec internal.join : (-> (List Bytes) (! [div] Bytes))
  (prop concat (fn (bs) (eq (internal.join bs) (internal.concat bs))))
  (prop examples (fn () (all (fn (p) (match p ((Pair bs r) (eq (internal.join bs) r))))
    (Cons (Pair (Nil) #x"") (Cons (Pair (Cons #x"61" (Nil)) #x"61")
    (Cons (Pair (Cons #x"61" (Cons #x"" (Cons #x"6263" (Nil)))) #x"616263")
    (Cons (Pair (Cons #x"01" (Cons #x"02" (Cons #x"03" (Cons #x"04" (Cons #x"05" (Nil)))))) #x"0102030405") (Nil)))))))))
(def internal.pairs (fn (bs) (match bs
  ((Cons a (Cons b r)) (Cons (bytes-append a b) (internal.pairs r)))
  (_ bs))))
(def internal.join (fn (bs) (match bs
  ((Nil) #x"")
  ((Cons b (Nil)) b)
  (_ (internal.join (internal.pairs bs))))))

; ---------------------------------------------------------------- streams

; A connection to read and write bytes on: plain TCP, or TLS over TCP.
(data Stream (NetPlain Conn) (NetTls TlsConn))

(def stream-read : (-> Int Stream (! [io exn] (Result Bytes NetError))) (fn (n s) (match s
  ((NetPlain c) (tcp-read n c))
  ((NetTls t) (tls-read n t)))))

(def stream-write : (-> Bytes Stream (! [io exn] (Result Unit NetError))) (fn (b s) (match s
  ((NetPlain c) (tcp-write b c))
  ((NetTls t) (tls-write b t)))))

(def stream-close : (-> Stream (! [io] Unit)) (fn (s) (match s
  ((NetPlain c) (tcp-close c))
  ((NetTls t) (tls-close t)))))

; ---------------------------------------------------------------- the reader

; A Stream and the bytes read from it but not yet taken.
(data Reader (NetReader Stream (Ref Bytes)))

; What a bounded read gives: a piece, EOF before one was complete, or a piece longer than the
; limit.
(data Piece (NetGot Bytes) (NetEof) (NetTooLong))

; A Stream cannot be generated or made without io, so this example builds no reader: reader
; only pairs s with an empty buffer, and the reader-* shells are tested against real sockets
; (crates/alang-mcp/tests/std_net.rs).
(spec reader : (-> Stream (! [st] Reader))
  (prop no-stream-without-io (fn () true)))
(def reader : (-> Stream (! [st] Reader)) (fn (s) (NetReader s (ref #x""))))

; As for reader: no Reader can be made in a property, so this example builds none; reader-rest
; is tested against real sockets.
(spec reader-rest : (-> Reader (! [st] Bytes))
  (prop no-reader-without-io (fn () true)))
(def reader-rest : (-> Reader (! [st] Bytes)) (fn (r) (match r ((NetReader s buf)
  (let ((b (ref-get buf))) (let ((u (ref-set! #x"" buf))) b))))))

; Reads into r's buffer until (cut b i) decides (see bounded cuts), searching from i: after a
; read, the next search starts at (from b) for the buffer b before it, and a read asks for
; (size b) bytes. EOF before the cut decides is NetEof; the buffer keeps what it held.
(def internal.read-cut (fn (r cut from size i) (match r ((NetReader s buf)
  (let ((b (ref-get buf)))
    (match (cut b i)
      ((Some (Ok (Pair x rest))) (let ((u (ref-set! rest buf))) (Ok (NetGot x))))
      ((Some (Err _)) (Ok (NetTooLong)))
      ((None) (match (stream-read (size b) s)
        ((Err e) (Err e))
        ((Ok more) (if (eq (bytes-length more) 0)
                       (Ok (NetEof))
                       (let ((u (ref-set! (bytes-append b more) buf)))
                         (internal.read-cut r cut from size (from b)))))))))))))
; A Piece as the unbounded readers give it (they are never too long).
(def internal.option-of (fn (p) (match p
  ((Ok (NetGot x)) (Ok (Some x)))
  ((Ok _) (Ok (None)))
  ((Err e) (Err e)))))
; How many bytes to ask for when the buffer b may grow to m + extra bytes: at most 65536, at
; least 1. A large m is 65536 before anything is added to it, so m near the largest Int
; cannot wrap.
(spec internal.room : (-> Int Int Bytes (! [] Int))
  (prop in-range (fn (m x b) (let ((n (internal.room m x b))) (if (>= n 1) (<= n 65536) false))))
  (prop fills (fn (k x b) (let ((m (internal.below k 70000)) (e (internal.below x 3)))
    (let ((n (- (+ m e) (bytes-length b))))
      (eq (internal.room m e b) (if (>= m 65536) 65536 (if (< n 1) 1 (if (> n 65536) 65536 n))))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair m (Pair x b)) r) (eq (internal.room m x b) r))))
    (Cons (Pair (Pair 0 (Pair 2 #x"")) 2) (Cons (Pair (Pair 0 (Pair 2 #x"6161")) 1)
    (Cons (Pair (Pair 3 (Pair 2 #x"61")) 4) (Cons (Pair (Pair 65534 (Pair 2 #x"")) 65536)
    (Cons (Pair (Pair 65535 (Pair 2 #x"")) 65536) (Cons (Pair (Pair 65535 (Pair 2 #x"61")) 65536)
    (Cons (Pair (Pair 65533 (Pair 2 #x"61")) 65534) (Cons (Pair (Pair 65536 (Pair 0 #x"")) 65536)
    (Cons (Pair (Pair 4611686018427387903 (Pair 2 #x"")) 65536) (Cons (Pair (Pair 65536 (Pair 0 #x"61")) 65536)
    (Cons (Pair (Pair 65535 (Pair 0 #x"61")) 65534) (Cons (Pair (Pair 1 (Pair 0 #x"")) 1) (Cons (Pair (Pair 65537 (Pair 0 #x"")) 65536)
    (Cons (Pair (Pair 65530 (Pair 7 #x"")) 65536) (Nil)))))))))))))))))))
(def internal.room (fn (m extra b) (if (>= m 65536) 65536
  (max 1 (min (- (+ m extra) (bytes-length b)) 65536)))))
; Where a search for d resumes after the buffer b grows: no occurrence starts before
; |b| - |d| + 1 (one wholly inside b would have been found).
(def internal.resume (fn (d b) (let ((i (+ 1 (- (bytes-length b) (bytes-length d))))) (if (< i 0) 0 i))))

(def reader-line : (-> Reader (! [io st exn div] (Result (Option Bytes) NetError))) (fn (r)
  (internal.option-of (internal.read-cut r (fn (b i) (internal.line-cut b (bytes-length b) i))
                                         bytes-length (fn (b) 65536) 0))))

(def reader-line-max : (-> Int Reader (! [io st exn div] (Result Piece NetError))) (fn (m r) (if (< m 0) (Ok (NetTooLong))
  (internal.read-cut r (fn (b i) (internal.line-cut b m i)) bytes-length (internal.room m 2) 0))))

(def reader-until : (-> Bytes Reader (! [io st exn div] (Result (Option Bytes) NetError))) (fn (d r) (if (eq (bytes-length d) 0) (Ok (None))
  (internal.option-of (internal.read-cut r (fn (b i) (internal.until-cut b d (bytes-length b) i))
                                         (internal.resume d) (fn (b) 65536) 0)))))

(def reader-until-max : (-> Bytes Int Reader (! [io st exn div] (Result Piece NetError))) (fn (d m r) (if (eq (bytes-length d) 0) (Ok (NetEof)) (if (< m 0) (Ok (NetTooLong))
  (internal.read-cut r (fn (b i) (internal.until-cut b d m i)) (internal.resume d)
                     (internal.room m (bytes-length d)) 0)))))

; Reads from s until need more bytes have come or EOF, adding each chunk to acc (last first):
; (Pair (Ok true) acc) with enough, (Pair (Ok false) acc) at EOF, (Pair (Err e) acc).
(def internal.gather (fn (s need acc) (if (<= need 0) (Pair (Ok true) acc)
  (match (stream-read 65536 s)
    ((Err e) (Pair (Err e) acc))
    ((Ok more) (let ((k (bytes-length more)))
      (if (eq k 0) (Pair (Ok false) acc) (internal.gather s (- need k) (Cons more acc)))))))))

(def reader-exact : (-> Int Reader (! [io st exn div] (Result (Option Bytes) NetError))) (fn (n r) (if (< n 0) (Ok (None)) (match r ((NetReader s buf)
  (let ((b0 (ref-get buf)))
    (match (internal.gather s (- n (bytes-length b0)) (Nil))
      ((Pair res acc) (let ((b (internal.join (Cons b0 (reverse acc)))))
        (let ((u (ref-set! b buf)))
          (match res
            ((Err e) (Err e))
            ((Ok false) (Ok (None)))
            ((Ok true) (match (take-exact n b)
              ((Some (Pair x rest)) (let ((v (ref-set! rest buf))) (Ok (Some x))))
              ((None) (Ok (None))))))))))))))))

; ---------------------------------------------------------------- writing, connecting, serving

(def write-string : (-> String Stream (! [io exn] (Result Unit NetError))) (fn (text s) (stream-write (string->bytes text) s)))

(def connect-within : (-> Int String Int (! [io exn async] (Option (Result Conn NetError)))) (fn (ms host port) (timeout ms (fn () (tcp-connect host port)))))

; tcp-connect, then tls-connect with host as the server name, both inside one timeout.
(def tls-connect-within : (-> Int (Option Bytes) String Int (! [io exn async] (Option (Result Stream TlsError))))
  (fn (ms extra-ca host port) (timeout ms (fn () (match (tcp-connect host port)
    ((Err e) (Err (TlsNet e)))
    ((Ok c) (match (tls-connect host extra-ca c)
      ((Err e) (Err e))
      ((Ok t) (Ok (NetTls t))))))))))

; Accepts on l until it is closed, one task in s per connection. The task's thunk is annotated
; (as task.internal.race-all's is): inferred, its row would be exactly e, from the handler
; call, and tcp-close's io would not fit.
(def internal.accept-loop : (forall (e) (-> Scope Listener (-> Conn (! e Unit)) (! [io exn async div | e] (Result Unit NetError))))
  (fn (s l handler) (match (tcp-accept l)
    ((Err (Closed)) (Ok unit))
    ((Err e) (Err e))
    ((Ok c) (let ((t (spawn (the (-> Unit (! [io | e] Unit)) (fn () (let ((u (handler c))) (tcp-close c)))) s)))
              (internal.accept-loop s l handler))))))

; Annotated with its type (plan A26): inferred, the handler's row would share the effects the
; loop adds itself.
(def serve : (forall (e) (-> (-> Conn (! e Unit)) Listener (! [io exn async div | e] (Result Unit NetError))))
  (fn (handler l) (scope (fn (s) (internal.accept-loop s l handler)))))
