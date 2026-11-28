; std.net: addresses, byte splitting, a buffered reader, connect-within and serve, over the
; socket builtins (tcp-connect, tcp-listen, tcp-accept, tcp-read, tcp-write, tcp-close,
; listener-close). The pure core (addresses and splitting) is specified; the shells do io, so
; they have no specs (each carries an `io-shell:` note saying which builtins it uses).
(namespace std.net)
(use std.list)
(use std.option)
(use std.string)
(use std.char)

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
  (prop plain (fn (m n) (let ((h (replace (internal.as-host m) ":" "-")))
    (eq (addr-show (NetAddr h n)) (string-append h (string-append ":" (from-int n)))))))
  (prop bracketed (fn (a b n) (let ((h (string-append a (string-append ":" b))))
    (eq (addr-show (NetAddr h n)) (string-append "[" (string-append h (string-append "]:" (from-int n))))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair a r) (eq (addr-show a) r))))
    (Cons (Pair (NetAddr "localhost" 8080) "localhost:8080") (Cons (Pair (NetAddr "1.2.3.4" 80) "1.2.3.4:80")
    (Cons (Pair (NetAddr "::1" 80) "[::1]:80") (Cons (Pair (NetAddr "h" 0) "h:0")
    (Cons (Pair (NetAddr "::" 65535) "[::]:65535") (Nil))))))))))
(def addr-show (fn (a) (match a ((NetAddr h p)
  (let ((hp (string-append ":" (from-int p))))
    (match (string-find h ":")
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
(def addr-parse (fn (s)
  (let ((make (fn (h p) (if (eq h "") (None)
                          (if (all internal.host-char? (chars h))
                              (option-map (fn (n) (NetAddr h n)) (internal.port p))
                              (None)))))
        (n (string-length s)))
    (if (starts-with s "[")
        (match (string-find s "]")
          ((None) (None))
          ((Some i) (if (starts-with (substring s (+ i 1) n) ":")
                        (make (substring s 1 i) (substring s (+ i 2) n))
                        (None))))
        (match (string-find s ":")
          ((None) (None))
          ((Some i) (make (substring s 0 i) (substring s (+ i 1) n))))))))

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
    (if (eq (bytes-slice b i j) d) (Some i) (internal.find-from b d (+ i 1)))))))
(assume-total internal.find-from)
; total: each call either returns or recurses with i + 1, and it returns once i + |d| > |b|; so
; it makes at most |b| - |d| - i + 2 calls (one when i is already past the end).

; Model: the first offset of range i .. |b| - |d| where d occurs.
(def internal.find-model (fn (b d i) (let ((k (bytes-length d)))
  (find (fn (j) (eq (bytes-slice b j (+ j k)) d)) (range i (+ 1 (- (bytes-length b) k)))))))
; Bytes from generated Ints over a small alphabet: \n, \r, a and 0xff, so the delimiters come up.
(def internal.sym (fn (n) (let ((k (internal.below n 4)))
  (if (eq k 0) #x"0a" (if (eq k 1) #x"0d" (if (eq k 2) #x"61" #x"ff"))))))
(def internal.sample (fn (ns) (fold (fn (b n) (bytes-append b (internal.sym n))) #x"" ns)))
; The same alphabet without \n.
(def internal.sample-no-nl (fn (ns) (fold (fn (b n) (bytes-append b (let ((k (internal.below n 3)))
  (if (eq k 0) #x"0d" (if (eq k 1) #x"61" #x"ff"))))) #x"" ns)))
; b without one trailing \r.
(def internal.drop-cr (fn (b) (let ((n (bytes-length b)))
  (if (eq n 0) b (if (eq (bytes-get b (- n 1)) 13) (bytes-slice b 0 (- n 1)) b)))))

(spec split-line : (-> Bytes (! [exn] (Option (Pair Bytes Bytes))))
  (prop model (fn (ns) (let ((b (internal.sample ns)))
    (eq (split-line b)
        (match (internal.find-model b #x"0a" 0)
          ((None) (None))
          ((Some i) (Some (Pair (internal.drop-cr (bytes-slice b 0 i))
                                (bytes-slice b (+ i 1) (bytes-length b))))))))))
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
(def split-line (fn (b) (match (internal.find-from b #x"0a" 0)
  ((None) (None))
  ((Some i) (let ((e (if (> i 0) (if (eq (bytes-get b (- i 1)) 13) (- i 1) i) i)))
    (Some (Pair (bytes-slice b 0 e) (bytes-slice b (+ i 1) (bytes-length b)))))))))

(spec take-exact : (-> Bytes Int (! [exn] (Option (Pair Bytes Bytes))))
  (prop append (fn (a b) (eq (take-exact (bytes-append a b) (bytes-length a)) (Some (Pair a b)))))
  (prop rejoins (fn (b k) (let ((n (internal.below k (+ 1 (bytes-length b)))))
    (match (take-exact b n)
      ((Some (Pair x y)) (if (eq (bytes-length x) n) (eq (bytes-append x y) b) false))
      ((None) false)))))
  (prop too-long (fn (b k) (eq (take-exact b (+ (bytes-length b) (+ 1 (internal.below k 10)))) (None))))
  (prop negative (fn (b k) (eq (take-exact b (- -1 (internal.below k 10))) (None))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair b n) r) (eq (take-exact b n) r))))
    (Cons (Pair (Pair #x"" 0) (Some (Pair #x"" #x""))) (Cons (Pair (Pair #x"" 1) (None))
    (Cons (Pair (Pair #x"" -1) (None)) (Cons (Pair (Pair #x"6162" 0) (Some (Pair #x"" #x"6162")))
    (Cons (Pair (Pair #x"6162" 1) (Some (Pair #x"61" #x"62"))) (Cons (Pair (Pair #x"6162" 2) (Some (Pair #x"6162" #x"")))
    (Cons (Pair (Pair #x"6162" 3) (None)) (Nil))))))))))))
(def take-exact (fn (b n) (let ((k (bytes-length b)))
  (if (< n 0) (None)
    (if (> n k) (None) (Some (Pair (bytes-slice b 0 n) (bytes-slice b n k))))))))

(spec split-until : (-> Bytes Bytes (! [exn] (Option (Pair Bytes Bytes))))
  (prop model (fn (ns ms) (let ((b (internal.sample ns)) (d (internal.sample ms)))
    (eq (split-until b d)
        (if (eq (bytes-length d) 0) (None)
          (match (internal.find-model b d 0)
            ((None) (None))
            ((Some i) (Some (Pair (bytes-slice b 0 i) (bytes-slice b (+ i (bytes-length d)) (bytes-length b)))))))))))
  (prop planted (fn (ns m ms) (let ((d (bytes-append (internal.sym m) #x"0a")) (a (internal.sample-no-nl ns))
                                    (c (internal.sample ms)))
    (eq (split-until (bytes-append a (bytes-append d c)) d) (Some (Pair a c))))))
  (prop rejoins (fn (b d) (match (split-until b d)
    ((Some (Pair x y)) (eq (bytes-append x (bytes-append d y)) b))
    ((None) true))))
  (prop empty-delim (fn (b) (eq (split-until b #x"") (None))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair b d) r) (eq (split-until b d) r))))
    (Cons (Pair (Pair #x"" #x"0d0a") (None)) (Cons (Pair (Pair #x"61" #x"") (None))
    (Cons (Pair (Pair #x"610d0a62" #x"0d0a") (Some (Pair #x"61" #x"62"))) (Cons (Pair (Pair #x"0d0a" #x"0d0a") (Some (Pair #x"" #x"")))
    (Cons (Pair (Pair #x"616161" #x"6161") (Some (Pair #x"" #x"61"))) (Cons (Pair (Pair #x"610d" #x"0d0a") (None))
    (Cons (Pair (Pair #x"0d0d0a0d0a" #x"0d0a") (Some (Pair #x"0d" #x"0d0a"))) (Nil))))))))))))
(def split-until (fn (b d) (let ((k (bytes-length d)))
  (if (eq k 0) (None)
    (match (internal.find-from b d 0)
      ((None) (None))
      ((Some i) (Some (Pair (bytes-slice b 0 i) (bytes-slice b (+ i k) (bytes-length b))))))))))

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
                                            (step (fn (b) (split-until b #x"0d0a"))))
  (eq (internal.pieces step (internal.concat chunks)) (internal.feed step chunks)))))

; ---------------------------------------------------------------- the reader

; A connection and the bytes read from it but not yet taken.
(data Reader (NetReader Conn (Ref Bytes)))

; A Conn cannot be generated or made without io, so this example builds no reader: reader only
; pairs c with an empty buffer, and the reader-* shells are tested against real sockets
; (crates/alang-mcp/tests/std_net.rs).
(spec reader : (-> Conn (! [st] Reader))
  (prop no-conn-without-io (fn () true)))
(def reader (fn (c) (NetReader c (ref #x""))))

; Takes the first piece step finds in r's buffer, reading more until there is one: (Ok (Some
; x)), or (Ok None) at EOF (the buffer keeps what it held).
(def internal.take : (forall (e) (-> Reader (-> Bytes (! e (Option (Pair Bytes Bytes)))) (! [io st exn div | e] (Result (Option Bytes) NetError))))
  (fn (r step) (match r ((NetReader c buf)
    (match (step (ref-get buf))
      ((Some (Pair x rest)) (let ((u (ref-set! buf rest))) (Ok (Some x))))
      ((None) (match (tcp-read c 65536)
        ((Err e) (Err e))
        ((Ok more) (if (eq (bytes-length more) 0)
                       (Ok (None))
                       (let ((u (ref-set! buf (bytes-append (ref-get buf) more)))) (internal.take r step)))))))))))

(def reader-line (fn (r) (internal.take r split-line)))

(def reader-exact (fn (r n) (if (< n 0) (Ok (None)) (internal.take r (fn (b) (take-exact b n))))))

(def reader-until (fn (r d) (if (eq (bytes-length d) 0) (Ok (None)) (internal.take r (fn (b) (split-until b d))))))

; ---------------------------------------------------------------- writing, connecting, serving

(def write-string (fn (c s) (tcp-write c (string->bytes s))))

(def connect-within (fn (ms host port) (timeout ms (fn () (tcp-connect host port)))))

; Accepts on l until it is closed, one task in s per connection. The task's thunk is annotated
; (as task.internal.race-all's is): inferred, its row would be exactly e, from the handler
; call, and tcp-close's io would not fit.
(def internal.accept-loop : (forall (e) (-> Scope Listener (-> Conn (! e Unit)) (! [io exn async div | e] (Result Unit NetError))))
  (fn (s l handler) (match (tcp-accept l)
    ((Err (Closed)) (Ok unit))
    ((Err e) (Err e))
    ((Ok c) (let ((t (spawn s (the (-> Unit (! [io | e] Unit)) (fn () (let ((u (handler c))) (tcp-close c)))))))
              (internal.accept-loop s l handler))))))

; Annotated with its type (plan A26): inferred, the handler's row would share the effects the
; loop adds itself.
(def serve : (forall (e) (-> Listener (-> Conn (! e Unit)) (! [io exn async div | e] (Result Unit NetError))))
  (fn (l handler) (scope (fn (s) (internal.accept-loop s l handler)))))
