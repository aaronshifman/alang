; std.http: URLs, requests and responses, and an incremental response parser: the pure core of
; an HTTP/1.1 client. Nothing here does io. The specs cover the exported terms and the small
; helpers; the parser's and the URL code's other helpers are mutated under the laws at the end
; (the std gate's LAW_TARGETS).
(namespace std.http)
(use std.list)
(use std.option)
(use std.result)
(use std.string)
(use std.char)
(use std.int)
(use std.net)

; A generated Int n as one of 0 .. m - 1 (m > 0); abs would leave the least Int negative.
(def internal.below (fn (n m) (% (if (< n 0) (- -1 n) n) m)))

; ---------------------------------------------------------------- types

(data HttpError (Net NetError) (Tls TlsError) (BadUrl) (UnsupportedScheme) (InsecureRedirect) (BadResponse String) (TooLarge) (TooManyRedirects) (BadRequest String))

; An http or an https URL: host (without brackets), port, path (starts with /), query (without
; the ?; "" is none).
(data Url (HttpUrl String Int String String) (HttpsUrl String Int String String))

; method, url, headers (in order), body.
(data Request (HttpRequest String Url (List (Pair String String)) Bytes))

; status, reason, headers (in order), body.
(data Response (HttpResponse Int String (List (Pair String String)) Bytes))

; ---------------------------------------------------------------- text

(spec internal.lower : (-> String (! [exn] String))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (internal.lower s) r))))
    (Cons (Pair "" "") (Cons (Pair "AZaz09-@[`{" "azaz09-@[`{") (Cons (Pair "Content-LENGTH" "content-length")
    (Cons (Pair "ÉéX" "Ééx") (Nil)))))))))
; s with ASCII letters lowered (other chars stay).
(def internal.lower (fn (s) (from-chars (map to-lower (chars s)))))

; Spaces and tabs, from generated Ints.
(def internal.ows (fn (ns) (join "" (map (fn (n) (if (eq (internal.below n 2) 0) " " "\t")) ns))))

(spec internal.trim-ows : (-> String (! [exn] String))
  (prop padded (fn (a ns ms) (let ((core (string-append "<" (string-append a ">"))))
    (eq (internal.trim-ows (string-append (internal.ows ns) (string-append core (internal.ows ms)))) core))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (internal.trim-ows s) r))))
    (Cons (Pair "" "") (Cons (Pair " \t a b \t " "a b") (Cons (Pair "a" "a") (Cons (Pair "\ta" "a") (Cons (Pair "a " "a")
    (Cons (Pair " \r\n " "\r\n") (Cons (Pair "   " "") (Cons (Pair "x\t\ty" "x\t\ty") (Cons (Pair "\t" "") (Nil))))))))))))))
; s without spaces and tabs at either end. strip drops the leading ones and reverses, so
; stripping twice drops both ends.
(def internal.trim-ows (fn (s) (let ((strip (fn (cs) (fold (fn (acc c) (match acc
                                    ((Nil) (if (eq c #\space) acc (if (eq c #\tab) acc (Cons c acc))))
                                    ((Cons _ _) (Cons c acc))))
                                  (Nil) cs))))
  (from-chars (strip (strip (chars s)))))))

(spec internal.decode : (-> Bytes (! [exn] String))
  (prop utf8 (fn (s) (eq (internal.decode (string->bytes s)) s)))
  (prop examples (fn () (all (fn (p) (match p ((Pair b r) (eq (internal.decode b) r))))
    (Cons (Pair #x"" "") (Cons (Pair #x"61" "a") (Cons (Pair #x"c3a9" "é") (Cons (Pair #x"e9" "é") (Cons (Pair #x"41c3" "AÃ")
    (Cons (Pair #x"00ff" (from-chars (Cons (int->char 0) (Cons (int->char 255) (Nil))))) (Nil)))))))))))
; The text of b: UTF-8 when b is valid UTF-8, else each byte as the char with its code (ISO
; 8859-1), so the bytes of a header always have a text.
(def internal.decode (fn (b) (match (bytes->string b)
  ((Some s) s)
  ((None) (from-chars (map (fn (j) (int->char (bytes-get j b))) (range 0 (bytes-length b))))))))

(spec internal.before : (-> String String (! [exn] String))
  (prop prefix (fn (a b) (let ((x (replace "#" "" a))) (eq (internal.before (string-append x (string-append "#" b)) "#") x))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair s sep) r) (eq (internal.before s sep) r))))
    (Cons (Pair (Pair "a#b#c" "#") "a") (Cons (Pair (Pair "abc" "#") "abc") (Cons (Pair (Pair "" "#") "")
    (Cons (Pair (Pair "#a" "#") "") (Cons (Pair (Pair "a::b" "::") "a") (Nil))))))))))
; s up to the first sep (all of s without one).
(def internal.before (fn (s sep) (match (string-find sep s) ((Some i) (substring 0 i s)) ((None) s))))

; s with ASCII letters raised (for header-get's properties).
(def internal.upper (fn (s) (from-chars (map to-upper (chars s)))))

(spec header-get : (-> String (List (Pair String String)) (! [exn] (Option String)))
  (prop first (fn (a b hs) (eq (header-get (internal.upper a) (Cons (Pair (internal.lower a) b) hs)) (Some b))))
  (prop skips (fn (a b hs) (let ((k (string-append "x-" a)))
    (eq (header-get k (Cons (Pair (string-append "y-" a) b) hs)) (header-get k hs)))))
  (prop examples (fn () (let ((hs (Cons (Pair "Content-Type" "a") (Cons (Pair "X" "1") (Cons (Pair "content-type" "b") (Nil))))))
    (all (fn (p) (match p ((Pair n r) (eq (header-get n hs) r))))
      (Cons (Pair "content-type" (Some "a")) (Cons (Pair "CONTENT-TYPE" (Some "a")) (Cons (Pair "x" (Some "1"))
      (Cons (Pair "Y" (None)) (Cons (Pair "" (None)) (Cons (Pair "Content-Typ" (None)) (Nil))))))))))))
(def header-get : (-> String (List (Pair String String)) (! [exn] (Option String))) (fn (name hs) (let ((n (internal.lower name)))
  (option-map (fn (p) (match p ((Pair _ v) v)))
              (find (fn (p) (match p ((Pair k _) (eq (internal.lower k) n)))) hs)))))

; ---------------------------------------------------------------- URLs

(spec internal.scheme : (-> Url (! [] String))
  (prop examples (fn () (all (fn (p) (match p ((Pair u s) (eq (internal.scheme u) s))))
    (Cons (Pair (HttpUrl "h" 443 "/" "") "http") (Cons (Pair (HttpsUrl "h" 80 "/" "") "https") (Nil)))))))
; u's scheme: "http" or "https".
(def internal.scheme : (-> Url (! [] String)) (fn (u) (match u ((HttpUrl _ _ _ _) "http") ((HttpsUrl _ _ _ _) "https"))))

; The two schemes a Url may have, so code that rebuilds a Url from its fields cannot get a
; third one.
(data internal.Scheme (internal.Http) (internal.Https))

; A scheme's name, as URLs write it.
(def internal.scheme-name : (-> Scheme String) (fn (s) (match s ((internal.Http) "http") ((internal.Https) "https"))))

; (k scheme host port path query) on u's fields.
(def internal.parts : (forall (a e) (-> Url (-> Scheme String Int String String (! e a)) (! e a))) (fn (u k) (match u
  ((HttpUrl h p path q) (k (internal.Http) h p path q))
  ((HttpsUrl h p path q) (k (internal.Https) h p path q)))))

; The Url with scheme s and these fields.
(def internal.url-of : (-> Scheme String Int String String Url) (fn (s h p path q) (match s
  ((internal.Http) (HttpUrl h p path q))
  ((internal.Https) (HttpsUrl h p path q)))))

; Scheme s's port when a URL gives none: 80 for http, 443 for https.
(def internal.default-port : (-> Scheme Int) (fn (s) (match s ((internal.Http) 80) ((internal.Https) 443))))

(spec internal.origin : (-> Url (! [exn] String))
  (prop examples (fn () (all (fn (p) (match p ((Pair u s) (eq (internal.origin u) s))))
    (Cons (Pair (HttpUrl "h" 80 "/a" "q") "http://h:80") (Cons (Pair (HttpsUrl "h" 443 "/" "") "https://h:443")
    (Cons (Pair (HttpsUrl "h" 80 "/" "") "https://h:80") (Cons (Pair (HttpUrl "::1" 443 "/" "") "http://[::1]:443")
    (Cons (Pair (HttpsUrl "H" 8443 "/" "") "https://H:8443") (Nil))))))))))
; "scheme://host:port", the port always written and the host as addr-show writes it (in
; brackets when it has a ':'): the pool's key, and what a redirect compares to decide whether
; credentials go along (A27).
(def internal.origin (fn (u) (internal.parts u (fn (s h p _ _) (string-append (internal.scheme-name s) (string-append "://" (addr-show (NetAddr h p))))))))

; The Host header's value: the host (in brackets when it has a ':', an IPv6 literal), then
; :port unless the port is d, the scheme's default.
(def internal.host-port : (-> String Int Int (! [exn] String)) (fn (h p d) (let ((t (if (is-some (string-find ":" h)) (string-append "[" (string-append h "]")) h)))
  (if (eq p d) t (string-append t (string-append ":" (from-int p)))))))
; path?query, or path when the query is "".
(def internal.target : (-> String String String) (fn (path q) (if (eq q "") path (string-append path (string-append "?" q)))))

(spec internal.target-char? : (-> Char (! [] Bool))
  (prop examples (fn () (all (fn (p) (match p ((Pair k r) (eq (internal.target-char? (int->char k)) r))))
    (Cons (Pair 0 false) (Cons (Pair 9 false) (Cons (Pair 10 false) (Cons (Pair 13 false) (Cons (Pair 31 false) (Cons (Pair 32 false)
    (Cons (Pair 33 true) (Cons (Pair 47 true) (Cons (Pair 126 true) (Cons (Pair 127 false) (Cons (Pair 128 true) (Cons (Pair 233 true)
    (Nil)))))))))))))))))
; Whether c may be sent in a path or query: not a control byte, space or DEL (a request line with
; one of those could be read as something else).
(def internal.target-char? (fn (c) (let ((k (char->int c))) (if (<= k 32) false (not (eq k 127))))))

; The url of scheme s, when its path and query hold only target chars.
(def internal.make-url : (-> Scheme String Int String String (! [exn] (Result Url HttpError))) (fn (s h p path q)
  (let ((ok (fn (t) (all internal.target-char? (chars t)))))
    (if (ok path) (if (ok q) (Ok (internal.url-of s h p path q)) (Err (BadUrl))) (Err (BadUrl))))))

; path?query text as (Pair path query).
(def internal.split-target : (-> String (! [exn] (Pair String String))) (fn (pq) (match (string-find "?" pq)
  ((Some i) (Pair (substring 0 i pq) (substring (+ i 1) (string-length pq) pq)))
  ((None) (Pair pq "")))))

; host[:port] as (Pair host port), by addr-parse's rules: port d (the scheme's default) when
; there is none; no userinfo. (parse-absolute drops the ':' of an empty port first.)
(def internal.authority : (-> String Int (! [exn] (Option (Pair String Int)))) (fn (a d)
  (if (is-some (string-find "@" a)) (None)
    (let ((ported (if (starts-with "[" a) (not (ends-with "]" a)) (is-some (string-find ":" a)))))
      (option-map (fn (x) (match x ((NetAddr h p) (Pair h p))))
                  (addr-parse (if ported a (string-append a (string-append ":" (from-int d))))))))))

(spec url-parse : (-> String (! [exn] (Result Url HttpError)))
  (prop round-trip (fn (sec m n ps q f) (let ((u (internal.as-url sec m n ps q)))
    (let ((s (url-show u)))
      (all (fn (x) x) (Cons (eq (url-parse s) (Ok u))
                      (Cons (eq (url-parse (string-append s (string-append "#" f))) (Ok u))
                      (Cons (eq (url-parse (string-append "HtTp" (substring 4 (string-length s) s))) (Ok u)) (Nil)))))))))
  (prop examples (fn () (internal.url-parse-examples url-parse))))
(def url-parse : (-> String (! [exn] (Result Url HttpError))) (fn (s) (internal.parse-absolute (internal.before s "#"))))
; t, an absolute URL without its fragment, as url-parse reads it: a scheme (RFC 3986's syntax)
; then "//" (else BadUrl), the scheme http or https in any case (else UnsupportedScheme), then
; the authority, path and query.
(def internal.parse-absolute : (-> String (! [exn] (Result Url HttpError))) (fn (t) (match (string-find ":" t)
  ((None) (Err (BadUrl)))
  ((Some i) (let ((name (substring 0 i t)) (after (substring (+ i 1) (string-length t) t)))
    (if (if (internal.scheme-text? name) (starts-with "//" after) false)
      (let ((lname (internal.lower name)))
        (match (if (eq lname "http") (Some (internal.Http)) (if (eq lname "https") (Some (internal.Https)) (None)))
          ((None) (Err (UnsupportedScheme)))
          ((Some scheme)
            (let ((rest (substring 2 (string-length after) after)))
              (let ((a (internal.before (internal.before rest "/") "?")))
                (match (internal.authority (if (ends-with ":" a) (substring 0 (- (string-length a) 1) a) a) (internal.default-port scheme))
                  ((None) (Err (BadUrl)))
                  ((Some (Pair h p)) (match (internal.split-target (substring (string-length a) (string-length rest) rest))
                    ((Pair path q) (internal.make-url scheme h p (if (eq path "") "/" path) q))))))))))
      (Err (BadUrl))))))))

(spec url-show : (-> Url (! [exn] String))
  (prop examples (fn () (internal.url-show-examples url-show))))
(def url-show : (-> Url (! [exn] String)) (fn (u) (internal.parts u (fn (s h p path q)
  (string-append (internal.scheme-name s) (string-append "://" (string-append (internal.host-port h p (internal.default-port s)) (internal.target path q))))))))

; Whether s is a scheme's text: a letter, then letters, digits, + - or ..
(def internal.scheme-text? : (-> String (! [exn] Bool)) (fn (s) (match (chars s)
  ((Cons c cs) (if (is-alpha c)
                   (all (fn (d) (if (is-alpha d) true (if (is-digit d) true (if (eq d #\+) true (if (eq d #\-) true (eq d #\.))))))
                        cs)
                   false))
  ((Nil) false))))

; Whether r starts with a scheme: scheme text, then a ':'.
(def internal.has-scheme : (-> String (! [exn] Bool)) (fn (r) (match (string-find ":" r)
  ((None) false)
  ((Some i) (internal.scheme-text? (substring 0 i r))))))

; RFC 3986 §5.2.4 on an absolute path: a "." segment goes, a ".." segment takes the one before
; it with it, and a path ending in "." or ".." ends in "/". The fold keeps the segments so far
; (last first) and whether the last one was a dot segment.
(def internal.remove-dots : (-> String (! [exn] String)) (fn (path) (match (split "/" path)
  ((Cons _ segs) (match (fold (fn (acc seg) (match acc ((Pair stack _)
                                (if (eq seg ".") (Pair stack true)
                                  (if (eq seg "..") (Pair (match stack ((Cons _ r) r) ((Nil) stack)) true)
                                    (Pair (Cons seg stack) false))))))
                              (Pair (Nil) false) segs)
    ((Pair stack trailing) (let ((body (join "/" (reverse stack))))
      (string-append "/" (if (if trailing (is-some (nth 0 stack)) false) (string-append body "/") body))))))
  ((Nil) path))))

; RFC 3986 §5.2.3: the base path up to its last /, then the reference.
(def internal.merge : (-> String String (! [exn] String)) (fn (base r) (let ((segs (split "/" base)))
  (string-append (join "/" (take (- (length segs) 1) segs)) (string-append "/" r)))))

; u with its path's dot segments removed.
(def internal.normalized : (-> Url (! [exn] Url)) (fn (u) (internal.parts u (fn (s h p path q) (internal.url-of s h p (internal.remove-dots path) q)))))

(spec url-resolve : (-> Url String (! [exn] (Result Url HttpError)))
  (prop references (fn (sec m n ps q bsec bm bn bps bq r) (internal.resolves url-resolve sec m n ps q bsec bm bn bps bq r)))
  (prop rfc-3986 (fn () (internal.url-resolve-examples url-resolve))))
(def url-resolve : (-> Url String (! [exn] (Result Url HttpError))) (fn (base ref) (internal.resolve-from base (internal.before ref "#"))))
; r, a reference without its fragment, against base, as url-resolve resolves it: an absolute
; URL keeps its own scheme, every other reference takes base's.
(def internal.resolve-from : (-> Url String (! [exn] (Result Url HttpError))) (fn (base r) (internal.parts base (fn (s h p bpath _)
  (if (internal.has-scheme r) (result-map internal.normalized (url-parse r))
    (if (starts-with "//" r) (result-map internal.normalized (url-parse (string-append (internal.scheme-name s) (string-append ":" r))))
      (if (eq r "") (Ok base)
        (if (starts-with "?" r) (internal.make-url s h p bpath (substring 1 (string-length r) r))
          (let ((abs (starts-with "/" r)))
            (match (internal.split-target r)
              ((Pair path q) (internal.make-url s h p (internal.remove-dots (if abs path (internal.merge bpath path))) q))))))))))))

; ---------------------------------------------------------------- URL properties

; Test inputs. A generated string as a host: chars a host may not hold, and @ / ? #, become x;
; "" is "h".
(def internal.as-host (fn (s) (let ((h (from-chars (map (fn (c) (let ((k (char->int c)))
    (if (<= k 32) #\x (if (eq k 127) #\x (if (is-some (string-find (char->string c) "[]@/?#")) #\x c))))) (chars s)))))
  (if (eq h "") "h" h))))
; A generated string as a path segment or a query: no control byte, space, DEL, / ? # : or .
; (so no dot segment and no scheme), and not empty.
(def internal.as-seg (fn (s) (let ((t (from-chars (map (fn (c) (let ((k (char->int c)))
    (if (<= k 32) #\x (if (eq k 127) #\x (if (is-some (string-find (char->string c) "/?#:.[]@")) #\x c))))) (chars s)))))
  (if (eq t "") "x" t))))
(def internal.as-path (fn (ps) (string-append "/" (join "/" (map internal.as-seg ps)))))
; An https url when sec, else an http one.
(def internal.as-url (fn (sec m n ps q) (internal.url-of (if sec (internal.Https) (internal.Http)) (internal.as-host m) (internal.below n 65536) (internal.as-path ps)
                                                         (if (eq q "") "" (internal.as-seg q)))))
; The directory of the path made from ps: up to and including its last /.
(def internal.dir-of (fn (ps) (string-append "/" (join "" (map (fn (s) (string-append (internal.as-seg s) "/")) (take (- (length ps) 1) ps))))))

; How url-resolve treats each kind of reference, for generated urls u and b (each http or
; https): u's text, u's authority as a network path (which takes b's scheme), u's path?query,
; b with a new query, b's own text, a fragment, and a relative path.
(def internal.resolves (fn (resolve sec m n ps q bsec bm bn bps bq r)
  (let ((u (internal.as-url sec m n ps q)) (b (internal.as-url bsec bm bn bps bq)) (seg (internal.as-seg r)))
    (internal.parts u (fn (_ h p path qq) (internal.parts b (fn (bs bh bp bpath bqq)
      (all (fn (x) x)
        (Cons (eq (resolve b (url-show u)) (Ok u))
        (Cons (eq (resolve b (string-append "//" (string-append (addr-show (NetAddr h p)) (internal.target path qq))))
                  (Ok (internal.url-of bs h p path qq)))
        (Cons (eq (resolve b (internal.target path qq)) (Ok (internal.url-of bs bh bp path qq)))
        (Cons (eq (resolve b (string-append "?" qq)) (Ok (internal.url-of bs bh bp bpath qq)))
        (Cons (eq (resolve b "") (Ok b))
        (Cons (eq (resolve b (string-append "#" r)) (Ok b))
        (Cons (eq (resolve b (internal.target seg qq)) (Ok (internal.url-of bs bh bp (string-append (internal.dir-of bps) seg) qq)))
        (Nil))))))))))))))))

(def internal.url-parse-examples (fn (parse)
  (all (fn (x) x) (Cons
    (all (fn (s) (eq (parse s) (Err (BadUrl))))
      (Cons "" (Cons "http" (Cons "http:/h" (Cons "http//h" (Cons "http://" (Cons "http:///a"
      (Cons "http://h::/" (Cons "http://h:x/" (Cons "http://h:65536/" (Cons "http://u@h/" (Cons "http://a b/"
      (Cons "http://h/a b" (Cons "http://h/a\tb" (Cons "http://h?a b" (Cons (string-append "http://h/a" (char->string (int->char 127))) (Cons "http://[::1/"
      (Cons "http://::1/" (Cons "http://h:80:80/" (Cons "://h" (Cons "http://#x" (Cons "1h://x" (Cons "h_x://y"
      (Cons "http://h/\r\nX: 1" (Cons "https" (Cons "https:/h" (Cons "hTTps://" (Cons "https://u@h/" (Cons "https://h:65536/"
      (Cons "https://h/a b" (Cons "https:h" (Cons "mailto:a" (Cons "a+b-c.d:x" (Cons "localhost:8080" (Cons "ftp:/h/"
      (Cons "h:x//y" (Nil)))))))))))))))))))))))))))))))))))))
    (Cons (all (fn (s) (eq (parse s) (Err (UnsupportedScheme))))
      (Cons "ftp://h" (Cons "FTP://x/y" (Cons "h://x" (Cons "httpx://h" (Cons "xhttp://h" (Cons "httpss://h"
      (Cons "a+b-c.d://x" (Nil)))))))))
    (Cons (all (fn (p) (match p ((Pair s u) (eq (parse s) (Ok u)))))
      (Cons (Pair "http://h" (HttpUrl "h" 80 "/" "")) (Cons (Pair "HTTP://H:8080" (HttpUrl "H" 8080 "/" ""))
      (Cons (Pair "http://h?q" (HttpUrl "h" 80 "/" "q")) (Cons (Pair "http://h/a?b?c" (HttpUrl "h" 80 "/a" "b?c"))
      (Cons (Pair "http://h/#f" (HttpUrl "h" 80 "/" "")) (Cons (Pair "http://h/a#f?x" (HttpUrl "h" 80 "/a" ""))
      (Cons (Pair "http://[::1]:8080/a?b" (HttpUrl "::1" 8080 "/a" "b")) (Cons (Pair "http://1.2.3.4:0/" (HttpUrl "1.2.3.4" 0 "/" ""))
      (Cons (Pair "http://h:080/" (HttpUrl "h" 80 "/" "")) (Cons (Pair "http://h/a/../b" (HttpUrl "h" 80 "/a/../b" ""))
      (Cons (Pair "http://h/é" (HttpUrl "h" 80 "/é" "")) (Cons (Pair "http://[::1]" (HttpUrl "::1" 80 "/" ""))
      (Cons (Pair "http://h:65535?" (HttpUrl "h" 65535 "/" "")) (Cons (Pair "http://h:/x" (HttpUrl "h" 80 "/x" "")) (Cons (Pair "http://[::1]:" (HttpUrl "::1" 80 "/" "")) (Cons (Pair "http://h//a" (HttpUrl "h" 80 "//a" ""))
      (Cons (Pair "http://h?/a" (HttpUrl "h" 80 "/" "/a")) (Cons (Pair "http://h:443/" (HttpUrl "h" 443 "/" ""))
      (Cons (Pair "https://h" (HttpsUrl "h" 443 "/" "")) (Cons (Pair "HTTPS://H:8443/a?b" (HttpsUrl "H" 8443 "/a" "b"))
      (Cons (Pair "hTTpS://h/x#f" (HttpsUrl "h" 443 "/x" "")) (Cons (Pair "https://h:443/" (HttpsUrl "h" 443 "/" ""))
      (Cons (Pair "https://h:80" (HttpsUrl "h" 80 "/" "")) (Cons (Pair "https://[::1]:/x" (HttpsUrl "::1" 443 "/x" ""))
      (Cons (Pair "https://h:/" (HttpsUrl "h" 443 "/" "")) (Cons (Pair "https://h?q" (HttpsUrl "h" 443 "/" "q"))
      (Nil))))))))))))))))))))))))))))
    (Nil)))))))

(def internal.url-show-examples (fn (show)
  (all (fn (p) (match p ((Pair u s) (eq (show u) s))))
    (Cons (Pair (HttpUrl "h" 80 "/" "") "http://h/") (Cons (Pair (HttpUrl "::1" 8080 "/a" "b") "http://[::1]:8080/a?b")
    (Cons (Pair (HttpUrl "h" 81 "/x" "") "http://h:81/x") (Cons (Pair (HttpUrl "::" 80 "/" "q") "http://[::]/?q")
    (Cons (Pair (HttpUrl "h" 0 "/" "") "http://h:0/") (Cons (Pair (HttpUrl "h" 443 "/" "") "http://h:443/")
    (Cons (Pair (HttpsUrl "h" 443 "/" "") "https://h/") (Cons (Pair (HttpsUrl "h" 80 "/x" "q") "https://h:80/x?q")
    (Cons (Pair (HttpsUrl "::1" 8443 "/a" "b") "https://[::1]:8443/a?b") (Cons (Pair (HttpsUrl "::1" 443 "/" "") "https://[::1]/")
    (Nil))))))))))))))

; RFC 3986 §5.4's normal and abnormal examples, without fragments and without g:h, against
; base text bt; the results start with pre, its scheme and "//" (a reference without a scheme
; takes the base's). Then absolute references, which keep their own scheme, and the errors.
(def internal.rfc-3986 (fn (resolve bt pre) (match (url-parse bt)
  ((Ok b) (all (fn (x) x) (Cons
    (all (fn (p) (match p ((Pair r s) (eq (result-map url-show (resolve b r)) (Ok (string-append pre s))))))
      (Cons (Pair "g" "a/b/c/g") (Cons (Pair "./g" "a/b/c/g") (Cons (Pair "g/" "a/b/c/g/")
      (Cons (Pair "/g" "a/g") (Cons (Pair "//g" "g/") (Cons (Pair "?y" "a/b/c/d;p?y")
      (Cons (Pair "g?y" "a/b/c/g?y") (Cons (Pair "#s" "a/b/c/d;p?q") (Cons (Pair "g#s" "a/b/c/g")
      (Cons (Pair "g?y#s" "a/b/c/g?y") (Cons (Pair ";x" "a/b/c/;x") (Cons (Pair "g;x" "a/b/c/g;x")
      (Cons (Pair "g;x?y#s" "a/b/c/g;x?y") (Cons (Pair "" "a/b/c/d;p?q") (Cons (Pair "." "a/b/c/")
      (Cons (Pair "./" "a/b/c/") (Cons (Pair ".." "a/b/") (Cons (Pair "../" "a/b/")
      (Cons (Pair "../g" "a/b/g") (Cons (Pair "../.." "a/") (Cons (Pair "../../" "a/")
      (Cons (Pair "../../g" "a/g") (Cons (Pair "../../../g" "a/g") (Cons (Pair "../../../../g" "a/g")
      (Cons (Pair "/./g" "a/g") (Cons (Pair "/../g" "a/g") (Cons (Pair "g." "a/b/c/g.")
      (Cons (Pair ".g" "a/b/c/.g") (Cons (Pair "g.." "a/b/c/g..") (Cons (Pair "..g" "a/b/c/..g")
      (Cons (Pair "./../g" "a/b/g") (Cons (Pair "./g/." "a/b/c/g/") (Cons (Pair "g/./h" "a/b/c/g/h")
      (Cons (Pair "g/../h" "a/b/c/h") (Cons (Pair "g;x=1/./y" "a/b/c/g;x=1/y") (Cons (Pair "g;x=1/../y" "a/b/c/y")
      (Cons (Pair "g?y/./x" "a/b/c/g?y/./x") (Cons (Pair "g?y/../x" "a/b/c/g?y/../x")
      (Cons (Pair "g#s/./x" "a/b/c/g") (Cons (Pair "g#s/../x" "a/b/c/g")
      (Cons (Pair "//x:81/a/./b" "x:81/a/b")
      (Cons (Pair "1g:x" "a/b/c/1g:x") (Cons (Pair "g/x:y" "a/b/c/g/x:y") (Cons (Pair "-:x" "a/b/c/-:x")
      (Cons (Pair "g?y:z" "a/b/c/g?y:z") (Cons (Pair ".:x" "a/b/c/.:x") (Cons (Pair "g//h" "a/b/c/g//h")
      (Cons (Pair ":x" "a/b/c/:x") (Cons (Pair "/a//../b" "a/a/b") (Cons (Pair "/" "a/") (Cons (Pair "?" "a/b/c/d;p")
      (Nil)))))))))))))))))))))))))))))))))))))))))))))))))))))
    (Cons (all (fn (p) (match p ((Pair r s) (eq (result-map url-show (resolve b r)) (Ok s)))))
      (Cons (Pair "http://x/y/../z" "http://x/z") (Cons (Pair "HTTP://x:81" "http://x:81/") (Cons (Pair "http://x:443/" "http://x:443/")
      (Cons (Pair "https://x/y/./z" "https://x/y/z") (Cons (Pair "HTTPS://x:443" "https://x/") (Cons (Pair "https://x:80/" "https://x:80/")
      (Nil))))))))
    (Cons (all (fn (p) (match p ((Pair r e) (eq (resolve b r) (Err e)))))
      (Cons (Pair "ftp://x" (UnsupportedScheme)) (Cons (Pair "g:h" (BadUrl)) (Cons (Pair "mailto:a" (BadUrl))
      (Cons (Pair "a+b-c.d:x" (BadUrl)) (Cons (Pair "Z9://x" (UnsupportedScheme)) (Cons (Pair "a b" (BadUrl)) (Cons (Pair "?a b" (BadUrl))
      (Cons (Pair "/a\tb" (BadUrl)) (Cons (Pair "//" (BadUrl)) (Cons (Pair "//u@h/" (BadUrl)) (Cons (Pair "https:x" (BadUrl)) (Cons (Pair "https://u@h/" (BadUrl))
      (Nil))))))))))))))
    (Nil))))))
  ((Err _) false))))

; RFC 3986 §5.4 for base http://a/b/c/d;p?q, and again for https://a/b/c/d;p?q, then more
; references.
(def internal.url-resolve-examples (fn (resolve) (all (fn (x) x)
  (Cons (internal.rfc-3986 resolve "http://a/b/c/d;p?q" "http://")
  (Cons (internal.rfc-3986 resolve "https://a/b/c/d;p?q" "https://")
  (Cons (eq (result-map url-show (resolve (HttpUrl "a" 80 "/" "") "g")) (Ok "http://a/g"))
  (Cons (eq (result-map url-show (resolve (HttpUrl "a" 80 "" "") "g")) (Ok "http://a/g"))
  (Cons (eq (result-map url-show (resolve (HttpUrl "a" 80 "/x" "") "")) (Ok "http://a/x"))
  (Cons (eq (resolve (HttpsUrl "a" 8443 "/x" "") "/y?z") (Ok (HttpsUrl "a" 8443 "/y" "z")))
  (Cons (eq (resolve (HttpsUrl "a" 8443 "/x" "") "//b") (Ok (HttpsUrl "b" 443 "/" "")))
  (Cons (eq (resolve (HttpsUrl "a" 443 "/x" "") "?q") (Ok (HttpsUrl "a" 443 "/x" "q")))
  (Cons (eq (resolve (HttpUrl "a" 443 "/x" "") "//b:443/c") (Ok (HttpUrl "b" 443 "/c" "")))
  (Cons (eq (resolve (HttpsUrl "a" 443 "/x" "") "http://a/x") (Ok (HttpUrl "a" 80 "/x" "")))
  (Nil))))))))))))))

; The url code's laws, under which the gate mutates its helpers (LAW_TARGETS): the examples,
; and generated urls parsed back from their text and resolved as references.
(law internal.url-examples (fn () (all (fn (x) x) (Cons (internal.url-parse-examples url-parse)
  (Cons (internal.url-show-examples url-show) (Cons (internal.url-resolve-examples url-resolve) (Nil)))))))
(law internal.urls-agree (fn (sec m n ps q f bsec bm bn bps bq r) (let ((u (internal.as-url sec m n ps q)))
  (let ((s (url-show u)))
    (all (fn (x) x) (Cons (eq (url-parse s) (Ok u))
                    (Cons (eq (url-parse (string-append s (string-append "#" f))) (Ok u))
                    (Cons (internal.resolves url-resolve sec m n ps q bsec bm bn bps bq r) (Nil)))))))))

; ---------------------------------------------------------------- requests

(spec internal.body-method? : (-> String (! [] Bool))
  (prop examples (fn () (all (fn (p) (match p ((Pair m r) (eq (internal.body-method? m) r))))
    (Cons (Pair "POST" true) (Cons (Pair "PUT" true) (Cons (Pair "GET" false) (Cons (Pair "post" false)
    (Cons (Pair "HEAD" false) (Cons (Pair "PATCH" false) (Nil)))))))))))
; Whether the method sends a Content-Length even with an empty body.
(def internal.body-method? (fn (m) (if (eq m "POST") true (eq m "PUT"))))

; print-request's examples: requests and the text they print.
(def internal.request-examples (fn ()
    (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Nil) #x"")
                "GET / HTTP/1.1\r\nHost: h\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "POST" (HttpUrl "::1" 8080 "/a" "b") (Cons (Pair "X" "1") (Nil)) #x"")
                "POST /a?b HTTP/1.1\r\nHost: [::1]:8080\r\nX: 1\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "PUT" (HttpUrl "h" 81 "/p" "") (Nil) #x"6869")
                "PUT /p HTTP/1.1\r\nHost: h:81\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nhi")
    (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Nil) #x"6869")
                "GET / HTTP/1.1\r\nHost: h\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nhi")
    (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Nil) #x"21")
                "GET / HTTP/1.1\r\nHost: h\r\nContent-Length: 1\r\nConnection: keep-alive\r\n\r\n!")
    (Cons (Pair (HttpRequest "post" (HttpUrl "h" 80 "/" "") (Nil) #x"")
                "post / HTTP/1.1\r\nHost: h\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "POST" (HttpUrl "h" 80 "/" "")
                  (Cons (Pair "connection" "close") (Cons (Pair "HOST" "x") (Cons (Pair "content-length" "9") (Nil)))) #x"61")
                "POST / HTTP/1.1\r\nconnection: close\r\nHOST: x\r\nContent-Length: 1\r\n\r\na")
    (Cons (Pair (HttpRequest "POST" (HttpUrl "h" 80 "/" "") (Cons (Pair "content-length" "01") (Cons (Pair "X" "y") (Nil))) #x"61")
                "POST / HTTP/1.1\r\nHost: h\r\ncontent-length: 01\r\nX: y\r\nConnection: keep-alive\r\n\r\na")
    (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Cons (Pair "Content-Length" "5") (Nil)) #x"")
                "GET / HTTP/1.1\r\nHost: h\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Cons (Pair "Content-Length" "") (Nil)) #x"")
                "GET / HTTP/1.1\r\nHost: h\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "POST" (HttpUrl "h" 80 "/" "") (Cons (Pair "Transfer-Encoding" "chunked") (Cons (Pair "Content-Length" "3") (Nil))) #x"303d0a")
                "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\nConnection: keep-alive\r\n\r\n0=\n")
    (Cons (Pair (HttpRequest "POST" (HttpUrl "h" 9 "/" "") (Cons (Pair "content-length" "012") (Cons (Pair "X" "y") (Nil))) #x"303132333435363738396162")
                "POST / HTTP/1.1\r\nHost: h:9\r\ncontent-length: 012\r\nX: y\r\nConnection: keep-alive\r\n\r\n0123456789ab")
    (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Cons (Pair "X" "1") (Nil)) #x"")
                "GET / HTTP/1.1\r\nHost: h\r\nX: 1\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "PUT" (HttpUrl "h" 80 "/" "") (Cons (Pair "transfer-encoding" "chunked") (Nil)) #x"")
                "PUT / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: chunked\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "DELETE" (HttpUrl "h" 80 "/" "") (Cons (Pair "Content-Length" "0") (Nil)) #x"")
                "DELETE / HTTP/1.1\r\nHost: h\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "GET" (HttpsUrl "h" 443 "/" "") (Nil) #x"")
                "GET / HTTP/1.1\r\nHost: h\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "GET" (HttpsUrl "h" 80 "/a" "b") (Nil) #x"")
                "GET /a?b HTTP/1.1\r\nHost: h:80\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 443 "/" "") (Nil) #x"")
                "GET / HTTP/1.1\r\nHost: h:443\r\nConnection: keep-alive\r\n\r\n")
    (Cons (Pair (HttpRequest "PUT" (HttpsUrl "::1" 8443 "/p" "") (Nil) #x"6869")
                "PUT /p HTTP/1.1\r\nHost: [::1]:8443\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nhi")
    (Nil))))))))))))))))))))))

(spec print-request : (-> Request (! [exn] Bytes))
  (prop body-last (fn (sec m n ps q hs b) (let ((x (print-request (HttpRequest "PATCH" (internal.as-url sec m n ps q) hs b))))
    (let ((k (bytes-length x)) (j (bytes-length b)))
      (if (>= k j) (eq (bytes-slice (- k j) k x) b) false)))))
  (prop examples (fn () (all (fn (p) (match p ((Pair r t) (eq (print-request r) (string->bytes t))))) (internal.request-examples)))))
(spec internal.request-lines : (-> Request (! [exn] (List String)))
  (prop examples (fn () (all (fn (p) (match p ((Pair r t) (match r ((HttpRequest _ _ _ b)
    (eq (string->bytes (string-append (join "\r\n" (internal.request-lines r)) "\r\n\r\n"))
        (let ((x (string->bytes t))) (bytes-slice 0 (- (bytes-length x) (bytes-length b)) x))))))))
    (internal.request-examples)))))
; The request line, then each header line, as print-request prints them (without the CRLFs).
(def internal.request-lines (fn (r) (match r ((HttpRequest m u hs body) (internal.parts u (fn (s h p path q)
  (let ((has (fn (n) (is-some (header-get n hs)))) (k (bytes-length body)) (cls (internal.fields hs "content-length")))
    (let ((te (has "transfer-encoding"))
          (agree (if (is-none (nth 0 cls)) false
                   (all (fn (v) (eq (internal.number 10 v k) (Some (Some k)))) cls))))
      (let ((given (if (if te false agree) hs
                     (filter (fn (x) (match x ((Pair a _) (not (eq (internal.lower a) "content-length"))))) hs)))
            (add-cl (if te false (if agree false (if (is-some (nth 0 cls)) true (if (> k 0) true (internal.body-method? m)))))))
    (let ((all-hs (append (if (has "host") (Nil) (Cons (Pair "Host" (internal.host-port h p (internal.default-port s))) (Nil)))
                  (append given
                  (append (if add-cl (Cons (Pair "Content-Length" (from-int k)) (Nil)) (Nil))
                          (if (has "connection") (Nil) (Cons (Pair "Connection" "keep-alive") (Nil))))))))
      (Cons (string-append m (string-append " " (string-append (internal.target path q) " HTTP/1.1")))
            (map (fn (x) (match x ((Pair a b) (string-append a (string-append ": " b))))) all-hs))))))))))))

(def print-request : (-> Request (! [exn] Bytes)) (fn (r) (match r ((HttpRequest _ _ _ body)
  (bytes-append (string->bytes (string-append (join "\r\n" (internal.request-lines r)) "\r\n\r\n")) body)))))

; ---------------------------------------------------------------- request validation

(spec internal.tchar? : (-> Char (! [exn] Bool))
  (prop ascii (fn () (all (fn (k) (eq (internal.tchar? (int->char k))
                                      (is-some (string-find (char->string (int->char k)) "!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"))))
                          (range 0 128))))
  (prop non-ascii (fn () (all (fn (k) (not (internal.tchar? (int->char k)))) (Cons 128 (Cons 233 (Cons 20013 (Nil))))))))
; Whether c is an RFC 9110 tchar: an ASCII letter or digit, or one of !#$%&'*+-.^_`|~.
(def internal.tchar? (fn (c) (if (is-alpha c) true (if (is-digit c) true (is-some (string-find (char->string c) "!#$%&'*+-.^_`|~"))))))

(spec internal.token? : (-> String (! [exn] Bool))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (internal.token? s) r))))
    (Cons (Pair "GET" true) (Cons (Pair "M-SEARCH" true) (Cons (Pair "x" true) (Cons (Pair "" false) (Cons (Pair "a b" false)
    (Cons (Pair "a:" false) (Cons (Pair "é" false) (Cons (Pair "GET\r\n" false) (Cons (Pair "!#$%&'*+-.^_`|~09AZaz" true) (Nil)))))))))))))
  (prop appended (fn (s c) (let ((t (internal.as-token s)))
    (eq (internal.token? (string-append t (char->string c))) (internal.tchar? c))))))
; Whether s is a token: one or more tchars (a method, a header name).
(def internal.token? (fn (s) (if (eq s "") false (all internal.tchar? (chars s)))))

; A generated string as a token: each char that is not a tchar becomes x; "" is "x".
(def internal.as-token (fn (s) (let ((t (from-chars (map (fn (c) (if (internal.tchar? c) c #\x)) (chars s)))))
  (if (eq t "") "x" t))))
; A generated string as a header value: control chars but tab, and DEL, become x.
(def internal.as-value (fn (s) (from-chars (map (fn (c) (if (internal.value-char? c) c #\x)) (chars s)))))

(spec internal.check-headers : (-> (List (Pair String String)) (! [exn] (Option String)))
  (prop clean (fn (hs) (eq (internal.check-headers (map (fn (p) (match p ((Pair k v) (Pair (internal.as-token k) (internal.as-value v))))) hs)) (None))))
  (prop examples (fn () (all (fn (p) (match p ((Pair hs r) (eq (internal.check-headers hs) r))))
    (Cons (Pair (Nil) (None))
    (Cons (Pair (Cons (Pair "X" "a b\té") (Nil)) (None))
    (Cons (Pair (Cons (Pair "X" "1") (Cons (Pair "Y Z" "2") (Nil))) (Some "a header name is not a token"))
    (Cons (Pair (Cons (Pair "X" "a\r\nY: 1") (Nil)) (Some "the value of header X holds a control character"))
    (Cons (Pair (Cons (Pair "X" "a\rb") (Nil)) (Some "the value of header X holds a control character"))
    (Cons (Pair (Cons (Pair "X" "a\nb") (Nil)) (Some "the value of header X holds a control character"))
    (Cons (Pair (Cons (Pair "X" (char->string (int->char 0))) (Nil)) (Some "the value of header X holds a control character"))
    (Cons (Pair (Cons (Pair "" "1") (Nil)) (Some "a header name is not a token"))
    (Cons (Pair (Cons (Pair "A" "\r") (Cons (Pair "B C" "1") (Nil))) (Some "the value of header A holds a control character"))
    (Cons (Pair (Cons (Pair "X" "1") (Cons (Pair "Y" "\n") (Nil))) (Some "the value of header Y holds a control character"))
    (Cons (Pair (Cons (Pair "X" (char->string (int->char 127))) (Nil)) (Some "the value of header X holds a control character"))
    (Cons (Pair (Cons (Pair "X" (char->string (int->char 27))) (Nil)) (Some "the value of header X holds a control character"))
    (Nil)))))))))))))))))
(spec internal.value-char? : (-> Char (! [] Bool))
  (prop examples (fn () (all (fn (p) (match p ((Pair k r) (eq (internal.value-char? (int->char k)) r))))
    (Cons (Pair 0 false) (Cons (Pair 8 false) (Cons (Pair 9 true) (Cons (Pair 10 false) (Cons (Pair 13 false) (Cons (Pair 31 false)
    (Cons (Pair 32 true) (Cons (Pair 126 true) (Cons (Pair 127 false) (Cons (Pair 128 true) (Cons (Pair 233 true) (Nil))))))))))))))))
; Whether c may be sent in a header value (RFC 9110 §5.5): a space, a tab, a visible char, or
; non-ASCII; not another control char or DEL. (The response parser is laxer: it refuses only CR,
; LF and NUL in the values it reads.)
(def internal.value-char? (fn (c) (let ((k (char->int c))) (if (eq k 9) true (if (< k 32) false (not (eq k 127)))))))

; None when every header name is a token and no header value holds a control char, else why the
; first bad one is bad (a bad name is not quoted: it may hold a CR or LF itself). For request headers here, and response headers alike.
(def internal.check-headers (fn (hs) (match hs
  ((Nil) (None))
  ((Cons (Pair k v) r)
    (if (internal.token? k)
      (if (all internal.value-char? (chars v))
          (internal.check-headers r)
          (Some (string-append "the value of header " (string-append k " holds a control character"))))
      (Some "a header name is not a token"))))))

; Whether b's CR and LF bytes come only as CRLF pairs.
(def internal.crlf-only (fn (b) (let ((n (bytes-length b)))
  (all (fn (i) (let ((k (bytes-get i b)))
                 (if (eq k 13) (if (< (+ i 1) n) (eq (bytes-get (+ i 1) b) 10) false)
                   (if (eq k 10) (if (> i 0) (eq (bytes-get (- i 1) b) 13) false) true))))
       (range 0 n)))))
; A char to inject into a method or header name (not a tchar), or into a value.
(def internal.bad-name-char (fn (n) (int->char (match (nth (internal.below n 10) (Cons 13 (Cons 10 (Cons 0 (Cons 32 (Cons 58 (Cons 40 (Cons 34 (Cons 127 (Cons 233 (Cons 9 (Nil))))))))))))
  ((Some k) k) ((None) 120)))))
(def internal.bad-value-char (fn (n) (int->char (match (nth (internal.below n 6) (Cons 13 (Cons 10 (Cons 0 (Cons 1 (Cons 31 (Cons 127 (Nil)))))))) ((Some k) k) ((None) 120)))))
; A char to inject into a url's host or path: not allowed there.
(def internal.bad-url-char (fn (n) (int->char (match (nth (internal.below n 6) (Cons 13 (Cons 10 (Cons 0 (Cons 32 (Cons 127 (Cons 9 (Nil)))))))) ((Some k) k) ((None) 120)))))
; s with c put in at offset (n mod (|s| + 1)) of its chars.
(def internal.inject (fn (s c n) (let ((cs (chars s)))
  (let ((i (internal.below n (+ 1 (length cs)))))
    (from-chars (append (take i cs) (Cons c (drop i cs))))))))

(spec internal.check-request : (-> Request (! [exn] (Option String)))
  (prop prints-clean (fn (sec m h n ps q path hs b raw) (let ((u (if raw (internal.url-of (if sec (internal.Https) (internal.Http)) h n path q) (internal.as-url sec (string-append "h" m) n ps q))))
    (let ((r (if raw (HttpRequest m u hs b)
               (HttpRequest (internal.as-token m) u (map (fn (p) (match p ((Pair k v) (Pair (internal.as-token k) (internal.as-value v))))) hs) b))))
      (match (internal.check-request r)
        ((None) (let ((ls (internal.request-lines r)))
          (if (all (fn (l) (if (is-some (string-find "\r" l)) false (is-none (string-find "\n" l)))) ls)
              (eq (print-request r) (bytes-append (string->bytes (string-append (join "\r\n" ls) "\r\n\r\n")) b))
              false)))
        ((Some _) raw))))))
  (prop refuses (fn (sec m n ps q hs k v c i) (let ((u (internal.as-url sec "h" n ps q)) (meth (internal.as-token m))
                                                (good (map (fn (p) (match p ((Pair a b) (Pair (internal.as-token a) (internal.as-value b))))) hs))
                                                (name (internal.as-token k)) (val (internal.as-value v)))
    (internal.parts u (fn (us uh up upath uq)
    (all (fn (r) (is-some (internal.check-request r)))
      (Cons (HttpRequest (internal.inject meth (internal.bad-name-char c) i) u good #x"")
      (Cons (HttpRequest meth u (append good (Cons (Pair (internal.inject name (internal.bad-name-char c) i) val) (Nil))) #x"")
      (Cons (HttpRequest meth u (Cons (Pair name (internal.inject val (internal.bad-value-char c) i)) good) #x"")
      (Cons (HttpRequest meth (internal.url-of us (internal.inject uh (internal.bad-url-char c) i) up upath uq) good #x"")
      (Cons (HttpRequest meth (internal.url-of us uh up (internal.inject upath (internal.bad-url-char c) i) uq) good #x"")
      (Cons (HttpRequest meth (internal.url-of us uh up upath (internal.inject uq (internal.bad-url-char c) i)) good #x"")
      (Nil)))))))))))))
  (prop examples (fn () (let ((u (HttpUrl "h" 80 "/" "")))
    (all (fn (p) (match p ((Pair r e) (eq (internal.check-request r) e))))
      (Cons (Pair (HttpRequest "GET" u (Nil) #x"0d0a") (None))
      (Cons (Pair (HttpRequest "M-SEARCH" u (Cons (Pair "X-Y_z~" "a\tb") (Nil)) #x"") (None))
      (Cons (Pair (HttpRequest "GET / HTTP/1.1\r\nX: y\r\n\r\nGET" u (Nil) #x"") (Some "the method is not a token"))
      (Cons (Pair (HttpRequest "" u (Nil) #x"") (Some "the method is not a token"))
      (Cons (Pair (HttpRequest "G T" u (Cons (Pair "X\r\nY" "1") (Nil)) #x"") (Some "the method is not a token"))
      (Cons (Pair (HttpRequest "GET" u (Cons (Pair "X\r\nY" "1") (Nil)) #x"") (Some "a header name is not a token"))
      (Cons (Pair (HttpRequest "GET" u (Cons (Pair "X" "a\r\nEvil: 1") (Nil)) #x"") (Some "the value of header X holds a control character"))
      (Cons (Pair (HttpRequest "GET" (HttpUrl "h\r\nX: 1" 80 "/" "") (Nil) #x"") (Some "the url's host or port is not valid"))
      (Cons (Pair (HttpRequest "GET" (HttpUrl "" 80 "/" "") (Nil) #x"") (Some "the url's host or port is not valid"))
      (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 65536 "/" "") (Nil) #x"") (Some "the url's host or port is not valid"))
      (Cons (Pair (HttpRequest "GET" (HttpUrl "[::1]" 80 "/" "") (Nil) #x"") (Some "the url's host or port is not valid"))
      (Cons (Pair (HttpRequest "GET" (HttpUrl "::1" 80 "/a b" "") (Nil) #x"") (Some "the url's path or query holds a control byte, space or DEL"))
      (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "q\r\nX: 1") (Nil) #x"") (Some "the url's path or query holds a control byte, space or DEL"))
      (Cons (Pair (HttpRequest "G\tT" (HttpUrl "h\r" 80 "/ " "") (Nil) #x"") (Some "the method is not a token"))
      (Cons (Pair (HttpRequest "GET" (HttpUrl "h\r" 80 "/ " "") (Nil) #x"") (Some "the url's host or port is not valid"))
      (Cons (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/ " "") (Cons (Pair "X Y" "1") (Nil)) #x"") (Some "the url's path or query holds a control byte, space or DEL"))
      (Cons (Pair (HttpRequest "GET" (HttpUrl "::1" 0 "/é" "?x") (Cons (Pair "X" "a\tb é") (Nil)) #x"") (None))
      (Cons (Pair (HttpRequest "GET" (HttpsUrl "::1" 443 "/" "") (Nil) #x"") (None))
      (Cons (Pair (HttpRequest "GET" (HttpsUrl "h" 65536 "/" "") (Nil) #x"") (Some "the url's host or port is not valid"))
      (Cons (Pair (HttpRequest "GET" (HttpsUrl "h" 443 "/a b" "") (Nil) #x"") (Some "the url's path or query holds a control byte, space or DEL"))
      (Nil))))))))))))))))))))))))))
; None when r may be sent as print-request prints it (the method and every header name an RFC
; 9110 token; the url's host and port as addr-parse reads them, its path and query of target
; chars; no header value with a control char but tab), else why not. print-request does not
; check; request refuses a request this refuses with (BadRequest reason).
(def internal.check-request (fn (r) (match r ((HttpRequest m u hs _) (internal.parts u (fn (_ h p path q)
  (if (internal.token? m)
    (if (eq (addr-parse (addr-show (NetAddr h p))) (Some (NetAddr h p)))
      (if (if (all internal.target-char? (chars path)) (all internal.target-char? (chars q)) false) (internal.check-headers hs)
        (Some "the url's path or query holds a control byte, space or DEL"))
      (Some "the url's host or port is not valid"))
    (Some "the method is not a token"))))))))

; ---------------------------------------------------------------- the response parser

; Where the parser is. Head: in the head; the next \n search starts at scan in the buffer,
; used bytes of earlier lines were taken, lines holds them (last first), and that many interim
; (1xx) responses came before it (at most 8 are skipped). Body: the head is
; parsed (the response, with an empty body), the framing, the body so far (a stack of pieces,
; see push-piece) and its length so far, which only until-close and chunked bodies keep (they
; check max-body as they go; a Content-Length was checked against it once).
(data internal.Phase
  (internal.Head Int Int (List Bytes) Int)
  (internal.Body Response internal.Frame (List (Pair Int Bytes)) Int))

; How the body is framed. Sized: this many bytes are left. UntilClose: until EOF. ChunkLine:
; a chunk-size line is next (its \n search starts at scan). ChunkData: this many bytes of the
; chunk are left (at least 1). ChunkEnd: the \r\n after a chunk's data is next. Trailer:
; trailer lines are next (scan, and the bytes of earlier trailer lines).
(data internal.Frame
  (internal.Sized Int)
  (internal.UntilClose)
  (internal.ChunkLine Int)
  (internal.ChunkData Int)
  (internal.ChunkEnd)
  (internal.Trailer Int Int))

; HEAD request?, max-body (at least 0), the head limit (65536: a head, a chunk-size line or the
; trailers longer than this are refused), bytes fed but not yet taken, where it is.
(data HttpParser (HttpParser Bool Int Int Bytes internal.Phase))

(data HttpStep (HttpNeedMore HttpParser) (HttpDone Response Bytes) (HttpBad String) (HttpTooLarge))

; Bytes from generated Ints over \n, \r, : and a, so the search targets come up.
(def internal.sample (fn (ns) (fold (fn (b n) (bytes-append b (let ((k (internal.below n 4)))
  (if (eq k 0) #x"0a" (if (eq k 1) #x"0d" (if (eq k 2) #x"3a" #x"61")))))) #x"" ns)))

; Model: the first offset of i .. |b| - 1 that holds x.
(def internal.index-model (fn (b x i) (find (fn (j) (eq (bytes-get j b) x)) (range i (bytes-length b)))))

(spec internal.index-from : (-> Bytes Int Int (! [exn] (Option Int)))
  (prop model (fn (ns x k) (let ((b (internal.sample ns)) (c (if (eq (internal.below x 2) 0) 10 58)))
    (let ((i (internal.below k (+ 1 (bytes-length b)))))
      (eq (internal.index-from b c i) (internal.index-model b c i))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair b (Pair x i)) r) (eq (internal.index-from b x i) r))))
    (Cons (Pair (Pair #x"" (Pair 10 0)) (None)) (Cons (Pair (Pair #x"0a" (Pair 10 0)) (Some 0))
    (Cons (Pair (Pair #x"610a0a" (Pair 10 0)) (Some 1)) (Cons (Pair (Pair #x"610a0a" (Pair 10 2)) (Some 2))
    (Cons (Pair (Pair #x"610a0a" (Pair 10 3)) (None)) (Cons (Pair (Pair #x"610a" (Pair 97 1)) (None))
    (Cons (Pair (Pair #x"0a" (Pair 10 5)) (None)) (Nil))))))))))))
; The first offset j >= i with (bytes-get j b) = x, or None.
(def internal.index-from (fn (b x i) (if (>= i (bytes-length b)) (None)
  (if (eq (bytes-get i b) x) (Some i) (internal.index-from b x (+ i 1))))))
(assume-total internal.index-from)

; b without one trailing \r.
(def internal.drop-cr : (-> Bytes (! [exn] Bytes)) (fn (b) (let ((n (bytes-length b)))
  (if (eq n 0) b (if (eq (bytes-get (- n 1) b) 13) (bytes-slice 0 (- n 1) b) b)))))

; The sample alphabet without \n.
(def internal.sample-no-nl (fn (ns) (fold (fn (b n) (bytes-append b (let ((k (internal.below n 3)))
  (if (eq k 0) #x"0d" (if (eq k 1) #x"3a" #x"61"))))) #x"" ns)))

(spec internal.cut-line : (-> Bytes Int Int (! [exn] (Option (Result (Pair Bytes Bytes) Unit))))
  (prop model (fn (ns k j) (let ((b (internal.sample ns)))
    (let ((room (internal.below k (+ 3 (bytes-length b))))
          (i (internal.below j (+ 1 (unwrap-or (bytes-length b) (internal.index-model b 10 0))))))
      (eq (internal.cut-line b i room)
          (match (internal.index-model b 10 0)
            ((Some e) (if (> (+ e 1) room) (Some (Err unit))
                        (Some (Ok (Pair (internal.drop-cr (bytes-slice 0 e b)) (bytes-slice (+ e 1) (bytes-length b) b))))))
            ((None) (if (>= (bytes-length b) room) (Some (Err unit)) (None)))))))))
  (prop resumes (fn (ns ms k) (let ((a (internal.sample-no-nl ns)) (c (internal.sample ms)))
    (let ((b (bytes-append a c)) (room (internal.below k 20)))
      (eq (internal.cut-line b (bytes-length a) room) (internal.cut-line b 0 room))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair b (Pair i room)) r) (eq (internal.cut-line b i room) r))))
    (Cons (Pair (Pair #x"" (Pair 0 1)) (None)) (Cons (Pair (Pair #x"" (Pair 0 0)) (Some (Err unit)))
    (Cons (Pair (Pair #x"61" (Pair 0 2)) (None)) (Cons (Pair (Pair #x"61" (Pair 0 1)) (Some (Err unit)))
    (Cons (Pair (Pair #x"610a62" (Pair 0 2)) (Some (Ok (Pair #x"61" #x"62")))) (Cons (Pair (Pair #x"610a62" (Pair 0 1)) (Some (Err unit)))
    (Cons (Pair (Pair #x"610d0a62" (Pair 0 3)) (Some (Ok (Pair #x"61" #x"62")))) (Cons (Pair (Pair #x"0d0d0a" (Pair 1 9)) (Some (Ok (Pair #x"0d" #x""))))
    (Cons (Pair (Pair #x"0a" (Pair 0 1)) (Some (Ok (Pair #x"" #x"")))) (Cons (Pair (Pair #x"0d0a" (Pair 0 9)) (Some (Ok (Pair #x"" #x""))))
    (Cons (Pair (Pair #x"0a0a" (Pair 1 9)) (Some (Ok (Pair #x"0a" #x"")))) (Cons (Pair (Pair #x"610d" (Pair 0 3)) (None))
    (Nil)))))))))))))))))
; The line at the start of b, searching for its \n from i: None, it needs more bytes;
; (Some (Ok (Pair line rest))), the line without its \n and one \r before it, and the bytes
; after it; (Some (Err unit)), the line and its \n come to more than room bytes. Without a \n
; the line is too long once b holds room bytes (the \n would make room + 1).
(def internal.cut-line (fn (b i room) (match (internal.index-from b 10 i)
  ((Some j) (if (> (+ j 1) room) (Some (Err unit))
    (Some (Ok (Pair (internal.drop-cr (bytes-slice 0 j b)) (bytes-slice (+ j 1) (bytes-length b) b))))))
  ((None) (if (>= (bytes-length b) room) (Some (Err unit)) (None))))))

; A generated Int as three digits (low first) in base 16 (upper case when up) or 10.
(def internal.digits (fn (base n up) (let ((ds (if (eq base 10) "0123456789" (if up "0123456789ABCDEF" "0123456789abcdef"))))
  (let ((go (fn (k) (string-char-at (internal.below k base) ds))))
    (from-chars (Cons (go n) (Cons (go (/ n base)) (Cons (go (/ n (* base base))) (Nil)))))))))
; Model: the value of digit string s (short enough not to wrap), or None past room.
(def internal.value-model (fn (base s room) (let ((v (fold (fn (acc c) (+ (* acc base) (unwrap-or 0 (internal.digit base c)))) 0 (chars s))))
  (if (> v room) (None) (Some v)))))

(spec internal.number : (-> Int String Int (! [exn] (Option (Option Int))))
  (prop hex (fn (n up k) (let ((room (internal.below k 5000)) (s (internal.digits 16 n up)))
    (eq (internal.number 16 s room) (Some (internal.value-model 16 s room))))))
  (prop decimal (fn (n k) (let ((room (internal.below k 1200)) (s (internal.digits 10 n false)))
    (eq (internal.number 10 s room) (Some (internal.value-model 10 s room))))))
  (prop non-digit (fn (n c) (let ((s (internal.digits 10 n false)))
    (if (is-some (internal.digit 16 c)) true
      (eq (internal.number 16 (string-append s (char->string c)) 1000) (None))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair base (Pair s room)) r) (eq (internal.number base s room) r))))
    (Cons (Pair (Pair 10 (Pair "" 9)) (None)) (Cons (Pair (Pair 10 (Pair "0" 0)) (Some (Some 0)))
    (Cons (Pair (Pair 10 (Pair "12" 12)) (Some (Some 12))) (Cons (Pair (Pair 10 (Pair "13" 12)) (Some (None)))
    (Cons (Pair (Pair 10 (Pair "a" 99)) (None)) (Cons (Pair (Pair 16 (Pair "fF" 255)) (Some (Some 255)))
    (Cons (Pair (Pair 16 (Pair "100" 255)) (Some (None))) (Cons (Pair (Pair 16 (Pair "g" 99)) (None))
    (Cons (Pair (Pair 16 (Pair "1 2" 99)) (None)) (Cons (Pair (Pair 10 (Pair "-1" 99)) (None)) (Cons (Pair (Pair 10 (Pair "+1" 99)) (None))
    (Cons (Pair (Pair 10 (Pair "0009" 9)) (Some (Some 9))) (Cons (Pair (Pair 16 (Pair "/:@G`g" 99)) (None))
    (Cons (Pair (Pair 10 (Pair "4611686018427387903" 4611686018427387903)) (Some (Some 4611686018427387903)))
    (Cons (Pair (Pair 10 (Pair "4611686018427387904" 4611686018427387903)) (Some (None)))
    (Cons (Pair (Pair 10 (Pair "46116860184273879030" 4611686018427387903)) (Some (None)))
    (Cons (Pair (Pair 16 (Pair "3fffffffffffffff" 4611686018427387903)) (Some (Some 4611686018427387903)))
    (Cons (Pair (Pair 16 (Pair "4000000000000000" 4611686018427387903)) (Some (None)))
    (Cons (Pair (Pair 16 (Pair "ffffffffffffffffffff" 4611686018427387903)) (Some (None)))
    (Cons (Pair (Pair 16 (Pair "3fffffffffffffff" 4611686018427387902)) (Some (None)))
    (Cons (Pair (Pair 16 (Pair "8000000000000005" 4611686018427387903)) (Some (None)))
    (Cons (Pair (Pair 10 (Pair "x99999999999999999999" 5)) (None)) (Cons (Pair (Pair 10 (Pair "99999999999999999999x" 5)) (None))
    (Cons (Pair (Pair 10 (Pair "20" 19)) (Some (None))) (Cons (Pair (Pair 10 (Pair "20" 20)) (Some (Some 20)))
    (Cons (Pair (Pair 10 (Pair "19" 20)) (Some (Some 19))) (Cons (Pair (Pair 10 (Pair "21" 20)) (Some (None)))
    (Nil))))))))))))))))))))))))))))))))
; s as a number in base: None when s is empty or holds a non-digit; (Some None) when it is
; more than room (room >= 0); else (Some (Some n)). The fold's None (a non-digit) and (Some
; None) (too large) stick. The test is on room's side (v > room / base,
; d > room - v * base), so a long digit string cannot wrap around the largest Int.
(def internal.number (fn (base s room) (if (eq s "") (None)
  (fold (fn (acc c) (match (internal.digit base c)
          ((None) (None))
          ((Some x) (match acc
            ((Some (Some v)) (Some (if (> v (/ room base)) (None)
                                     (let ((w (* v base))) (if (> x (- room w)) (None) (Some (+ w x)))))))
            (_ acc)))))
        (Some (Some 0)) (chars s)))))

(spec internal.digit : (-> Int Char (! [] (Option Int)))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair base c) r) (eq (internal.digit base c) r))))
    (Cons (Pair (Pair 16 #\0) (Some 0)) (Cons (Pair (Pair 16 #\9) (Some 9)) (Cons (Pair (Pair 16 #\a) (Some 10))
    (Cons (Pair (Pair 16 #\f) (Some 15)) (Cons (Pair (Pair 16 #\A) (Some 10)) (Cons (Pair (Pair 16 #\F) (Some 15))
    (Cons (Pair (Pair 16 #\/) (None)) (Cons (Pair (Pair 16 #\:) (None)) (Cons (Pair (Pair 16 #\`) (None))
    (Cons (Pair (Pair 16 #\g) (None)) (Cons (Pair (Pair 16 #\@) (None)) (Cons (Pair (Pair 16 #\G) (None))
    (Cons (Pair (Pair 10 #\9) (Some 9)) (Cons (Pair (Pair 10 #\a) (None)) (Cons (Pair (Pair 10 #\A) (None))
    (Cons (Pair (Pair 16 #\x) (None)) (Cons (Pair (Pair 16 (int->char 5)) (None)) (Cons (Pair (Pair 10 (int->char 9)) (None))
    (Cons (Pair (Pair 16 #\[) (None)) (Cons (Pair (Pair 16 #\é) (None)) (Nil)))))))))))))))))))))))))
; The value of the digit c in base 16 or 10, if it is one: 0-9, then a-f or A-F from 10 (any
; other char gets a value of at least base).
(def internal.digit (fn (base c) (let ((k (char->int c)))
  (let ((v (if (if (>= k 48) (<= k 57) false) (- k 48) (if (>= k 97) (- k 87) (if (>= k 65) (- k 55) base)))))
    (if (< v base) (Some v) (None))))))

(spec internal.header : (-> Bytes (! [exn] (Option (Pair String String))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (internal.header (string->bytes s)) r))))
    (Cons (Pair "X:1" (Some (Pair "X" "1"))) (Cons (Pair "X:  a b \t" (Some (Pair "X" "a b"))) (Cons (Pair "X:" (Some (Pair "X" "")))
    (Cons (Pair ":v" (None)) (Cons (Pair "X Y: 1" (None)) (Cons (Pair "X :1" (None)) (Cons (Pair "X\t:1" (None))
    (Cons (Pair "é: 1" (None)) (Cons (Pair "~!: 1" (Some (Pair "~!" "1"))) (Cons (Pair (string-append "X" (string-append (char->string (int->char 127)) ": 1")) (None))
    (Cons (Pair " X: 1" (None)) (Cons (Pair "NoColon" (None)) (Cons (Pair "X: a\rb" (None)) (Cons (Pair "X: a\nb" (None)) (Cons (Pair "X:\r" (None)) (Cons (Pair "::v" (None)) (Cons (Pair "X: a:b" (Some (Pair "X" "a:b"))) (Cons (Pair "" (None))
    (Cons (Pair "Ab: é" (Some (Pair "Ab" "é"))) (Cons (Pair (string-append (char->string (int->char 31)) ": 1") (None)) (Cons (Pair (string-append "a" (string-append (char->string (int->char 31)) ": 1")) (None)) (Nil)))))))))))))))))))))))))
  (prop latin1 (fn () (eq (internal.header #x"583a20ff") (Some (Pair "X" "ÿ"))))))
(spec internal.ows-at : (-> Int Bytes (! [exn] Bool))
  (prop examples (fn () (all (fn (p) (match p ((Pair j r) (eq (internal.ows-at j #x"6120091f21080a0d00") r))))
    (Cons (Pair 0 false) (Cons (Pair 1 true) (Cons (Pair 2 true) (Cons (Pair 3 false) (Cons (Pair 4 false)
    (Cons (Pair 5 false) (Cons (Pair 6 false) (Cons (Pair 7 false) (Cons (Pair 8 false) (Nil))))))))))))))
; Whether byte j of b is a space or a tab.
(def internal.ows-at (fn (j b) (let ((k (bytes-get j b))) (if (eq k 32) true (eq k 9)))))

(spec internal.ows-start : (-> Int Int Bytes (! [exn] Int))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair i e) r) (eq (internal.ows-start i e #x"20612009622020") r))))
    (Cons (Pair (Pair 0 7) 1) (Cons (Pair (Pair 1 7) 1) (Cons (Pair (Pair 2 7) 4) (Cons (Pair (Pair 2 3) 3) (Cons (Pair (Pair 2 2) 2)
    (Cons (Pair (Pair 5 7) 7) (Cons (Pair (Pair 0 0) 0) (Cons (Pair (Pair 7 7) 7) (Nil)))))))))))))
; The first offset of i .. e - 1 (i <= e) that is not a space or tab, or e.
(def internal.ows-start (fn (i e b) (if (>= i e) i (if (internal.ows-at i b) (internal.ows-start (+ i 1) e b) i))))
(assume-total internal.ows-start)

(spec internal.ows-end : (-> Int Int Bytes (! [exn] Int))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair i e) r) (eq (internal.ows-end i e #x"20612009622020") r))))
    (Cons (Pair (Pair 0 7) 5) (Cons (Pair (Pair 0 5) 5) (Cons (Pair (Pair 0 4) 2) (Cons (Pair (Pair 3 4) 3) (Cons (Pair (Pair 1 1) 1)
    (Cons (Pair (Pair 0 1) 0) (Cons (Pair (Pair 0 0) 0) (Cons (Pair (Pair 6 7) 6) (Nil)))))))))))))
; e less the spaces and tabs just before it, down to i.
(def internal.ows-end (fn (i e b) (if (<= e i) e (if (internal.ows-at (- e 1) b) (internal.ows-end i (- e 1) b) e))))
(assume-total internal.ows-end)

; Bytes from generated Ints over space, tab and a.
(def internal.ows-sample (fn (ns) (fold (fn (b n) (bytes-append b (let ((k (internal.below n 3)))
  (if (eq k 0) #x"20" (if (eq k 1) #x"09" #x"61"))))) #x"" ns)))

(spec internal.trim-bytes : (-> Int Int Bytes (! [exn] Bytes))
  (prop model (fn (ns k m) (let ((b (internal.ows-sample ns)))
    (let ((i (internal.below k (+ 1 (bytes-length b)))))
      (let ((e (+ i (internal.below m (+ 1 (- (bytes-length b) i))))))
        (eq (internal.trim-bytes i e b) (string->bytes (internal.trim-ows (internal.decode (bytes-slice i e b))))))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (let ((b (string->bytes s))) (eq (internal.trim-bytes 0 (bytes-length b) b) (string->bytes r))))))
    (Cons (Pair "" "") (Cons (Pair " \t a b \t " "a b") (Cons (Pair "\t" "") (Nil))))))))
; Bytes i .. e - 1 of b without the spaces and tabs at either end (0 <= i <= e <= |b|).
(def internal.trim-bytes (fn (i e b) (let ((s (internal.ows-start i e b))) (bytes-slice s (internal.ows-end s e b) b))))

; The text of a header value's bytes, without spaces and tabs at its ends, or None when they
; hold a CR, LF or NUL. It trims the bytes before decoding them: spaces and tabs are single
; bytes in UTF-8 and in ISO 8859-1, so this is the decoded text trimmed.
(def internal.value-text (fn (b)
  (if (any (fn (j) (let ((k (bytes-get j b))) (if (eq k 13) true (if (eq k 10) true (eq k 0))))) (range 0 (bytes-length b)))
      (None)
      (Some (internal.decode (internal.trim-bytes 0 (bytes-length b) b))))))

; A header line as (Pair name value): the name is the bytes before the first ':', non-empty and
; visible ASCII; the value is the rest (see value-text).
(def internal.header (fn (l) (match (internal.index-from l 58 0)
  ((None) (None))
  ((Some i) (if (if (> i 0) (all (fn (j) (let ((k (bytes-get j l))) (if (> k 32) (< k 127) false))) (range 0 i)) false)
    (option-map (fn (v) (Pair (internal.decode (bytes-slice 0 i l)) v)) (internal.value-text (bytes-slice (+ i 1) (bytes-length l) l)))
    (None))))))

(spec internal.status-line : (-> Bytes (! [exn] (Option (Pair Int String))))
  (prop examples (fn () (all (fn (p) (match p ((Pair s r) (eq (internal.status-line (string->bytes s)) r))))
    (Cons (Pair "HTTP/1.1 200 OK" (Some (Pair 200 "OK"))) (Cons (Pair "HTTP/1.0 404 Not Found" (Some (Pair 404 "Not Found")))
    (Cons (Pair "HTTP/1.1 200" (Some (Pair 200 ""))) (Cons (Pair "HTTP/1.1 200 " (Some (Pair 200 "")))
    (Cons (Pair "HTTP/1.9 999 x y " (Some (Pair 999 "x y "))) (Cons (Pair "HTTP/1.1 000 " (Some (Pair 0 "")))
    (Cons (Pair "HTTP/1.1 abc" (None)) (Cons (Pair "HTTP/2.0 200 OK" (None)) (Cons (Pair "HTTP/1.x 200 OK" (None))
    (Cons (Pair "HTTP/1.1  200 OK" (None)) (Cons (Pair "HTTP/1.1 20 OK" (None)) (Cons (Pair "HTTP/1.1 2000 OK" (None))
    (Cons (Pair "HTTP/1.1 200OK" (None)) (Cons (Pair "http/1.1 200 OK" (None)) (Cons (Pair "HTTP/1.1 2x0 OK" (None))
    (Cons (Pair "HTTP/1.1 20x OK" (None)) (Cons (Pair "HTTP/1.1 x00 OK" (None)) (Cons (Pair "HTTP/1.1 /00 OK" (None))
    (Cons (Pair "HTTP/1.1 :00 OK" (None)) (Cons (Pair "HTTP/1./ 200 OK" (None)) (Cons (Pair "HTTP/1.: 200 OK" (None))
    (Cons (Pair "HTTP/1.1 20" (None)) (Cons (Pair "" (None)) (Cons (Pair "HTTP/1.1\t200 OK" (None))
    (Cons (Pair "HTTP/1.1 123 \r" (Some (Pair 123 "\r"))) (Cons (Pair "HTTP/1.1 789 O\rK" (Some (Pair 789 "O\rK")))
    (Cons (Pair "XTTP/1.1 200 OK" (None)) (Cons (Pair "HTTP/1.1 200\tOK" (None)) (Cons (Pair "HTTP/1.1 19/ OK" (None))
    (Cons (Pair "HTTP/1.1 1:0 OK" (None)) (Nil))))))))))))))))))))))))))))))))))
  (prop latin1 (fn () (eq (internal.status-line #x"485454502f312e3120323030204fff") (Some (Pair 200 "Oÿ"))))))
(spec internal.digit-at : (-> Bytes Int (! [exn] (Option Int)))
  (prop examples (fn () (all (fn (p) (match p ((Pair i r) (eq (internal.digit-at #x"2f3035393a" i) r))))
    (Cons (Pair 0 (None)) (Cons (Pair 1 (Some 0)) (Cons (Pair 2 (Some 5)) (Cons (Pair 3 (Some 9)) (Cons (Pair 4 (None)) (Nil))))))))))
; The ASCII digit at offset i of b, or None.
(def internal.digit-at (fn (b i) (let ((k (bytes-get i b))) (if (if (>= k 48) (<= k 57) false) (Some (- k 48)) (None)))))
; "HTTP/1.x SP 3DIGIT SP reason" (or without " reason") as (Pair status reason).
(def internal.status-line (fn (l) (let ((n (bytes-length l)))
  (if (< n 12) (None)
    (if (if (eq (bytes-slice 0 7 l) (string->bytes "HTTP/1.")) (if (is-some (internal.digit-at l 7)) (eq (bytes-get 8 l) 32) false) false)
      (match (Pair (internal.digit-at l 9) (Pair (internal.digit-at l 10) (internal.digit-at l 11)))
        ((Pair (Some a) (Pair (Some b) (Some c)))
          (let ((code (+ (* 100 a) (+ (* 10 b) c))))
            (if (eq n 12) (Some (Pair code ""))
              (if (eq (bytes-get 12 l) 32) (Some (Pair code (internal.decode (bytes-slice 13 n l)))) (None)))))
        (_ (None)))
      (None))))))

; Whether header line l continues the one before it (obs-fold: it starts with a space or tab).
(def internal.folded? (fn (l) (if (> (bytes-length l) 0) (let ((k (bytes-get 0 l))) (if (eq k 32) true (eq k 9))) false)))

; The header lines as (Pair name value)s, or None for a bad one. A folded line joins the value
; before it with one space (RFC 9112 §5.2); there must be a header before it.
(def internal.headers : (-> (List Bytes) (! [exn] (Option (List (Pair String String))))) (fn (ls) (option-map reverse (fold (fn (acc l) (match acc
    ((Some hs) (if (internal.folded? l)
                   (match hs
                     ((Cons (Pair k v) r) (option-map (fn (x) (Cons (Pair k (internal.trim-ows (string-append v (string-append " " x)))) r))
                                                      (internal.value-text l)))
                     ((Nil) (None)))
                   (option-map (fn (h) (Cons h hs)) (internal.header l))))
    ((None) acc)))
  (Some (Nil)) ls))))

; The status line and headers as (Pair http-1.0? response), the response with an empty body,
; or the HttpBad reason.
(def internal.parse-head : (-> (List Bytes) (! [exn] (Result (Pair Bool Response) String))) (fn (lines) (match lines
  ((Nil) (Err "bad status line"))
  ((Cons l hs) (match (internal.status-line l)
    ((None) (Err "bad status line"))
    ((Some (Pair code reason)) (match (internal.headers hs)
      ((None) (Err "bad header"))
      ((Some h) (Ok (Pair (eq (bytes-get 7 l) 48) (HttpResponse code reason h #x"")))))))))))

(spec internal.fields : (-> (List (Pair String String)) String (! [exn] (List String)))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair hs n) r) (eq (internal.fields hs n) r))))
    (Cons (Pair (Pair (Nil) "te") (Nil))
    (Cons (Pair (Pair (Cons (Pair "TE" " a , b") (Cons (Pair "tx" "c") (Cons (Pair "t" "d") (Cons (Pair "te" "") (Nil))))) "te") (Cons "a" (Cons "b" (Cons "" (Nil)))))
    (Cons (Pair (Pair (Cons (Pair "Content-Lengtx" "1") (Cons (Pair "content-length" "2") (Nil))) "content-length") (Cons "2" (Nil)))
    (Nil))))))))
; Every comma-separated field of the headers named n (in lower case; the names match in any
; case), trimmed.
(def internal.fields : (-> (List (Pair String String)) String (! [exn] (List String))) (fn (hs n)
  (concat-map (fn (p) (match p ((Pair k v) (if (if (eq (string-length k) (string-length n)) (eq (internal.lower k) n) false) (map internal.trim-ows (split "," v)) (Nil))))) hs)))

; The framing of a body under these Content-Length fields: none is until close; each must be
; a decimal, all the same number, at most mx.
(def internal.sized : (-> Int (List String) (! [exn] (Result Frame HttpStep))) (fn (mx fs) (match (map (fn (x) (internal.number 10 x 4611686018427387903)) fs)
  ((Nil) (Ok (internal.UntilClose)))
  ((Cons n ns) (if (if (is-none n) true (any (fn (x) (not (eq x n))) ns)) (Err (HttpBad "bad content-length"))
    (match n
      ((Some (Some k)) (if (> k mx) (Err (HttpTooLarge)) (Ok (internal.Sized k))))
      (_ (Err (HttpTooLarge)))))))))

; The framing Transfer-Encoding gives: (Some (Ok chunked-frame)) when the last coding is chunked,
; (Some (Err unit)) for any other last coding, None without the header.
(def internal.te-framing : (-> (List (Pair String String)) (! [exn] (Option (Result Frame Unit)))) (fn (hs) (match (reverse (filter (fn (s) (not (eq s ""))) (internal.fields hs "transfer-encoding")))
  ((Cons c _) (Some (if (eq (internal.lower c) "chunked") (Ok (internal.ChunkLine 0)) (Err unit))))
  ((Nil) (None)))))

; The framing of the body after this head (RFC 9112 §6.3): none for HEAD, 101 (step skips the
; other 1xx before framing), 204 and 304;
; chunked when that is the last transfer coding; until close under any other transfer coding
; (an HTTP/1.0 response, old, may not have one: "bad transfer-encoding");
; else Content-Length, else until close.
(def internal.framing : (-> Bool Bool Int Int (List (Pair String String)) (! [exn] (Result Frame HttpStep))) (fn (hd old mx code hs)
  (if (if hd true (if (eq code 101) true (if (eq code 204) true (eq code 304))))
    (Ok (internal.Sized 0))
    (match (internal.te-framing hs)
      ((Some te) (if old (Err (HttpBad "bad transfer-encoding"))
                   (match te ((Ok fr) (Ok fr)) ((Err _) (Ok (internal.UntilClose))))))
      ((None) (internal.sized mx (internal.fields hs "content-length")))))))

; A chunk-size line's size: hex digits, then optional ;extensions (ignored), spaces and tabs
; allowed around the digits. As internal.number in base 16.
(def internal.chunk-size : (-> Bytes Int (! [exn] (Option (Option Int)))) (fn (l room) (internal.number 16 (internal.trim-ows (internal.before (internal.decode l) ";")) room)))

(spec internal.push-piece : (-> Int Bytes (List (Pair Int Bytes)) (! [] (List (Pair Int Bytes))))
  (prop joins (fn (bs) (eq (internal.stack-bytes (fold (fn (st b) (internal.push-piece 0 b st)) (Nil) bs))
                           (fold bytes-append #x"" bs))))
  (prop shapes (fn () (let ((push (fn (st b) (internal.push-piece 0 b st))))
    (all (fn (p) (match p ((Pair bs r) (eq (fold push (Nil) bs) r))))
      (Cons (Pair (Nil) (Nil)) (Cons (Pair (Cons #x"01" (Nil)) (Cons (Pair 0 #x"01") (Nil)))
      (Cons (Pair (Cons #x"01" (Cons #x"02" (Nil))) (Cons (Pair 1 #x"0102") (Nil)))
      (Cons (Pair (Cons #x"01" (Cons #x"02" (Cons #x"03" (Nil)))) (Cons (Pair 0 #x"03") (Cons (Pair 1 #x"0102") (Nil))))
      (Cons (Pair (Cons #x"01" (Cons #x"02" (Cons #x"03" (Cons #x"04" (Nil))))) (Cons (Pair 2 #x"01020304") (Nil)))
      (Cons (Pair (Cons #x"01" (Cons #x"02" (Cons #x"03" (Cons #x"04" (Cons #x"05" (Cons #x"06" (Nil)))))))
                  (Cons (Pair 1 #x"0506") (Cons (Pair 2 #x"01020304") (Nil))))
      (Nil)))))))))))
  (prop level (fn () (eq (internal.push-piece 1 #x"02" (Cons (Pair 1 #x"01") (Cons (Pair 3 #x"00") (Nil))))
                         (Cons (Pair 2 #x"0102") (Cons (Pair 3 #x"00") (Nil)))))))
; The body's pieces as a stack of (Pair level bytes), newest first: pushing x at level lvl
; joins it with the top while their levels are equal, as a binary counter carries, so each
; byte is copied about log2(pieces) times in all.
(def internal.push-piece (fn (lvl x st) (match st
  ((Cons (Pair l y) r) (if (eq l lvl) (internal.push-piece (+ lvl 1) (bytes-append y x) r) (Cons (Pair lvl x) st)))
  ((Nil) (Cons (Pair lvl x) st)))))

(spec internal.stack-bytes : (-> (List (Pair Int Bytes)) (! [] Bytes))
  (prop examples (fn () (all (fn (p) (match p ((Pair st r) (eq (internal.stack-bytes st) r))))
    (Cons (Pair (Nil) #x"") (Cons (Pair (Cons (Pair 0 #x"03") (Cons (Pair 1 #x"0102") (Nil))) #x"010203")
    (Cons (Pair (Cons (Pair 5 #x"01") (Nil)) #x"01") (Nil))))))))
; The bytes of a stack, oldest first.
(def internal.stack-bytes : (-> (List (Pair Int Bytes)) (! [] Bytes)) (fn (st) (fold (fn (acc p) (match p ((Pair _ y) (bytes-append y acc)))) #x"" st)))

; The response with this body.
(def internal.finish : (-> Response Bytes Response) (fn (meta body) (match meta ((HttpResponse s r hs _) (HttpResponse s r hs body)))))

; What the body machine does with the bytes it holds: goes on (bytes left, frame, pieces,
; total), waits for more, ends (body, rest), or refuses.
(data internal.BodyStep
  (internal.BodyGo Bytes internal.Frame (List (Pair Int Bytes)) Int)
  (internal.BodyWait internal.Frame)
  (internal.BodyEnd Bytes Bytes)
  (internal.BodyBad String)
  (internal.BodyTooLarge))

; One step of a body framed by fr, with max-body mx, the line limit lim, the pieces so far st
; and their length total (kept by until-close and chunked bodies), on the bytes buf: BodyGo
; only after taking at least one byte off buf. Shared by the response and request parsers.
(def internal.body-step : (-> Int Int Frame (List (Pair Int Bytes)) Int Bytes (! [exn] BodyStep)) (fn (mx lim fr st total buf)
  (let ((n (bytes-length buf)))
    (match fr
      ((internal.Sized r) (if (eq r 0) (internal.BodyEnd (internal.stack-bytes st) buf)
        (if (eq n 0) (internal.BodyWait fr)
          (if (< n r) (internal.BodyGo #x"" (internal.Sized (- r n)) (internal.push-piece 0 buf st) total)
            (internal.BodyEnd (bytes-append (internal.stack-bytes st) (bytes-slice 0 r buf)) (bytes-slice r n buf))))))
      ((internal.UntilClose) (if (eq n 0) (internal.BodyWait fr)
        (if (> n (- mx total)) (internal.BodyTooLarge)
          (internal.BodyGo #x"" fr (internal.push-piece 0 buf st) (+ total n)))))
      ((internal.ChunkLine scan) (match (internal.cut-line buf scan lim)
        ((None) (internal.BodyWait (internal.ChunkLine n)))
        ((Some (Err _)) (internal.BodyBad "bad chunk size"))
        ((Some (Ok (Pair l rest))) (match (internal.chunk-size l (- mx total))
          ((None) (internal.BodyBad "bad chunk size"))
          ((Some (None)) (internal.BodyTooLarge))
          ((Some (Some k)) (internal.BodyGo rest (if (eq k 0) (internal.Trailer 0 0) (internal.ChunkData k)) st total))))))
      ((internal.ChunkData r) (if (eq n 0) (internal.BodyWait fr)
        (if (< n r) (internal.BodyGo #x"" (internal.ChunkData (- r n)) (internal.push-piece 0 buf st) (+ total n))
          (internal.BodyGo (bytes-slice r n buf) (internal.ChunkEnd) (internal.push-piece 0 (bytes-slice 0 r buf) st) (+ total r)))))
      ((internal.ChunkEnd) (if (eq n 0) (internal.BodyWait fr)
        (let ((c (bytes-get 0 buf)))
          (if (eq c 10) (internal.BodyGo (bytes-slice 1 n buf) (internal.ChunkLine 0) st total)
            (if (eq c 13) (if (eq n 1) (internal.BodyWait fr)
                            (if (eq (bytes-get 1 buf) 10) (internal.BodyGo (bytes-slice 2 n buf) (internal.ChunkLine 0) st total)
                              (internal.BodyBad "bad chunk")))
              (internal.BodyBad "bad chunk"))))))
      ((internal.Trailer scan used) (match (internal.cut-line buf scan (- lim used))
        ((None) (internal.BodyWait (internal.Trailer n used)))
        ((Some (Err _)) (internal.BodyBad "trailers too large"))
        ((Some (Ok (Pair l rest)))
          (if (eq (bytes-length l) 0) (internal.BodyEnd (internal.stack-bytes st) rest)
            (if (if (if (internal.folded? l) (not (eq used 0)) false) (is-some (internal.value-text l)) (is-some (internal.header l)))
              (internal.BodyGo rest (internal.Trailer 0 (+ used (- n (bytes-length rest)))) st total)
              (internal.BodyBad "bad header"))))))))))

; One step of the parser: (Left p), it took at least one byte and goes on from p; (Right s), it
; stops with s (HttpNeedMore when the bytes it holds decide nothing more).
(def internal.step : (-> HttpParser (! [exn] (Either HttpParser HttpStep))) (fn (p) (match p ((HttpParser hd mx lim buf ph)
  (let ((n (bytes-length buf)) (wait (fn (ph2) (Right (HttpNeedMore (HttpParser hd mx lim buf ph2))))))
    (match ph
      ((internal.Head scan used lines interim) (match (internal.cut-line buf scan (- lim used))
        ((None) (wait (internal.Head n used lines interim)))
        ((Some (Err _)) (Right (HttpBad "head too large")))
        ((Some (Ok (Pair l rest))) (let ((u (+ used (- n (bytes-length rest)))))
          (if (> (bytes-length l) 0) (Left (HttpParser hd mx lim rest (internal.Head 0 u (Cons l lines) interim)))
            (match (internal.parse-head (reverse lines))
              ((Err m) (Right (HttpBad m)))
              ((Ok (Pair old meta)) (match meta ((HttpResponse code _ hs _)
                (if (if (>= code 100) (if (<= code 199) (not (eq code 101)) false) false)
                  (if (>= interim 8) (Right (HttpBad "too many interim responses"))
                    (Left (HttpParser hd mx lim rest (internal.Head 0 0 (Nil) (+ interim 1)))))
                  (match (internal.framing hd old mx code hs)
                    ((Err s) (Right s))
                    ((Ok fr) (Left (HttpParser hd mx lim rest (internal.Body meta fr (Nil) 0)))))))))))))))
      ((internal.Body meta fr st total) (match (internal.body-step mx lim fr st total buf)
        ((internal.BodyGo b fr2 st2 t2) (Left (HttpParser hd mx lim b (internal.Body meta fr2 st2 t2))))
        ((internal.BodyWait fr2) (wait (internal.Body meta fr2 st total)))
        ((internal.BodyEnd body rest) (Right (HttpDone (internal.finish meta body) rest)))
        ((internal.BodyBad m) (Right (HttpBad m)))
        ((internal.BodyTooLarge) (Right (HttpTooLarge)))))))))))

; Steps until the parser stops.
(def internal.run : (-> HttpParser (! [exn div] HttpStep)) (fn (p) (match (internal.step p) ((Left q) (internal.run q)) ((Right s) s))))
(assume-total internal.run)

; What EOF makes of p: the end of a body framed by closing, else too early.
(def internal.eof : (-> HttpParser HttpStep) (fn (p) (match p ((HttpParser _ _ _ buf ph) (match ph
  ((internal.Body meta (internal.UntilClose) st _) (HttpDone (internal.finish meta (internal.stack-bytes st)) buf))
  (_ (HttpBad "connection closed early")))))))

(spec response-parser : (-> String Int (! [] HttpParser))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair m k) r) (eq (response-parser m k) r))))
    (Cons (Pair (Pair "GET" 5) (HttpParser false 5 65536 #x"" (internal.Head 0 0 (Nil) 0)))
    (Cons (Pair (Pair "HEAD" 0) (HttpParser true 0 65536 #x"" (internal.Head 0 0 (Nil) 0)))
    (Cons (Pair (Pair "head" 7) (HttpParser false 7 65536 #x"" (internal.Head 0 0 (Nil) 0)))
    (Cons (Pair (Pair "POST" -3) (HttpParser false 0 65536 #x"" (internal.Head 0 0 (Nil) 0)))
    (Cons (Pair (Pair "GET" 1) (HttpParser false 1 65536 #x"" (internal.Head 0 0 (Nil) 0)))
    (Nil))))))))))
(def response-parser : (-> String Int (! [] HttpParser)) (fn (method mx) (HttpParser (eq method "HEAD") (max 0 mx) 65536 #x"" (internal.Head 0 0 (Nil) 0))))

(spec parse-response : (-> Bytes HttpParser (! [exn] HttpStep))
  (prop generated (fn (n reason hs body extra cuts lf) (internal.parses-back parse-response n reason hs body extra cuts lf)))
  (prop status-lines (fn () (all (fn (x) x) (internal.parser-status parse-response true))))
  (prop framing (fn () (all (fn (x) x) (internal.parser-framing parse-response true))))
  (prop chunked (fn () (all (fn (x) x) (internal.parser-chunked parse-response true))))
  (prop limits (fn () (all (fn (x) x) (internal.parser-limits parse-response true))))
  (prop waits (fn () (all (fn (x) x) (internal.parser-waits parse-response true)))))
(def parse-response : (-> Bytes HttpParser (! [exn] HttpStep)) (fn (chunk p) (if (eq (bytes-length chunk) 0) (internal.eof p)
  (match p ((HttpParser hd mx lim buf ph) (internal.run (HttpParser hd mx lim (bytes-append buf chunk) ph)))))))

; ---------------------------------------------------------------- parser properties

; Test-only: the response as HTTP/1.1 text: the status line, the headers as given (no framing
; header is added), an empty line, the body. With lf, lines end in \n alone.
(def internal.print-response (fn (r lf) (match r ((HttpResponse code reason hs body)
  (let ((eol (if lf "\n" "\r\n")))
    (bytes-append (string->bytes (string-append (join eol
                                                (Cons (string-append "HTTP/1.1 " (string-append (from-int code) (string-append " " reason)))
                                                  (map (fn (x) (match x ((Pair k v) (string-append k (string-append ": " v))))) hs)))
                                 (string-append eol eol)))
                  body))))))

; Test-only: b cut into pieces of 1 + (n mod 9) bytes, one per n, the rest last; no piece is
; empty (an empty chunk is EOF to the parser).
(def internal.cut-into (fn (b ns) (let ((k (bytes-length b))) (match ns
  ((Nil) (if (eq k 0) (Nil) (Cons b (Nil))))
  ((Cons n r) (let ((j (+ 1 (internal.below n 9))))
    (if (>= j k) (if (eq k 0) (Nil) (Cons b (Nil)))
      (Cons (bytes-slice 0 j b) (internal.cut-into (bytes-slice j k b) r)))))))))

; Test-only: n (below 4096) in hex, high digit first, without leading zeros.
(def internal.hex (fn (n up) (let ((t (from-chars (reverse (chars (internal.digits 16 n up))))))
  (let ((u (internal.strip-zeros (chars t)))) (if (eq u "") "0" u)))))
(def internal.strip-zeros (fn (cs) (match cs ((Cons c r) (if (eq c #\0) (internal.strip-zeros r) (from-chars cs))) ((Nil) ""))))

; Test-only: body in chunked encoding, cut as cut-into cuts it, each size line with an
; extension when ext, then the last chunk, the trailers, and the empty line.
(def internal.chunk (fn (body cuts trailers lf ext) (let ((eol (if lf "\n" "\r\n")))
  (bytes-append
    (fold bytes-append #x"" (map (fn (piece) (bytes-append (string->bytes (string-append (internal.hex (bytes-length piece) lf)
                                                                         (string-append (if ext " ;a=b" "") eol)))
                                                            (bytes-append piece (string->bytes eol))))
                                 (internal.cut-into body cuts)))
    (string->bytes (string-append "0" (string-append eol (string-append (join "" (map (fn (x) (match x ((Pair k v) (string-append k (string-append ":" (string-append v eol)))))) trailers))
                                                                        eol))))))))

; Test-only: the step after the chunks in turn: each is fed while the parser needs more, and
; added to the rest once it is done; then EOF when it still needs more.
(def internal.feed-open (fn (pr p chunks) (fold (fn (s c) (match s
    ((HttpNeedMore q) (pr c q))
    ((HttpDone r rest) (HttpDone r (bytes-append rest c)))
    (_ s)))
  (HttpNeedMore p) chunks)))
(def internal.feed (fn (pr p chunks) (match (internal.feed-open pr p chunks) ((HttpNeedMore q) (pr #x"" q)) (s s))))
; Test-only: b in pieces of 1 and 2 bytes in turn.
(def internal.small-pieces (fn (b) (internal.cut-into b (map (fn (i) (internal.below i 2)) (range 0 (bytes-length b))))))

; Test-only: a response from generated values: status 200 .. 599 but not 204 or 304, the reason
; without \r or \n, header names X- and visible ASCII but :, values without CR, LF or NUL
; between < and > (at most 4
; headers, to keep a trial within its budget).
(def internal.sample-response (fn (n reason hs body)
  (let ((c (+ 200 (internal.below n 400))))
    (HttpResponse (if (eq c 204) 200 (if (eq c 304) 200 c))
                  (replace "\n" "x" (replace "\r" "x" reason))
                  (map (fn (p) (match p ((Pair k v)
                         (Pair (string-append "X-" (from-chars (map (fn (ch) (let ((i (char->int ch))) (if (if (> i 32) (if (< i 127) (not (eq ch #\:)) false) false) ch #\x))) (chars k))))
                               (string-append "<" (string-append (replace (char->string (int->char 0)) "x" (replace "\r" "x" (replace "\n" "x" v))) ">"))))))
                       (take 4 hs))
                  body))))

; Generated responses printed and parsed back, under each framing (Content-Length, chunked,
; until close), whole and cut into pieces, at max-body and below it, for HEAD, and after a 1xx.
(def internal.parses-back (fn (pr n reason hs body extra cuts lf)
  (match (internal.sample-response n reason hs body) ((HttpResponse code why hs2 b)
    (let ((k (bytes-length b)) (e (bytes-length extra)) (big 1000000)
          (cl (HttpResponse code why (append hs2 (Cons (Pair (if lf "content-length" "Content-Length") (from-int (bytes-length b))) (Nil))) b))
          (te-hs (append hs2 (Cons (Pair (if lf "Transfer-Encoding" "transfer-encoding") (if lf "gzip, Chunked" "chunked")) (Nil)))))
      (let ((te (HttpResponse code why te-hs b))
            (cl-bytes (internal.print-response cl lf))
            (te-bytes (bytes-append (internal.print-response (HttpResponse code why te-hs #x"") lf) (internal.chunk b cuts hs2 lf (not lf))))
            (close-bytes (internal.print-response (HttpResponse code why hs2 b) lf))
            (closed (HttpDone (HttpResponse code why hs2 (bytes-append b extra)) #x"")))
        (let ((checks (fn (mx bytes want) (let ((p (response-parser "GET" mx)) (whole (bytes-append bytes extra)))
                        (if (eq (internal.feed pr p (Cons whole (Nil))) want) (eq (internal.feed pr p (internal.cut-into whole cuts)) want) false)))))
          (all (fn (x) x)
            (Cons (checks big cl-bytes (HttpDone cl extra))
            (Cons (checks big te-bytes (HttpDone te extra))
            (Cons (checks big close-bytes closed)
            (Cons (checks k cl-bytes (HttpDone cl extra))
            (Cons (checks k te-bytes (HttpDone te extra))
            (Cons (checks (+ k e) close-bytes closed)
            (Cons (if (> k 0) (checks (- k 1) cl-bytes (HttpTooLarge)) true)
            (Cons (if (> k 0) (checks (- k 1) te-bytes (HttpTooLarge)) true)
            (Cons (if (> (+ k e) 0) (checks (- (+ k e) 1) close-bytes (HttpTooLarge)) true)
            (Cons (eq (internal.feed pr (response-parser "HEAD" big) (Cons (bytes-append cl-bytes extra) (Nil)))
                      (HttpDone (HttpResponse code why (match cl ((HttpResponse _ _ h _) h)) #x"") (bytes-append b extra)))
            (Cons (checks big (bytes-append (string->bytes (if lf "HTTP/1.1 100 Continue\nX: 1\n\n" "HTTP/1.1 199 \r\n\r\n")) cl-bytes) (HttpDone cl extra))
            (Nil))))))))))))))))))))

; Test-only: whether the input s gives want, fed whole, and when split also fed in pieces of 1
; and 2 bytes.
(def internal.parses (fn (pr split method mx s want)
  (let ((p (response-parser method mx)) (b (string->bytes s)))
    (if (eq (internal.feed pr p (Cons b (Nil))) want)
        (if split (eq (internal.feed pr p (internal.small-pieces b)) want) true)
        false))))
; Test-only: as parses, for a GET with max-body 99 and the head limit lim.
(def internal.limited (fn (pr split lim s want)
  (let ((p (HttpParser false 99 lim #x"" (internal.Head 0 0 (Nil) 0))) (b (string->bytes s)))
    (if (eq (internal.feed pr p (Cons b (Nil))) want) (if split (eq (internal.feed pr p (internal.small-pieces b)) want) true) false))))
; Test-only: the step the input, fed whole, leaves the parser in (without EOF; the pieces a
; body is kept in depend on how it was fed).
(def internal.waits (fn (pr mx s want)
  (let ((p (response-parser "GET" mx)) (b (string->bytes s)))
    (eq (internal.feed-open pr p (Cons b (Nil))) want))))

(def internal.ok200 (fn (hs body) (HttpResponse 200 "OK" hs body)))
(def internal.cl (fn (n) (Cons (Pair "Content-Length" n) (Nil))))
(def internal.chunked (Cons (Pair "Transfer-Encoding" "chunked") (Nil)))

; The parser on examples: status lines, headers, each framing, EOF, the limits, and where it
; waits.
; Test-only: the parser on examples: status lines and headers. Each is true when the input gives what it should.
(def internal.parser-status (fn (pr split) (let ((big 4611686018427387903) (h200 "HTTP/1.1 200 OK\r\n") (pad (fn (k) (repeat k "a"))))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n" (HttpDone (internal.ok200 (internal.cl "0") #x"") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.0 404 Not Found\r\n\r\n" (HttpDone (HttpResponse 404 "Not Found" (Nil) #x"") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nX: a\rb\r\n\r\n" (HttpBad "bad header"))
    (Cons (internal.parses pr split "GET" 9 (string-append "HTTP/1.1 200 OK\r\nX: a" (string-append (char->string (int->char 0)) "b\r\n\r\n")) (HttpBad "bad header"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nX: a\r\n  b \r\n\tc\r\nY: 1\r\nContent-Length: 0\r\n\r\n"
                           (HttpDone (internal.ok200 (Cons (Pair "X" "a b c") (Cons (Pair "Y" "1") (internal.cl "0"))) #x"") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nX:\r\n \r\n b\r\nContent-Length: 0\r\n\r\n"
                           (HttpDone (internal.ok200 (Cons (Pair "X" "b") (internal.cl "0")) #x"") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\n b\r\n\r\n" (HttpBad "bad header"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nX: a\r\n b\rc\r\n\r\n" (HttpBad "bad header"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200\r\n\r\nab" (HttpDone (HttpResponse 200 "" (Nil) #x"6162") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 abc\r\n\r\n" (HttpBad "bad status line"))
    (Cons (internal.parses pr split "GET" 9 "\r\n" (HttpBad "bad status line"))
    (Cons (internal.parses pr split "GET" 9 "\n\n" (HttpBad "bad status line"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\nContent-Length: 2\n\nhi" (HttpDone (internal.ok200 (internal.cl "2") #x"6869") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\r\nContent-Length: 0\r\n\r\n" (HttpDone (HttpResponse 200 "OK\r" (internal.cl "0") #x"") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nX: 1\r\nY\r\n\r\n" (HttpBad "bad header"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\n: 1\r\n\r\n" (HttpBad "bad header"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nX:  a b \t\r\nContent-Length:0\r\n\r\n"
                           (HttpDone (internal.ok200 (Cons (Pair "X" "a b") (internal.cl "0")) #x"") #x""))
    (Nil)))))))))))))))))))))

; Test-only: the parser on examples: framing without a body, transfer codings, Content-Length and until close. Each is true when the input gives what it should.
(def internal.parser-framing (fn (pr split) (let ((big 4611686018427387903) (h200 "HTTP/1.1 200 OK\r\n") (pad (fn (k) (repeat k "a"))))
    ; framing: no body
    (Cons (internal.parses pr split "HEAD" 9 "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nrest" (HttpDone (internal.ok200 (internal.cl "5") #x"") #x"72657374"))
    (Cons (internal.parses pr split "HEAD" 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n" (HttpDone (internal.ok200 internal.chunked #x"") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n" (HttpBad "bad transfer-encoding"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.0 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nab" (HttpBad "bad transfer-encoding"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.0 200 OK\r\nTransfer-Encoding:\r\nContent-Length: 1\r\n\r\nab"
                           (HttpDone (HttpResponse 200 "OK" (Cons (Pair "Transfer-Encoding" "") (internal.cl "1")) #x"61") #x"62"))
    (Cons (internal.parses pr split "HEAD" 9 "HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n" (HttpDone (HttpResponse 200 "OK" internal.chunked #x"") #x""))
    (Cons (internal.parses pr split "HEAD" 9 "HTTP/1.1 100 C\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nab" (HttpDone (internal.ok200 (internal.cl "2") #x"") #x"6162"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 204 N\r\n\r\n" (HttpDone (HttpResponse 204 "N" (Nil) #x"") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 204 N\r\n\r\n" (HttpBad "too many interim responses"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 204 No\r\nContent-Length: 5\r\n\r\nab" (HttpDone (HttpResponse 204 "No" (internal.cl "5") #x"") #x"6162"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 304 No\r\nContent-Length: 5\r\n\r\nab" (HttpDone (HttpResponse 304 "No" (internal.cl "5") #x"") #x"6162"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 205 R\r\nContent-Length: 1\r\n\r\nab" (HttpDone (HttpResponse 205 "R" (internal.cl "1") #x"61") #x"62"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 303 R\r\nContent-Length: 1\r\n\r\nab" (HttpDone (HttpResponse 303 "R" (internal.cl "1") #x"61") #x"62"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nx" (HttpDone (internal.ok200 (internal.cl "1") #x"78") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 102 A\r\nX: 1\r\n\r\nHTTP/1.1 199 B\r\n\r\nHTTP/1.1 201 C\r\n\r\n" (HttpDone (HttpResponse 201 "C" (Nil) #x"") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 101 Switching\r\nUpgrade: ws\r\n\r\nrest" (HttpDone (HttpResponse 101 "Switching" (Cons (Pair "Upgrade" "ws") (Nil)) #x"") #x"72657374"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 099 Low\r\n\r\nab" (HttpDone (HttpResponse 99 "Low" (Nil) #x"6162") #x""))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nab" (HttpDone (internal.ok200 (internal.cl "1") #x"61") #x"62"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 100 Continue\r\n\r\n" (HttpBad "connection closed early"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n0123456789" (HttpTooLarge))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 100 Continue\r\n\r\n\n" (HttpBad "bad status line"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 100 Continue\r\nX\r\n\r\n" (HttpBad "bad header"))
    ; framing: transfer codings
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\nzz"
                           (HttpDone (internal.ok200 internal.chunked #x"68656c6c6f") #x"7a7a"))
    (Cons (internal.parses pr split "GET" 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n1\r\na\r\n0\r\n\r\n"
                           (HttpDone (internal.ok200 (Cons (Pair "Transfer-Encoding" "gzip, chunked") (Nil)) #x"61") #x""))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked, gzip\r\n\r\n1\r\na\r\n0\r\n\r\n"
                           (HttpDone (internal.ok200 (Cons (Pair "Transfer-Encoding" "chunked, gzip") (Nil)) (string->bytes "1\r\na\r\n0\r\n\r\n")) #x""))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nTransfer-Encoding: CHUNKED ,\r\n\r\n1\r\na\r\n0\r\n\r\n"
                           (HttpDone (internal.ok200 (Cons (Pair "Transfer-Encoding" "CHUNKED ,") (Nil)) #x"61") #x""))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nTransfer-Encoding:\r\nContent-Length: 1\r\n\r\nab"
                           (HttpDone (internal.ok200 (Cons (Pair "Transfer-Encoding" "") (internal.cl "1")) #x"61") #x"62"))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nab\r\n0\r\n\r\n"
                           (HttpDone (internal.ok200 (append (internal.cl "1") internal.chunked) #x"6162") #x""))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\nTRANSFER-ENCODING: chunked\r\n\r\n0\r\n\r\n"
                           (HttpDone (internal.ok200 (Cons (Pair "Transfer-Encoding" "gzip") (Cons (Pair "TRANSFER-ENCODING" "chunked") (Nil))) #x"") #x""))
    ; framing: Content-Length
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: 05\r\n\r\nabcde" (HttpDone (internal.ok200 (internal.cl "05") #x"6162636465") #x""))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: 2, 2\r\ncontent-length: 02\r\n\r\nab"
                           (HttpDone (internal.ok200 (Cons (Pair "Content-Length" "2, 2") (Cons (Pair "content-length" "02") (Nil))) #x"6162") #x""))
    (Cons (all (fn (v) (internal.parses pr split "GET" 99 (string-append "HTTP/1.1 200 OK\r\nContent-Length: " (string-append v "\r\n\r\nab"))
                                        (HttpBad "bad content-length")))
               (Cons "2, 3" (Cons "-1" (Cons "+2" (Cons "" (Cons "2a" (Cons "0x2" (Cons "2," (Cons "1 1" (Nil))))))))))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\nab" (HttpBad "bad content-length"))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: x\r\nContent-Length: 2\r\n\r\nab" (HttpBad "bad content-length"))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: x\r\n\r\nab" (HttpBad "bad content-length"))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: 99999999999999999999\r\n\r\nab" (HttpTooLarge))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nab" (HttpTooLarge))
    (Cons (internal.parses pr split "GET" 2 "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc" (HttpTooLarge))
    (Cons (internal.parses pr split "GET" 3 "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc" (HttpDone (internal.ok200 (internal.cl "3") #x"616263") #x""))
    (Cons (internal.parses pr split "GET" big "HTTP/1.1 200 OK\r\nContent-Length: 4611686018427387904\r\n\r\n" (HttpTooLarge))
    (Cons (internal.parses pr split "GET" big "HTTP/1.1 200 OK\r\nContent-Length: 4611686018427387903\r\n\r\n" (HttpBad "connection closed early"))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nabc" (HttpBad "connection closed early"))
    (Cons (internal.parses pr split "GET" 99 "HTTP/1.1 200 OK\r\nContent-Length: 5" (HttpBad "connection closed early"))
    (Cons (internal.parses pr split "GET" 99 "" (HttpBad "connection closed early"))
    ; framing: until close
    (Cons (internal.parses pr split "GET" 3 "HTTP/1.1 200 OK\r\n\r\nabc" (HttpDone (internal.ok200 (Nil) #x"616263") #x""))
    (Cons (internal.parses pr split "GET" 2 "HTTP/1.1 200 OK\r\n\r\nabc" (HttpTooLarge))
    (Cons (internal.parses pr split "GET" 0 "HTTP/1.1 200 OK\r\n\r\n" (HttpDone (internal.ok200 (Nil) #x"") #x""))
    (Nil)))))))))))))))))))))))))))))))))))))))))))))))))))

; Test-only: the parser on examples: chunked bodies. Each is true when the input gives what it should.
(def internal.parser-chunked (fn (pr split) (let ((big 4611686018427387903) (h200 "HTTP/1.1 200 OK\r\n") (pad (fn (k) (repeat k "a"))))
    ; chunked
    (Cons (all (fn (c) (match c ((Pair s b) (internal.parses pr split "GET" 99 (string-append "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n" s)
                                                             (HttpDone (internal.ok200 internal.chunked b) #x"")))))
      (Cons (Pair "a\r\n0123456789\r\n0\r\n\r\n" #x"30313233343536373839") (Cons (Pair "A\r\n0123456789\r\n0\r\n\r\n" #x"30313233343536373839")
      (Cons (Pair "0a\r\n0123456789\r\n0\r\n\r\n" #x"30313233343536373839") (Cons (Pair "1;name=val\r\nx\r\n0;e\r\n\r\n" #x"78")
      (Cons (Pair "1 ; x\r\nx\r\n0\r\n\r\n" #x"78") (Cons (Pair " 1\t\r\nx\r\n000\r\n\r\n" #x"78") (Cons (Pair "1\nx\n0\n\n" #x"78")
      (Cons (Pair "1\r\nx\r\n0\r\nX: 1\r\n 2\r\n\t3\r\n\r\n" #x"78")
      (Cons (Pair "2\r\nab\r\n1\r\nc\r\n0\r\nX-T: 1\r\nY: 2\r\n\r\n" #x"616263") (Cons (Pair "0\r\n\r\n" #x"") (Nil))))))))))))
    (Cons (all (fn (c) (match c ((Pair s r) (internal.parses pr split "GET" 5 (string-append "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n" s) r))))
      (Cons (Pair "g\r\n" (HttpBad "bad chunk size")) (Cons (Pair "\r\n" (HttpBad "bad chunk size")) (Cons (Pair "-5\r\n" (HttpBad "bad chunk size"))
      (Cons (Pair ";x\r\n" (HttpBad "bad chunk size")) (Cons (Pair "\nx" (HttpBad "bad chunk size")) (Cons (Pair "1\r\na\r\n\nx" (HttpBad "bad chunk size")) (Cons (Pair "1\na\n\nx" (HttpBad "bad chunk size"))
      (Cons (Pair "1\r\naX" (HttpBad "bad chunk")) (Cons (Pair "1\r\na\rX" (HttpBad "bad chunk")) (Cons (Pair "1\r\na\r" (HttpBad "connection closed early"))
      (Cons (Pair "1\r\na" (HttpBad "connection closed early")) (Cons (Pair "1\r\n" (HttpBad "connection closed early"))
      (Cons (Pair "1" (HttpBad "connection closed early")) (Cons (Pair "0\r\nX: 1\r\n" (HttpBad "connection closed early"))
      (Cons (Pair "0\r\n 2\r\n\r\n" (HttpBad "bad header")) (Cons (Pair "1\r\nx\r\n0\r\n 2\r\n\r\n" (HttpBad "bad header"))
      (Cons (Pair "0\r\nX: 1\r\nnocolon\r\n\r\n" (HttpBad "bad header")) (Cons (Pair "0\r\nX: 1\r\n\t2\r\n\rx\r\n" (HttpBad "bad header"))
      (Cons (Pair "0\r\nX: 1\r\nY: a\rb\r\n\r\n" (HttpBad "bad header"))
      (Cons (Pair "0\r\nnocolon\r\n\r\n" (HttpBad "bad header")) (Cons (Pair "6\r\n" (HttpTooLarge))
      (Cons (Pair "3\r\nabc\r\n3\r\n" (HttpTooLarge)) (Cons (Pair "3\r\nabc\r\n2\r\nde\r\n0\r\n\r\nz" (HttpDone (internal.ok200 internal.chunked #x"6162636465") #x"7a"))
      (Cons (Pair "ffffffffffffffffffffffff\r\n" (HttpTooLarge)) (Cons (Pair "fffffffffffffffffffffffg\r\n" (HttpBad "bad chunk size"))
      (Nil)))))))))))))))))))))))))))
    (Cons (internal.parses pr split "GET" big "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4000000000000000\r\n" (HttpTooLarge))
    (Cons (internal.parses pr split "GET" big "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3fffffffffffffff\r\n" (HttpBad "connection closed early"))
    (Nil))))))))

; Test-only: the parser on examples: the head, trailer and chunk-size line limits.
(def internal.parser-limits (fn (pr split) (let ((big 4611686018427387903) (h200 "HTTP/1.1 200 OK\r\n") (pad (fn (k) (repeat k "a"))))
    ; the limits (64 bytes here): a head of 64 bytes fits, 65 do not; the same for trailers and a size line
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "X: " (string-append (pad 40) "\r\n\r\n")))
                            (HttpDone (internal.ok200 (Cons (Pair "X" (pad 40)) (Nil)) #x"") #x""))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "X: " (string-append (pad 41) "\r\n\r\n"))) (HttpBad "head too large"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "X: " (pad 43))) (HttpBad "connection closed early"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "X: " (pad 44))) (HttpBad "head too large"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "X: " (string-append (pad 42) "\n\n")))
                            (HttpDone (internal.ok200 (Cons (Pair "X" (pad 42)) (Nil)) #x"") #x""))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "X: " (string-append (pad 43) "\n\n"))) (HttpBad "head too large"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "X: 1\r\nX: " (string-append (pad 34) "\r\n\r\n")))
                            (HttpDone (internal.ok200 (Cons (Pair "X" "1") (Cons (Pair "X" (pad 34)) (Nil))) #x"") #x""))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "X: 1\r\nX: " (string-append (pad 35) "\r\n\r\n"))) (HttpBad "head too large"))
    (Cons (internal.limited pr split 64 (string-append "HTTP/1.1 100 Continue\r\nX: " (string-append (pad 34) (string-append "\r\n\r\n"
                              (string-append h200 (string-append "X: " (string-append (pad 40) "\r\n\r\n"))))))
                            (HttpDone (internal.ok200 (Cons (Pair "X" (pad 40)) (Nil)) #x"") #x""))
    (Cons (internal.limited pr split 64 (string-append "HTTP/1.1 100 Continue\r\nX: " (string-append (pad 35) "\r\n\r\n")) (HttpBad "head too large"))
    (Cons (internal.limited pr split 64 (string-append "HTTP/1.1 100 Continue\r\n\r\n" (string-append h200 (string-append "X: " (string-append (pad 41) "\r\n\r\n"))))
                            (HttpBad "head too large"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n0\r\nX: " (string-append (pad 57) "\r\n\r\n")))
                            (HttpDone (internal.ok200 internal.chunked #x"") #x""))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n0\r\nX: " (string-append (pad 58) "\r\n\r\n")))
                            (HttpBad "trailers too large"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n0\r\nX: " (pad 60)))
                            (HttpBad "connection closed early"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n0\r\nX: " (pad 61)))
                            (HttpBad "trailers too large"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n0\r\nX: 1\r\nX: " (string-append (pad 51) "\r\n\r\n")))
                            (HttpDone (internal.ok200 internal.chunked #x"") #x""))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n0\r\nX: 1\r\nX: " (string-append (pad 52) "\r\n\r\n")))
                            (HttpBad "trailers too large"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n" (string-append (repeat 62 "0") "\r\n\r\nz")))
                            (HttpDone (internal.ok200 internal.chunked #x"") #x"7a"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n" (string-append (repeat 62 "1") "\r\n")))
                            (HttpTooLarge))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n" (string-append (repeat 63 "0") "\r\n\r\n")))
                            (HttpBad "bad chunk size"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n" (repeat 63 "0"))) (HttpBad "connection closed early"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n" (repeat 64 "0"))) (HttpBad "bad chunk size"))
    (Cons (internal.limited pr split 64 (string-append h200 (string-append "Transfer-Encoding: chunked\r\n\r\n1\r\na\r\n" (string-append (repeat 62 "0") "\r\n\r\n")))
                            (HttpDone (internal.ok200 internal.chunked #x"61") #x""))
    (Nil)))))))))))))))))))))))))))

; Test-only: the parser on examples: where the parser waits. Each is true when the input gives what it should.
(def internal.parser-waits (fn (pr split) (let ((big 4611686018427387903) (h200 "HTTP/1.1 200 OK\r\n") (pad (fn (k) (repeat k "a"))))
    ; where it waits
    (Cons (internal.waits pr 9 "HTTP/1.0 200 OK\r\nContent-Length: 5\r\n\r\nhe"
            (HttpNeedMore (HttpParser false 9 65536 #x"" (internal.Body (HttpResponse 200 "OK" (internal.cl "5") #x"") (internal.Sized 3) (Cons (Pair 0 #x"6865") (Nil)) 0))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nX: 1"
            (HttpNeedMore (HttpParser false 9 65536 #x"583a2031" (internal.Head 4 17 (Cons (string->bytes "HTTP/1.1 200 OK") (Nil)) 0))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nX: 1\r\n"
            (HttpNeedMore (HttpParser false 9 65536 #x"" (internal.Head 0 23 (Cons #x"583a2031" (Cons (string->bytes "HTTP/1.1 200 OK") (Nil))) 0))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhe"
            (HttpNeedMore (HttpParser false 9 65536 #x"" (internal.Body (internal.ok200 (internal.cl "5") #x"") (internal.Sized 3) (Cons (Pair 0 #x"6865") (Nil)) 0))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\n\r\nabc"
            (HttpNeedMore (HttpParser false 9 65536 #x"" (internal.Body (internal.ok200 (Nil) #x"") (internal.UntilClose) (Cons (Pair 0 #x"616263") (Nil)) 3))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5"
            (HttpNeedMore (HttpParser false 9 65536 #x"35" (internal.Body (internal.ok200 internal.chunked #x"") (internal.ChunkLine 1) (Nil) 0))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhe"
            (HttpNeedMore (HttpParser false 9 65536 #x"" (internal.Body (internal.ok200 internal.chunked #x"") (internal.ChunkData 3) (Cons (Pair 0 #x"6865") (Nil)) 2))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhe"
            (HttpNeedMore (HttpParser false 9 65536 #x"" (internal.Body (internal.ok200 internal.chunked #x"") (internal.ChunkEnd) (Cons (Pair 0 #x"6865") (Nil)) 2))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhe\r"
            (HttpNeedMore (HttpParser false 9 65536 #x"0d" (internal.Body (internal.ok200 internal.chunked #x"") (internal.ChunkEnd) (Cons (Pair 0 #x"6865") (Nil)) 2))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX: 1\r\nY"
            (HttpNeedMore (HttpParser false 9 65536 #x"59" (internal.Body (internal.ok200 internal.chunked #x"") (internal.Trailer 1 6) (Nil) 0))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n0\r\nX: 1\r\nY"
            (HttpNeedMore (HttpParser false 9 65536 #x"59" (internal.Body (internal.ok200 internal.chunked #x"") (internal.Trailer 1 6) (Cons (Pair 0 #x"61") (Nil)) 1))))
    (Cons (internal.waits pr 9 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n1\r\nb"
            (HttpNeedMore (HttpParser false 9 65536 #x"" (internal.Body (internal.ok200 internal.chunked #x"") (internal.ChunkEnd) (Cons (Pair 1 #x"6162") (Nil)) 2))))
    (Cons (eq (internal.feed-open pr (response-parser "GET" 9) (Cons (string->bytes "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\na") (Cons #x"62" (Nil))))
              (HttpNeedMore (HttpParser false 9 65536 #x"" (internal.Body (internal.ok200 (internal.cl "3") #x"") (internal.Sized 1) (Cons (Pair 1 #x"6162") (Nil)) 0))))
    (Cons (eq (pr #x"" (HttpParser false 9 65536 #x"" (internal.Body (internal.ok200 (Nil) #x"") (internal.UntilClose) (Nil) 0)))
              (HttpDone (internal.ok200 (Nil) #x"") #x""))
    (Nil))))))))))))))))))

; The examples fed whole (the laws; the spec feeds them in pieces too, one group per property).
(def internal.parser-examples (fn (pr) (all (fn (x) x) (append (internal.parser-status pr false) (append (internal.parser-framing pr false)
  (append (internal.parser-chunked pr false) (append (internal.parser-limits pr false) (internal.parser-waits pr false))))))))

; The parser's laws, under which the gate mutates its helpers (LAW_TARGETS): the examples, fed
; whole, and generated responses parsed back.
(law internal.parser-examples-hold (fn () (internal.parser-examples parse-response)))
(law internal.parser-agrees (fn (n reason hs body extra cuts lf)
  (internal.parses-back parse-response n reason hs body extra cuts lf)))

; ---------------------------------------------------------------- the client

; extra-ca (PEM certificates https trusts besides the OS store), max-redirects, max-body,
; pool-per-host, and the idle connections by origin (newest first), behind a mutex so tasks can
; share the client. A connection is taken out of the mutex and put back under it, and used
; outside it: with-mutex's callback may not wait.
(data Client (HttpClient (Option Bytes) Int Int Int (Mutex (List (Pair String Stream)))))

; The pool's size (the client's mutex, read and put back unchanged).
(def internal.idle-count (fn (cl) (match cl ((HttpClient _ _ _ _ m) (with-mutex (fn (xs) (Pair xs (length xs))) m)))))

(spec client-with : (-> (Option Bytes) Int Int Int (! [async] Client))
  (prop fields (fn (ca r b n) (match (client-with ca r b n) ((HttpClient ca2 r2 b2 n2 m)
    (if (eq (Pair ca (Pair r (Pair b n))) (Pair ca2 (Pair r2 (Pair b2 n2)))) (eq (internal.idle-count (HttpClient ca2 r2 b2 n2 m)) 0) false)))))
  (prop examples (fn () (match (client-with (Some #x"2d") 1 2 3) ((HttpClient e a b c _) (eq (Pair e (Pair a (Pair b c))) (Pair (Some #x"2d") (Pair 1 (Pair 2 3)))))))))
(def client-with : (-> (Option Bytes) Int Int Int (! [async] Client)) (fn (extra-ca redirects body per-host) (HttpClient extra-ca redirects body per-host (mutex (Nil)))))

(spec client-new : (-> Unit (! [async] Client))
  (prop defaults (fn () (let ((cl (client-new unit)))
    (match cl ((HttpClient ca r b n _) (if (eq (Pair ca (Pair r (Pair b n))) (Pair (None) (Pair 5 (Pair 16777216 4)))) (eq (internal.idle-count cl) 0) false)))))))
(def client-new : (-> Unit (! [async] Client)) (fn (u) (client-with (None) 5 16777216 4)))

(spec internal.take-idle : (forall (c) (-> (List (Pair String c)) String (! [] (Pair (List (Pair String c)) (Option c)))))
  (prop absent (fn (xs) (let ((ys (map (fn (p) (match p ((Pair k v) (Pair (string-append "x" k) v)))) xs)))
    (eq (internal.take-idle ys "y") (Pair ys (None))))))
  (prop first (fn (xs k v zs) (let ((ys (filter (fn (p) (match p ((Pair j _) (not (eq j k))))) xs)))
    (eq (internal.take-idle (append ys (Cons (Pair k v) zs)) k) (Pair (append ys zs) (Some v))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair xs k) r) (eq (internal.take-idle xs k) r))))
    (Cons (Pair (Pair (Nil) "a") (Pair (Nil) (None)))
    (Cons (Pair (Pair (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Cons (Pair "a" 3) (Nil)))) "a") (Pair (Cons (Pair "b" 2) (Cons (Pair "a" 3) (Nil))) (Some 1)))
    (Cons (Pair (Pair (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Cons (Pair "a" 3) (Nil)))) "b") (Pair (Cons (Pair "a" 1) (Cons (Pair "a" 3) (Nil))) (Some 2)))
    (Cons (Pair (Pair (Cons (Pair "a" 1) (Nil)) "b") (Pair (Cons (Pair "a" 1) (Nil)) (None)))
    (Nil)))))))))
; The newest idle connection for key k, taken out of xs: (Pair xs-without-it (Some c)), or
; (Pair xs None) when there is none.
; Annotated with its spec's type: inferred, the key's type would be free too.
(def internal.take-idle : (forall (c) (-> (List (Pair String c)) String (! [] (Pair (List (Pair String c)) (Option c)))))
  (fn (xs k) (match xs
  ((Nil) (Pair xs (None)))
  ((Cons (Pair j c) r) (if (eq j k) (Pair r (Some c))
    (match (internal.take-idle r k) ((Pair r2 got) (Pair (Cons (Pair j c) r2) got))))))))

(spec internal.put-idle : (forall (c) (-> (List (Pair String c)) String c Int (! [] (Pair (List (Pair String c)) (Option c)))))
  (prop model (fn (xs k v n) (let ((m (internal.below n 4)) (have (length (filter (fn (p) (match p ((Pair j _) (eq j k)))) xs))))
    (eq (internal.put-idle xs k v m) (if (< have m) (Pair (Cons (Pair k v) xs) (None)) (Pair xs (Some v)))))))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair xs n) r) (eq (internal.put-idle xs "a" 9 n) r))))
    (Cons (Pair (Pair (Nil) 1) (Pair (Cons (Pair "a" 9) (Nil)) (None)))
    (Cons (Pair (Pair (Nil) 0) (Pair (Nil) (Some 9)))
    (Cons (Pair (Pair (Nil) -1) (Pair (Nil) (Some 9)))
    (Cons (Pair (Pair (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Nil))) 1) (Pair (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Nil))) (Some 9)))
    (Cons (Pair (Pair (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Nil))) 2) (Pair (Cons (Pair "a" 9) (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Nil)))) (None)))
    (Cons (Pair (Pair (Cons (Pair "b" 1) (Cons (Pair "b" 2) (Nil))) 1) (Pair (Cons (Pair "a" 9) (Cons (Pair "b" 1) (Cons (Pair "b" 2) (Nil)))) (None)))
    (Nil)))))))))))
; xs with c added for key k when fewer than n are idle for k: (Pair xs2 None); else (Pair xs
; (Some c)), c for the caller to close (outside the mutex).
; Annotated with its spec's type, as take-idle is.
(def internal.put-idle : (forall (c) (-> (List (Pair String c)) String c Int (! [] (Pair (List (Pair String c)) (Option c)))))
  (fn (xs k c n)
  (if (< (length (filter (fn (p) (match p ((Pair j _) (eq j k)))) xs)) n)
      (Pair (Cons (Pair k c) xs) (None))
      (Pair xs (Some c)))))

(spec internal.connection-has : (-> (List (Pair String String)) String (! [exn] Bool))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair hs t) r) (eq (internal.connection-has hs t) r))))
    (Cons (Pair (Pair (Nil) "close") false)
    (Cons (Pair (Pair (Cons (Pair "Connection" "close") (Nil)) "close") true)
    (Cons (Pair (Pair (Cons (Pair "connection" "keep-alive, CLOSE") (Nil)) "close") true)
    (Cons (Pair (Pair (Cons (Pair "connection" "keep-alive, CLOSE") (Nil)) "keep-alive") true)
    (Cons (Pair (Pair (Cons (Pair "Connection" "Keep-Alive") (Nil)) "keep-alive") true)
    (Cons (Pair (Pair (Cons (Pair "Connection" "closed") (Nil)) "close") false)
    (Cons (Pair (Pair (Cons (Pair "X" "close") (Nil)) "close") false)
    (Cons (Pair (Pair (Cons (Pair "Connection" "upgrade") (Cons (Pair "CONNECTION" " close ") (Nil))) "close") true)
    (Nil)))))))))))))
; Whether some Connection field of hs (comma-separated, in any header named Connection) is the
; token t (lower case; fields compare lowered).
(def internal.connection-has (fn (hs t) (any (fn (f) (eq (internal.lower f) t)) (internal.fields hs "connection"))))

(spec internal.reusable : (-> Bool Response Bytes (! [exn] Bool))
  (prop examples (fn () (all (fn (p) (match p ((Pair (Pair old (Pair code (Pair hs rest))) r) (eq (internal.reusable old (HttpResponse code "R" hs #x"") rest) r))))
    (Cons (Pair (Pair false (Pair 200 (Pair (Nil) #x""))) true)
    (Cons (Pair (Pair false (Pair 200 (Pair (internal.cl "0") #x""))) true)
    (Cons (Pair (Pair false (Pair 404 (Pair internal.chunked #x""))) true)
    (Cons (Pair (Pair false (Pair 200 (Pair (Nil) #x"00"))) false)
    (Cons (Pair (Pair false (Pair 200 (Pair (Cons (Pair "Connection" "close") (Nil)) #x""))) false)
    (Cons (Pair (Pair false (Pair 200 (Pair (Cons (Pair "connection" "keep-alive, CLOSE") (Nil)) #x""))) false)
    (Cons (Pair (Pair false (Pair 200 (Pair (Cons (Pair "Connection" "keep-alive") (Nil)) #x""))) true)
    (Cons (Pair (Pair false (Pair 200 (Pair (Cons (Pair "Connection" "closed") (Nil)) #x""))) true)
    (Cons (Pair (Pair false (Pair 200 (Pair (Cons (Pair "X" "close") (Nil)) #x""))) true)
    (Cons (Pair (Pair false (Pair 200 (Pair (append internal.chunked (internal.cl "5")) #x""))) false)
    (Cons (Pair (Pair false (Pair 200 (Pair (Cons (Pair "content-length" "5") (Cons (Pair "transfer-encoding" "chunked") (Nil))) #x""))) false)
    (Cons (Pair (Pair false (Pair 101 (Pair (Nil) #x""))) false)
    (Cons (Pair (Pair false (Pair 102 (Pair (Nil) #x""))) true)
    (Cons (Pair (Pair false (Pair 301 (Pair (internal.cl "0") #x""))) true)
    ; HTTP/1.0: only with Connection: keep-alive, and close still wins.
    (Cons (Pair (Pair true (Pair 200 (Pair (internal.cl "0") #x""))) false)
    (Cons (Pair (Pair true (Pair 200 (Pair (Cons (Pair "Connection" "Keep-Alive") (internal.cl "0")) #x""))) true)
    (Cons (Pair (Pair true (Pair 200 (Pair (Cons (Pair "Connection" "keep-alive, close") (Nil)) #x""))) false)
    (Cons (Pair (Pair true (Pair 200 (Pair (Cons (Pair "Connection" "keep-alive") (Nil)) #x"00"))) false)
    (Cons (Pair (Pair true (Pair 200 (Pair (Cons (Pair "Keep-Alive" "timeout=5") (Nil)) #x""))) false)
    (Nil))))))))))))))))))))))))
; Whether the connection a response came on may be used again (it was read to its end, and
; the response did not end on EOF; the shell checks that): nothing came after the response, it
; is not a 101 (the connection switched protocols), it has no Connection: close, it does not
; carry both a Transfer-Encoding and a Content-Length (a framing two parsers may read
; differently: request smuggling), and, for an HTTP/1.0 response (old), it has Connection:
; keep-alive (HTTP/1.0 closes by default).
(def internal.reusable (fn (old r rest) (match r ((HttpResponse code _ hs _)
  (if (> (bytes-length rest) 0) false
    (if (eq code 101) false
      (if (internal.connection-has hs "close") false
        (if (if old (not (internal.connection-has hs "keep-alive")) false) false
          (not (if (is-some (header-get "transfer-encoding" hs)) (is-some (header-get "content-length" hs)) false))))))))))

; hs without the headers whose names, lowered, are in ns.
(def internal.without (fn (ns hs) (filter (fn (p) (match p ((Pair k _) (let ((l (internal.lower k))) (not (any (fn (n) (eq n l)) ns)))))) hs)))

(spec internal.redirect : (-> Int Request (List (Pair String String)) (! [exn] (Option (Result Request HttpError))))
  (prop not-a-redirect (fn (n) (let ((code (internal.below n 1000)))
    (if (any (fn (k) (eq k code)) (Cons 301 (Cons 302 (Cons 303 (Cons 307 (Cons 308 (Nil)))))))
        true
        (eq (internal.redirect code (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Nil) #x"") (Cons (Pair "Location" "/x") (Nil))) (None))))))
  (prop examples (fn () (internal.redirect-examples internal.redirect))))
; The request a redirect response asks for: None when code is not 301, 302, 303, 307 or 308,
; or there is no Location; (Some (Err e)) when the Location does not resolve against the
; request's url (url-resolve's error: UnsupportedScheme for "scheme://" with a scheme other
; than http and https, else BadUrl), or (Some (Err (InsecureRedirect))) when it leads from https to http;
; else (Some (Ok next)). As Fetch and curl do (plan A28): a 303 turns every method but HEAD
; into a GET, and a 301 or 302 turns a POST into a GET; such a GET has no body and none of the
; Content-Length, Content-Type and Transfer-Encoding headers. Every other method, and every
; method on a 307 or 308, keeps its method, headers and body. A Host header given with the
; request is dropped either way, so print-request writes the new url's; a redirect to another
; origin (internal.origin differs: another scheme, host or port, so http to https on the same
; host and port counts, and a host spelled in another case counts as another) also drops
; Authorization, Proxy-Authorization and Cookie (plan A27).
(def internal.redirect (fn (code req hs)
  (if (any (fn (k) (eq k code)) (Cons 301 (Cons 302 (Cons 303 (Cons 307 (Cons 308 (Nil)))))))
    (match (header-get "location" hs)
      ((None) (None))
      ((Some loc) (match req ((HttpRequest m u rhs body) (Some (match (url-resolve u loc)
        ((Err e) (Err e))
        ((Ok next) (if (if (eq (internal.scheme u) "https") (eq (internal.scheme next) "http") false) (Err (InsecureRedirect))
          (let ((to-get (if (eq code 303) (not (eq m "HEAD"))
                          (if (if (eq code 301) true (eq code 302)) (eq m "POST") false)))
                (creds (if (eq (internal.origin u) (internal.origin next)) (Nil)
                         (Cons "authorization" (Cons "proxy-authorization" (Cons "cookie" (Nil)))))))
            (let ((kept (internal.without (Cons "host" creds) rhs)))
              (if to-get
                  (Ok (HttpRequest "GET" next (internal.without (Cons "content-length" (Cons "content-type" (Cons "transfer-encoding" (Nil)))) kept) #x""))
                  (Ok (HttpRequest m next kept body)))))))))))))
    (None))))

; redirect's examples: every status of the table, with and without a Location, each method
; rule (A28), credentials across origins (A27), and each pair of schemes.
(def internal.redirect-examples (fn (redirect)
  (let ((u (HttpUrl "h" 80 "/a/b" "q")) (su (HttpsUrl "h" 443 "/a/b" "q"))
        (hs (Cons (Pair "Host" "h") (Cons (Pair "Content-Type" "text/plain") (Cons (Pair "X" "1") (Cons (Pair "content-length" "2") (Cons (Pair "Transfer-Encoding" "chunked") (Nil)))))))
        (auth (Cons (Pair "Authorization" "Basic x") (Cons (Pair "X" "1") (Cons (Pair "PROXY-Authorization" "p") (Cons (Pair "cookie" "c=1") (Nil))))))
        (loc (fn (l) (Cons (Pair "Server" "s") (Cons (Pair "location" l) (Nil))))))
    (let ((post (HttpRequest "POST" u hs #x"6869"))
          (got (fn (code req l) (redirect code req (loc l))))
          (kept (fn (m path) (Some (Ok (HttpRequest m (HttpUrl "h" 80 path "") (internal.without (Cons "host" (Nil)) hs) #x"6869")))))
          (as-get (fn (m path) (Some (Ok (HttpRequest m (HttpUrl "h" 80 path "") (Cons (Pair "X" "1") (Nil)) #x""))))))
      (all (fn (x) x)
        (Cons (eq (got 301 post "/x") (as-get "GET" "/x"))
        (Cons (eq (got 302 post "/x") (as-get "GET" "/x"))
        (Cons (eq (got 303 post "/x") (as-get "GET" "/x"))
        (Cons (eq (got 303 (HttpRequest "HEAD" u hs #x"") "/x") (Some (Ok (HttpRequest "HEAD" (HttpUrl "h" 80 "/x" "") (internal.without (Cons "host" (Nil)) hs) #x""))))
        (Cons (eq (got 303 (HttpRequest "PUT" u hs #x"6869") "c") (as-get "GET" "/a/c"))
        (Cons (eq (got 303 (HttpRequest "DELETE" u hs #x"6869") "/x") (as-get "GET" "/x"))
        (Cons (eq (got 303 (HttpRequest "GET" u hs #x"6869") "/x") (as-get "GET" "/x"))
        (Cons (eq (got 301 (HttpRequest "PUT" u hs #x"6869") "/x") (kept "PUT" "/x"))
        (Cons (eq (got 302 (HttpRequest "PUT" u hs #x"6869") "/x") (kept "PUT" "/x"))
        (Cons (eq (got 301 (HttpRequest "DELETE" u hs #x"6869") "/x") (kept "DELETE" "/x"))
        (Cons (eq (got 302 (HttpRequest "post" u hs #x"6869") "/x") (kept "post" "/x"))
        (Cons (eq (got 301 (HttpRequest "HEAD" u hs #x"6869") "/x") (kept "HEAD" "/x"))
        (Cons (eq (got 307 post "/x") (kept "POST" "/x"))
        (Cons (eq (got 308 post "http://o:81/y?z") (Some (Ok (HttpRequest "POST" (HttpUrl "o" 81 "/y" "z") (internal.without (Cons "host" (Nil)) hs) #x"6869"))))
        (Cons (eq (got 308 (HttpRequest "PUT" u (Nil) #x"") "../c") (Some (Ok (HttpRequest "PUT" (HttpUrl "h" 80 "/c" "") (Nil) #x""))))
        (Cons (eq (got 301 (HttpRequest "GET" u (Nil) #x"") "") (Some (Ok (HttpRequest "GET" u (Nil) #x""))))
        ; credentials: kept on the same host and port, dropped on another host or port
        (Cons (eq (got 307 (HttpRequest "GET" u auth #x"") "/x") (Some (Ok (HttpRequest "GET" (HttpUrl "h" 80 "/x" "") auth #x""))))
        (Cons (eq (got 303 (HttpRequest "POST" u auth #x"") "http://h:80/x") (Some (Ok (HttpRequest "GET" (HttpUrl "h" 80 "/x" "") auth #x""))))
        (Cons (eq (got 307 (HttpRequest "GET" u auth #x"") "http://h:81/x") (Some (Ok (HttpRequest "GET" (HttpUrl "h" 81 "/x" "") (Cons (Pair "X" "1") (Nil)) #x""))))
        (Cons (eq (got 302 (HttpRequest "GET" u auth #x"") "//o/x") (Some (Ok (HttpRequest "GET" (HttpUrl "o" 80 "/x" "") (Cons (Pair "X" "1") (Nil)) #x""))))
        (Cons (eq (got 303 (HttpRequest "POST" u (append auth hs) #x"6869") "http://o/x") (Some (Ok (HttpRequest "GET" (HttpUrl "o" 80 "/x" "") (Cons (Pair "X" "1") (Cons (Pair "X" "1") (Nil))) #x""))))
        (Cons (eq (got 302 post "ftp://h/") (Some (Err (UnsupportedScheme))))
        (Cons (eq (got 307 post "ftp:/h/") (Some (Err (BadUrl))))
        (Cons (eq (got 307 post "http:h") (Some (Err (BadUrl))))
        ; schemes: http to https is followed (another origin, even on the same host and port, so
        ; credentials go); https to https keeps them on the same origin; https to http is refused
        (Cons (eq (got 307 (HttpRequest "GET" u auth #x"") "https://h:80/x") (Some (Ok (HttpRequest "GET" (HttpsUrl "h" 80 "/x" "") (Cons (Pair "X" "1") (Nil)) #x""))))
        (Cons (eq (got 303 post "https://h/x") (Some (Ok (HttpRequest "GET" (HttpsUrl "h" 443 "/x" "") (Cons (Pair "X" "1") (Nil)) #x""))))
        (Cons (eq (got 307 (HttpRequest "GET" su auth #x"") "/x") (Some (Ok (HttpRequest "GET" (HttpsUrl "h" 443 "/x" "") auth #x""))))
        (Cons (eq (got 302 (HttpRequest "GET" su auth #x"") "https://h:443/x") (Some (Ok (HttpRequest "GET" (HttpsUrl "h" 443 "/x" "") auth #x""))))
        (Cons (eq (got 302 (HttpRequest "GET" su auth #x"") "//h/y") (Some (Ok (HttpRequest "GET" (HttpsUrl "h" 443 "/y" "") auth #x""))))
        (Cons (eq (got 308 (HttpRequest "PUT" su auth #x"6869") "https://h:8443/x") (Some (Ok (HttpRequest "PUT" (HttpsUrl "h" 8443 "/x" "") (Cons (Pair "X" "1") (Nil)) #x"6869"))))
        (Cons (eq (got 301 (HttpRequest "GET" su auth #x"") "http://h/x") (Some (Err (InsecureRedirect))))
        (Cons (eq (got 303 (HttpRequest "POST" su hs #x"6869") "http://h:443/x") (Some (Err (InsecureRedirect))))
        (Cons (eq (got 307 (HttpRequest "GET" su (Nil) #x"") "HTTP://o/") (Some (Err (InsecureRedirect))))
        (Cons (eq (got 302 (HttpRequest "GET" su (Nil) #x"") "ftp://o/") (Some (Err (UnsupportedScheme))))
        (Cons (eq (got 308 post "/a b") (Some (Err (BadUrl))))
        (Cons (all (fn (c) (eq (redirect c post (loc "/x")) (None))) (Cons 200 (Cons 300 (Cons 304 (Cons 305 (Cons 306 (Cons 309 (Cons 201 (Cons 404 (Cons 3010 (Nil)))))))))))
        (Cons (all (fn (c) (eq (redirect c post (Cons (Pair "X" "/x") (Nil))) (None))) (Cons 301 (Cons 302 (Cons 303 (Cons 307 (Cons 308 (Nil)))))))
        (Nil)))))))))))))))))))))))))))))))))))))))))))

; Reads from s into parser p until it stops: (Ok (Pair response keep)), keep when the
; connection may be pooled again; (Err (Pair e stale)), stale when no byte of a response
; arrived (a stale pooled connection may be why, so a retry may help). seen: the first (at
; most 8) bytes of the response so far, so a byte has arrived when seen is not empty. EOF
; before any byte is (Net (Reset)): the peer hung up without answering.
; At HttpDone seen holds 8 bytes: the parser only finishes after a status line, which starts
; "HTTP/1.x" (12 bytes or more), so byte 7 is the x of the first status line, and 48 is "0":
; an HTTP/1.0 server. (After skipped 1xx responses it is the first one's version: the same
; server, on the same connection.)
(def internal.receive (fn (s p seen) (match (stream-read 4096 s)
  ((Err e) (Err (Pair (Net e) (eq (bytes-length seen) 0))))
  ((Ok b) (let ((eof (eq (bytes-length b) 0)) (s2 (if (< (bytes-length seen) 8) (let ((x (bytes-append seen b))) (bytes-slice 0 (min 8 (bytes-length x)) x)) seen)))
    (if (if eof (eq (bytes-length seen) 0) false) (Err (Pair (Net (Reset)) true))
      (match (parse-response b p)
        ((HttpNeedMore q) (internal.receive s q s2))
        ((HttpDone r rest) (Ok (Pair r (if eof false (internal.reusable (eq (bytes-get 7 s2) 48) r rest)))))
        ((HttpBad m) (Err (Pair (BadResponse m) false)))
        ((HttpTooLarge) (Err (Pair (TooLarge) false))))))))))

; Sends req on s and reads the response (the parser bounded by max-body mx). A request that
; asked for Connection: close does not leave its connection to the pool.
(def internal.exchange (fn (s req mx) (match req ((HttpRequest m _ hs _)
  (match (stream-write (print-request req) s)
    ((Err e) (Err (Pair (Net e) true)))
    ((Ok _) (match (internal.receive s (response-parser m mx) #x"")
      ((Ok (Pair r keep)) (Ok (Pair r (if keep (not (internal.connection-has hs "close")) false))))
      ((Err x) (Err x)))))))))

; s back in cl's pool for key k when keep and there is room, else closed.
(def internal.release (fn (cl k s keep) (match cl ((HttpClient _ _ _ n m)
  (if keep
    (match (with-mutex (fn (xs) (internal.put-idle xs k s n)) m)
      ((Some x) (stream-close x))
      ((None) unit))
    (stream-close s))))))

; The exchange on s, then s released: the response, or the error with the stale flag.
(def internal.on (fn (cl k s req) (match cl ((HttpClient _ _ mx _ _)
  (match (internal.exchange s req mx)
    ((Ok (Pair r keep)) (let ((u (internal.release cl k s keep))) (Ok r)))
    ((Err x) (let ((u (stream-close s))) (Err x))))))))

; A new Stream to u's host and port: plain for http; for https, TLS with the host as the
; server name, trusting the OS store and the client's extra-ca. A TlsError e is (Tls e), but
; (TlsNet e) is (Net e), so a socket failure reads the same for both schemes.
(def internal.dial (fn (cl u) (match cl ((HttpClient ca _ _ _ _) (internal.parts u (fn (s h p _ _)
  (match (tcp-connect h p)
    ((Err e) (Err (Net e)))
    ((Ok c) (match s
      ((internal.Https) (match (tls-connect h ca c)
        ((Ok t) (Ok (NetTls t)))
        ((Err (TlsNet e)) (Err (Net e)))
        ((Err e) (Err (Tls e)))))
      ((internal.Http) (Ok (NetPlain c))))))))))))

; The exchange on a new connection.
(def internal.fresh (fn (cl k req) (match req ((HttpRequest _ u _ _)
  (match (internal.dial cl u)
    ((Err e) (Err e))
    ((Ok s) (match (internal.on cl k s req) ((Ok r) (Ok r)) ((Err (Pair e _)) (Err e)))))))))

; One request, no redirects: on an idle connection when the pool has one for the url, else on
; a new one. A pooled connection that fails before any response byte arrives is retried once
; on a new connection, for GET and HEAD.
(def internal.attempt (fn (cl req) (match cl ((HttpClient _ _ _ _ m) (match req ((HttpRequest meth u _ _)
  (let ((k (internal.origin u)))
    (match (with-mutex (fn (xs) (internal.take-idle xs k)) m)
      ((None) (internal.fresh cl k req))
      ((Some s) (match (internal.on cl k s req)
        ((Ok r) (Ok r))
        ((Err (Pair e stale)) (if (if stale (if (eq meth "GET") true (eq meth "HEAD")) false)
                                  (internal.fresh cl k req)
                                  (Err e)))))))))))))

; req, checked, then the redirects it leads to, n of them followed so far.
(def internal.follow (fn (cl req n) (match (internal.check-request req)
  ((Some why) (Err (BadRequest why)))
  ((None) (match (internal.attempt cl req)
    ((Err e) (Err e))
    ((Ok r) (match r ((HttpResponse code _ hs _) (match (internal.redirect code req hs)
      ((None) (Ok r))
      ((Some (Err e)) (Err e))
      ((Some (Ok next)) (match cl ((HttpClient _ most _ _ _)
        (if (>= n most) (Err (TooManyRedirects)) (internal.follow cl next (+ n 1)))))))))))))))

(def request : (-> Request Client (! [io exn div async] (Result Response HttpError))) (fn (req cl) (internal.follow cl req 0)))

(def get : (-> String Client (! [io exn div async] (Result Response HttpError))) (fn (s cl) (match (url-parse s)
  ((Err e) (Err e))
  ((Ok u) (request (HttpRequest "GET" u (Nil) #x"") cl)))))

(def post : (-> String String Bytes Client (! [io exn div async] (Result Response HttpError))) (fn (s ct body cl) (match (url-parse s)
  ((Err e) (Err e))
  ((Ok u) (request (HttpRequest "POST" u (Cons (Pair "Content-Type" ct) (Nil)) body) cl)))))
