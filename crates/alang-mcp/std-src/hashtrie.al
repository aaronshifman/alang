; std.hashtrie: persistent hash maps as hash array mapped tries (Bagwell): 32-way branching on
; 5-bit chunks of the key's mixed hash, collision buckets for keys whose whole hash is equal.
; Every operation is pure: a put or remove returns a new trie and the old one is unchanged, and
; they share all but one path. get, put and remove walk at most 13 levels, each a scan of at most
; 32 children. Opaque: eq/compare/hash/show see ht-to-sorted-list, so tries with the same bindings
; are equal however built, and a trie shows as (ht-from-list …). Every recursion is structural,
; so nothing is assumed total. Subject last (S1).
(namespace std.hashtrie)
(use std.list)
(use std.map)

; How keys are hashed and told apart (N5b B13), as in std.hashmap: no internal calls eq or hash on
; a key; the public functions pass internal.keys, the laws keys that collide.
(data (Keys k) (opaque) (KeysOf (-> k (! [] Int)) (-> k (! [] (-> k (! [] Bool))))))
; A leaf: mixed hash, key, value. A bucket: two or more keys with the same mixed hash. A branch:
; (chunk, child) by ascending chunk, the chunk being the masked hash at that level (B19).
(data (TrieNode k v) (opaque)
  (TrieLeaf Int k v)
  (TrieBucket Int (List (Pair k v)))
  (TrieBranch (List (Pair Int (TrieNode k v)))))
; The size and the root.
(data (HashTrie k v) (opaque) (generate-via ht-from-list) (canonical-via ht-to-sorted-list)
  (TrieOf Int (Option (TrieNode k v))))

; ---------------------------------------------------------------- keys

; Multiplying by an odd constant is a bijection on 63 bits; the levels read the product from the
; top (B12). No shifts: they have exn, and the via functions must be pure.
(def internal.golden : Int -3523014627193176565)
; The 13 levels' masks: bits 58-62, 53-57, …, 3-7, then 0-2 (all 63 bits between them).
(def internal.masks : (List Int)
  (Cons -288230376151711744 (Cons 279223176896970752 (Cons 8725724278030336 (Cons 272678883688448
  (Cons 8521215115264 (Cons 266287972352 (Cons 8321499136 (Cons 260046848 (Cons 8126464
  (Cons 253952 (Cons 7936 (Cons 248 (Cons 7 (Nil)))))))))))))))
(def internal.keys : (forall (k) (Keys k)) (KeysOf (fn (x) (hash x)) (fn (a b) (eq a b))))
; x's mixed hash under ks.
(def internal.hash-with : (forall (k) (-> (Keys k) k (! [] Int))) (fn (ks x)
  (match ks ((KeysOf h _) (* (h x) internal.golden)))))
; The test "is this key x?" under ks. Curried, so the internals pass one function, not ks and x.
(def internal.matcher : (forall (k) (-> (Keys k) k (! [] (-> k (! [] Bool))))) (fn (ks x)
  (match ks ((KeysOf _ e) (e x)))))
; h's chunk at the level of ms (the first mask). Branches sit above the last level, so ms is
; never empty there; the whole hash stands in for the chunk of a level past the last.
(def internal.chunk : (-> Int (List Int) (! [] Int)) (fn (h ms)
  (match ms ((Nil) h) ((Cons mk _) (bit-and h mk)))))

; ---------------------------------------------------------------- nodes

; Two nodes whose mixed hashes ha and hb differ, placed below the level of ms: a branch at the
; first level where their chunks differ, under a chain of one-child branches.
(def internal.pair-node : (forall (k v) (-> (List Int) (TrieNode k v) Int (TrieNode k v) Int (! [] (TrieNode k v)))) (fn (ms a ha b hb)
  (match ms
    ((Nil) (TrieBranch (Nil)))   ; unreachable: hashes that differ differ under some mask
    ((Cons _ rest) (let ((ca (internal.chunk ha ms)) (cb (internal.chunk hb ms)))
      (cond
        ((< ca cb) (TrieBranch (Cons (Pair ca a) (Cons (Pair cb b) (Nil)))))
        ((< cb ca) (TrieBranch (Cons (Pair cb b) (Cons (Pair ca a) (Nil)))))
        (else (TrieBranch (Cons (Pair ca (internal.pair-node rest a ha b hb)) (Nil))))))))))
; A branch's canonical form: no child is nothing, and a lone leaf or bucket replaces the branch.
(def internal.collapse : (forall (k v) (-> (List (Pair Int (TrieNode k v))) (! [] (Option (TrieNode k v))))) (fn (cs) (match cs
  ((Nil) (None))
  ((Cons (Pair _ n) r) (match r
    ((Nil) (match n ((TrieBranch _) (Some (TrieBranch cs))) ((TrieLeaf _ _ _) (Some n)) ((TrieBucket _ _) (Some n))))
    ((Cons _ _) (Some (TrieBranch cs))))))))
; The node for the bindings kvs of one mixed hash h: a leaf for one, a bucket for more.
(def internal.bucket-of : (forall (k v) (-> Int (List (Pair k v)) (! [] (TrieNode k v)))) (fn (h kvs) (match kvs
  ((Nil) (TrieBucket h kvs))   ; unreachable: a bucket never empties
  ((Cons (Pair x y) r) (match r ((Nil) (TrieLeaf h x y)) ((Cons _ _) (TrieBucket h kvs)))))))
; A (chunk, child) pair with child n.
(def internal.set-child : (forall (k v) (-> (Pair Int (TrieNode k v)) (TrieNode k v) (! [] (Pair Int (TrieNode k v))))) (fn (p n)
  (match p ((Pair c _) (Pair c n)))))

; ---------------------------------------------------------------- get

; The value of the key hit matches (mixed hash h) below node at the level of ms.
(def internal.get : (forall (k v) (-> (-> k (! [] Bool)) Int (List Int) (TrieNode k v) (! [] (Option v)))) (fn (hit h ms node) (match node
  ((TrieLeaf _ k2 y) (if (hit k2) (Some y) (None)))
  ((TrieBucket _ kvs) (internal.lookup hit kvs))
  ((TrieBranch cs) (internal.get-in hit h (drop 1 ms) (internal.chunk h ms) cs)))))
; The same in chunk c's child of cs, if any.
(def internal.get-in : (forall (k v) (-> (-> k (! [] Bool)) Int (List Int) Int (List (Pair Int (TrieNode k v))) (! [] (Option v)))) (fn (hit h ms c cs) (match cs
  ((Nil) (None))
  ((Cons (Pair j n) r) (if (eq j c) (internal.get hit h ms n) (internal.get-in hit h ms c r))))))
; The value of the key hit matches in a bucket.
(def internal.lookup : (forall (k v) (-> (-> k (! [] Bool)) (List (Pair k v)) (! [] (Option v)))) (fn (hit kvs) (match kvs
  ((Nil) (None))
  ((Cons (Pair k2 y) r) (if (hit k2) (Some y) (internal.lookup hit r))))))

; ---------------------------------------------------------------- put

; node with x -> y (x matched by hit, mixed hash h) at the level of ms, and whether x is new.
(def internal.put : (forall (k v) (-> (-> k (! [] Bool)) Int k v (List Int) (TrieNode k v) (! [] (Pair (TrieNode k v) Bool)))) (fn (hit h x y ms node) (match node
  ((TrieLeaf h2 _ _) (if (eq h h2)
    (internal.put-here hit x y node)
    (Pair (internal.pair-node ms node h2 (TrieLeaf h x y) h) true)))
  ((TrieBucket h2 _) (if (eq h h2)
    (internal.put-here hit x y node)
    (Pair (internal.pair-node ms node h2 (TrieLeaf h x y) h) true)))
  ((TrieBranch cs) (match (internal.put-in hit h x y (drop 1 ms) (internal.chunk h ms) cs)
    ((Pair cs2 new) (Pair (TrieBranch cs2) new)))))))
; A leaf or bucket of x's mixed hash with x -> y, and whether x is new: a bound key keeps its
; stored key and takes the new value; a new key joins the bucket (a leaf becomes one).
(def internal.put-here : (forall (k v) (-> (-> k (! [] Bool)) k v (TrieNode k v) (! [] (Pair (TrieNode k v) Bool)))) (fn (hit x y node) (match node
  ((TrieLeaf h k2 y2) (if (hit k2)
    (Pair (TrieLeaf h k2 y) false)
    (Pair (TrieBucket h (Cons (Pair k2 y2) (Cons (Pair x y) (Nil)))) true)))
  ((TrieBucket h kvs) (match (internal.bucket-put hit x y kvs) ((Pair kvs2 new) (Pair (TrieBucket h kvs2) new))))
  ((TrieBranch _) (Pair node false)))))   ; unreachable: put calls it on leaves and buckets only
; The same in chunk c's child of cs (a new leaf when there is none), chunks kept ascending.
(def internal.put-in : (forall (k v) (-> (-> k (! [] Bool)) Int k v (List Int) Int (List (Pair Int (TrieNode k v))) (! [] (Pair (List (Pair Int (TrieNode k v))) Bool)))) (fn (hit h x y ms c cs) (match cs
  ((Nil) (Pair (Cons (Pair c (TrieLeaf h x y)) cs) true))
  ((Cons p r) (match p ((Pair j n) (cond
    ((< c j) (Pair (Cons (Pair c (TrieLeaf h x y)) cs) true))
    ((< j c) (match (internal.put-in hit h x y ms c r) ((Pair r2 new) (Pair (Cons p r2) new))))
    (else (match (internal.put hit h x y ms n) ((Pair n2 new) (Pair (Cons (internal.set-child p n2) r) new)))))))))))
; A bucket with x -> y: in place if x is bound (keeping the stored key), else at the end.
(def internal.bucket-put : (forall (k v) (-> (-> k (! [] Bool)) k v (List (Pair k v)) (! [] (Pair (List (Pair k v)) Bool)))) (fn (hit x y kvs) (match kvs
  ((Nil) (Pair (Cons (Pair x y) kvs) true))
  ((Cons (Pair k2 y2) r) (if (hit k2)
    (Pair (Cons (Pair k2 y) r) false)
    (match (internal.bucket-put hit x y r) ((Pair r2 new) (Pair (Cons (Pair k2 y2) r2) new))))))))

; ---------------------------------------------------------------- remove

; node without the key hit matches (mixed hash h) at the level of ms: None when the key is not
; there, else (Some r) with r None when nothing is left.
(def internal.remove : (forall (k v) (-> (-> k (! [] Bool)) Int (List Int) (TrieNode k v) (! [] (Option (Option (TrieNode k v)))))) (fn (hit h ms node) (match node
  ((TrieLeaf _ k2 _) (if (hit k2) (Some (None)) (None)))
  ((TrieBucket _ _) (internal.remove-here hit node))
  ((TrieBranch cs) (match (internal.remove-in hit h (drop 1 ms) (internal.chunk h ms) cs)
    ((None) (None))
    ((Some cs2) (Some (internal.collapse cs2))))))))
; A bucket without the key hit matches (None when it is not there); a bucket left with one key
; becomes a leaf.
(def internal.remove-here : (forall (k v) (-> (-> k (! [] Bool)) (TrieNode k v) (! [] (Option (Option (TrieNode k v)))))) (fn (hit node) (match node
  ((TrieBucket h kvs) (match (internal.bucket-remove hit kvs)
    ((None) (None))
    ((Some kvs2) (Some (Some (internal.bucket-of h kvs2))))))
  ((TrieLeaf _ _ _) (None))     ; unreachable: remove calls it on buckets only
  ((TrieBranch _) (None)))))    ; unreachable
; The same in chunk c's child of cs; a child left empty is dropped.
(def internal.remove-in : (forall (k v) (-> (-> k (! [] Bool)) Int (List Int) Int (List (Pair Int (TrieNode k v))) (! [] (Option (List (Pair Int (TrieNode k v))))))) (fn (hit h ms c cs) (match cs
  ((Nil) (None))
  ((Cons p r) (match p ((Pair j n) (if (eq j c)
    (match (internal.remove hit h ms n)
      ((None) (None))
      ((Some (None)) (Some r))
      ((Some (Some n2)) (Some (Cons (internal.set-child p n2) r))))
    (match (internal.remove-in hit h ms c r)
      ((None) (None))
      ((Some r2) (Some (Cons p r2)))))))))))
; A bucket without the key hit matches, or None when it is not there.
(def internal.bucket-remove : (forall (k v) (-> (-> k (! [] Bool)) (List (Pair k v)) (! [] (Option (List (Pair k v)))))) (fn (hit kvs) (match kvs
  ((Nil) (None))
  ((Cons p r) (match p ((Pair k2 _) (if (hit k2)
    (Some r)
    (match (internal.bucket-remove hit r)
      ((None) (None))
      ((Some r2) (Some (Cons p r2)))))))))))

; ---------------------------------------------------------------- walking

; The bindings below node, in trie order, onto acc.
(def internal.walk : (forall (k v) (-> (TrieNode k v) (List (Pair k v)) (! [] (List (Pair k v))))) (fn (node acc) (match node
  ((TrieLeaf _ x y) (Cons (Pair x y) acc))
  ((TrieBucket _ kvs) (append kvs acc))
  ((TrieBranch cs) (internal.walk-in cs acc)))))
(def internal.walk-in : (forall (k v) (-> (List (Pair Int (TrieNode k v))) (List (Pair k v)) (! [] (List (Pair k v))))) (fn (cs acc) (match cs
  ((Nil) acc)
  ((Cons (Pair _ n) r) (internal.walk n (internal.walk-in r acc))))))
; node with f applied to every value.
(def internal.map-node : (forall (k v w e) (-> (-> v (! e w)) (TrieNode k v) (! e (TrieNode k w)))) (fn (f node) (match node
  ((TrieLeaf h x y) (TrieLeaf h x (f y)))
  ((TrieBucket h kvs) (TrieBucket h (map (fn (p) (match p ((Pair x y) (Pair x (f y))))) kvs)))
  ((TrieBranch cs) (TrieBranch (internal.map-in f cs))))))
(def internal.map-in : (forall (k v w e) (-> (-> v (! e w)) (List (Pair Int (TrieNode k v))) (! e (List (Pair Int (TrieNode k w)))))) (fn (f cs) (match cs
  ((Nil) (Nil))
  ((Cons (Pair c n) r) (Cons (Pair c (internal.map-node f n)) (internal.map-in f r))))))

; ---------------------------------------------------------------- tries

; The trie operations with keys ks (the public ones pass internal.keys; the laws their own).
(def internal.trie-get : (forall (k v) (-> (Keys k) k (HashTrie k v) (! [] (Option v)))) (fn (ks x t) (match t
  ((TrieOf _ root) (match root
    ((None) (None))
    ((Some n) (internal.get (internal.matcher ks x) (internal.hash-with ks x) internal.masks n)))))))
(def internal.trie-put : (forall (k v) (-> (Keys k) k v (HashTrie k v) (! [] (HashTrie k v)))) (fn (ks x y t) (match t
  ((TrieOf n root) (let ((h (internal.hash-with ks x)))
    (match root
      ((None) (TrieOf 1 (Some (TrieLeaf h x y))))
      ((Some node) (match (internal.put (internal.matcher ks x) h x y internal.masks node)
        ((Pair node2 new) (TrieOf (if new (+ n 1) n) (Some node2)))))))))))
(def internal.trie-remove : (forall (k v) (-> (Keys k) k (HashTrie k v) (! [] (HashTrie k v)))) (fn (ks x t) (match t
  ((TrieOf n root) (match root
    ((None) t)
    ((Some node) (match (internal.remove (internal.matcher ks x) (internal.hash-with ks x) internal.masks node)
      ((None) t)
      ((Some root2) (TrieOf (- n 1) root2)))))))))

; ---------------------------------------------------------------- operations

; A binding's key (ht-to-sorted-list's sort key).
(def internal.key-of : (forall (k v) (-> (Pair k v) (! [] k))) (fn (p) (match p ((Pair k _) k))))

; The sorted bindings of kvs, later wins: the model of a trie built from kvs.
(def internal.model : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int)))) (fn (kvs) (map-to-list (map-from-list kvs))))
; kvs with keys folded onto -4..4, so generated lists repeat keys.
(def internal.small : (-> (List (Pair Int Int)) (! [exn] (List (Pair Int Int)))) (fn (kvs) (map (fn (p) (match p ((Pair k v) (Pair (% k 5) v)))) kvs)))

(spec ht-empty : (forall (k v) (HashTrie k v))
  (prop empty (fn () (if (eq (ht-size (the (HashTrie Int Int) ht-empty)) 0) (eq (ht-to-list (the (HashTrie Int Int) ht-empty)) (Nil)) false))))
(def ht-empty : (forall (k v) (HashTrie k v)) (TrieOf 0 (None)))

(spec ht-put : (forall (k v) (-> k v (HashTrie k v) (! [] (HashTrie k v))))
  (prop model (fn (kvs k v) (eq (ht-to-sorted-list (ht-put k v (ht-from-list kvs))) (map-to-list (map-put k v (map-from-list kvs))))))
  (prop persistent (fn (kvs k v) (let ((t (ht-from-list kvs)))
    (if (eq (ht-get k (ht-put k v t)) (Some v)) (eq (ht-to-sorted-list t) (internal.model kvs)) false)))))
(def ht-put : (forall (k v) (-> k v (HashTrie k v) (! [] (HashTrie k v)))) (fn (k v t) (internal.trie-put internal.keys k v t)))

(spec ht-get : (forall (k v) (-> k (HashTrie k v) (! [] (Option v))))
  (prop present (fn (as k v bs) (let ((kvs (append as (Cons (Pair k v) bs)))) (eq (ht-get k (ht-from-list kvs)) (map-get k (map-from-list kvs))))))
  (prop small (fn (kvs k) (let ((kvs (internal.small kvs)) (k (% k 5))) (eq (ht-get k (ht-from-list kvs)) (map-get k (map-from-list kvs)))))))
(def ht-get : (forall (k v) (-> k (HashTrie k v) (! [] (Option v)))) (fn (k t) (internal.trie-get internal.keys k t)))

(spec ht-has : (forall (k v) (-> k (HashTrie k v) (! [] Bool)))
  (prop is-get (fn (kvs k) (let ((t (ht-from-list (internal.small kvs))) (j (% k 5))) (eq (ht-has j t) (not (eq (ht-get j t) (None))))))))
(def ht-has : (forall (k v) (-> k (HashTrie k v) (! [] Bool))) (fn (k t) (match (ht-get k t) ((Some _) true) ((None) false))))

(spec ht-remove : (forall (k v) (-> k (HashTrie k v) (! [] (HashTrie k v))))
  (prop model (fn (kvs k) (let ((kvs (internal.small kvs)) (k (% k 5)))
    (eq (ht-to-sorted-list (ht-remove k (ht-from-list kvs))) (map-to-list (map-remove k (map-from-list kvs)))))))
  (prop persistent (fn (kvs k) (let ((t (ht-from-list (internal.small kvs))))
    (if (eq (ht-get (% k 5) (ht-remove (% k 5) t)) (None)) (eq (ht-to-sorted-list t) (internal.model (internal.small kvs))) false))))
  ; removing every key, in the order given, leaves the empty trie.
  (prop to-empty (fn (kvs) (eq (internal.root (fold (fn (t p) (ht-remove (internal.key-of p) t)) (ht-from-list kvs) kvs)) (None)))))
(def ht-remove : (forall (k v) (-> k (HashTrie k v) (! [] (HashTrie k v)))) (fn (k t) (internal.trie-remove internal.keys k t)))

(spec ht-size : (forall (k v) (-> (HashTrie k v) (! [] Int)))
  (prop model (fn (kvs) (eq (ht-size (ht-from-list kvs)) (length (internal.model kvs))))))
(def ht-size : (forall (k v) (-> (HashTrie k v) (! [] Int))) (fn (t) (match t ((TrieOf n _) n))))

(spec ht-to-list : (forall (k v) (-> (HashTrie k v) (! [] (List (Pair k v)))))
  (prop model (fn (kvs) (eq (sort (ht-to-list (ht-from-list kvs))) (internal.model kvs))))
  (prop trie-order (fn (kvs) (internal.in-trie-order internal.keys (ht-to-list (ht-from-list kvs))))))
(def ht-to-list : (forall (k v) (-> (HashTrie k v) (! [] (List (Pair k v))))) (fn (t) (match t
  ((TrieOf _ root) (match root ((None) (Nil)) ((Some n) (internal.walk n (Nil))))))))

(spec ht-to-sorted-list : (forall (k v) (-> (HashTrie k v) (! [] (List (Pair k v)))))
  (prop model (fn (kvs) (eq (ht-to-sorted-list (ht-from-list kvs)) (internal.model kvs)))))
(def ht-to-sorted-list : (forall (k v) (-> (HashTrie k v) (! [] (List (Pair k v))))) (fn (t)
  (sort-by internal.key-of (ht-to-list t))))

(spec ht-from-list : (forall (k v) (-> (List (Pair k v)) (! [] (HashTrie k v))))
  (prop later-wins (fn () (eq (ht-to-sorted-list (ht-from-list (Cons (Pair 1 1) (Cons (Pair 2 2) (Cons (Pair 1 3) (Nil))))))
                              (Cons (Pair 1 3) (Cons (Pair 2 2) (Nil))))))
  (prop model (fn (kvs) (eq (ht-to-sorted-list (ht-from-list kvs)) (internal.model kvs)))))
(def ht-from-list : (forall (k v) (-> (List (Pair k v)) (! [] (HashTrie k v)))) (fn (kvs)
  (fold (fn (t p) (match p ((Pair k v) (ht-put k v t)))) ht-empty kvs)))

(spec ht-fold : (forall (k v b e) (-> (-> b k v (! e b)) b (HashTrie k v) (! e b)))
  (prop sum (fn (z kvs) (eq (ht-fold (fn (acc k v) (+ acc (- (* 3 k) v))) z (ht-from-list kvs))
                            (fold (fn (acc p) (match p ((Pair k v) (+ acc (- (* 3 k) v))))) z (internal.model kvs))))))
(def ht-fold : (forall (k v b e) (-> (-> b k v (! e b)) b (HashTrie k v) (! e b))) (fn (f acc t)
  (fold (fn (b p) (match p ((Pair k v) (f b k v)))) acc (ht-to-list t))))

(spec ht-map : (forall (k v w e) (-> (-> v (! e w)) (HashTrie k v) (! e (HashTrie k w))))
  (prop model (fn (kvs) (eq (ht-to-sorted-list (ht-map (fn (v) (- v 1)) (ht-from-list kvs)))
                            (map (fn (p) (match p ((Pair k v) (Pair k (- v 1))))) (internal.model kvs))))))
(def ht-map : (forall (k v w e) (-> (-> v (! e w)) (HashTrie k v) (! e (HashTrie k w)))) (fn (f t) (match t
  ((TrieOf n root) (TrieOf n (match root ((None) (None)) ((Some node) (Some (internal.map-node f node)))))))))

(spec ht-union : (forall (k v) (-> (HashTrie k v) (HashTrie k v) (! [] (HashTrie k v))))
  (prop model (fn (as bs) (eq (ht-to-sorted-list (ht-union (ht-from-list as) (ht-from-list bs))) (internal.model (append as (internal.model bs))))))
  (prop second-wins (fn () (eq (ht-get 1 (ht-union (ht-from-list (Cons (Pair 1 1) (Nil))) (ht-from-list (Cons (Pair 1 2) (Nil))))) (Some 2)))))
(def ht-union : (forall (k v) (-> (HashTrie k v) (HashTrie k v) (! [] (HashTrie k v)))) (fn (a b)
  (fold (fn (t p) (match p ((Pair k v) (ht-put k v t)))) a (ht-to-list b))))

; ---------------------------------------------------------------- laws

; Whether mixed hash h has the chunks path at the levels above it.
(def internal.fits : (-> Int (List Int) (! [] Bool)) (fn (h path)
  (all (fn (b) b) (zip-with (fn (m c) (eq (bit-and h m) c)) internal.masks path))))
; Whether node, below the chunks path, is valid for keys ks: every hash is its key's and sits
; under its chunks, buckets hold two or more keys of one hash, branches sit above the last level
; with chunks strictly ascending, and no branch is empty or holds a lone leaf or bucket. Written
; without the node helpers the operations use (chunk, collapse, …), so a broken helper cannot
; vouch for itself.
(def internal.node-ok : (forall (v) (-> (Keys Int) (List Int) (TrieNode Int v) (! [] Bool))) (fn (ks path node)
  (match node
    ((TrieLeaf h x _) (if (eq h (internal.hash-with ks x)) (internal.fits h path) false))
    ((TrieBucket h kvs) (if (>= (length kvs) 2)
      (if (internal.fits h path) (all (fn (p) (match p ((Pair x _) (eq h (internal.hash-with ks x))))) kvs) false)
      false))
    ((TrieBranch cs) (if (< (length path) 13)
      (match cs
        ((Nil) false)
        ((Cons (Pair _ n) r) (if (match r ((Nil) (match n ((TrieBranch _) true) ((TrieLeaf _ _ _) false) ((TrieBucket _ _) false))) ((Cons _ _) true))
          (internal.nodes-ok ks path (None) cs)
          false)))
      false)))))
; The same for each (chunk, child) of a branch below path, chunks strictly ascending after prev.
(def internal.nodes-ok : (forall (v) (-> (Keys Int) (List Int) (Option Int) (List (Pair Int (TrieNode Int v))) (! [] Bool))) (fn (ks path prev cs)
  (match cs
    ((Nil) true)
    ((Cons (Pair c n) r) (if (match prev ((None) true) ((Some p) (< p c)))
      (if (internal.node-ok ks (append path (Cons c (Nil))) n) (internal.nodes-ok ks path (Some c) r) false)
      false)))))
; Whether t is valid for keys ks: its size is its number of bindings, and its root is valid.
(def internal.valid : (forall (v) (-> (Keys Int) (HashTrie Int v) (! [] Bool))) (fn (ks t) (match t
  ((TrieOf n root) (if (eq n (length (ht-to-list t)))
    (match root ((None) (eq n 0)) ((Some node) (internal.node-ok ks (Nil) node)))
    false)))))
; The law keys 0..15.
(def internal.law-keys : (List Int) (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7
  (Cons 8 (Cons 9 (Cons 10 (Cons 11 (Cons 12 (Cons 13 (Cons 14 (Cons 15 (Nil))))))))))))))))))
; Whether the mixed hashes (under ks) of the bindings kvs never decrease: trie order.
(def internal.in-trie-order : (-> (Keys Int) (List (Pair Int Int)) (! [] Bool)) (fn (ks kvs) (match kvs
  ((Nil) true)
  ((Cons (Pair x _) r) (match r
    ((Nil) true)
    ((Cons (Pair y _) _) (if (<= (internal.hash-with ks x) (internal.hash-with ks y)) (internal.in-trie-order ks r) false)))))))
; At the end of a run: every law key reads as in m, t holds m's bindings in trie order, and t with
; its values negated by ht-map is valid and holds m's bindings negated.
(def internal.finally : (-> (Keys Int) (HashTrie Int Int) (Map Int Int) (! [] Bool)) (fn (ks t m)
  (let ((u (ht-map (fn (v) (- 0 v)) t)))
    (all (fn (b) b)
      (Cons (eq (map (fn (j) (internal.trie-get ks j t)) internal.law-keys) (map (fn (j) (map-get j m)) internal.law-keys))
      (Cons (eq (ht-to-sorted-list t) (map-to-list m))
      (Cons (internal.in-trie-order ks (ht-to-list t))
      (Cons (internal.valid ks u)
      (Cons (eq (ht-to-sorted-list u) (map (fn (p) (match p ((Pair k v) (Pair k (- 0 v))))) (map-to-list m)))
      (Nil))))))))))
; Up to 40 generated operations on a trie with keys ks and on a std.map in step: x > 0 puts key
; (bit-and x 15) -> x, any other x removes that key. After each, the trie is valid, the key reads
; as in the model and the sizes agree; at the end, finally holds. (The cap keeps a trial well
; inside the step budget: a step costs up to ~10,000 eval steps on the deep law's 13-level trie.)
(def internal.run-ops : (-> (Keys Int) (List Int) (! [] Bool)) (fn (ks xs)
  (match (fold (fn (acc x) (match acc ((Pair ok (Pair t m))
            (let ((k (bit-and x 15)))
              (let ((t2 (if (> x 0) (internal.trie-put ks k x t) (internal.trie-remove ks k t)))
                    (m2 (if (> x 0) (map-put k x m) (map-remove k m))))
                (Pair (if ok (if (internal.valid ks t2)
                                 (if (eq (internal.trie-get ks k t2) (map-get k m2)) (eq (ht-size t2) (map-size m2)) false)
                                 false)
                             false)
                      (Pair t2 m2)))))))
          (Pair true (Pair ht-empty map-empty)) (take 40 xs))
    ((Pair ok (Pair t m)) (if ok (internal.finally ks t m) false)))))
(law ht-agrees-with-map (fn (xs) (internal.run-ops internal.keys xs)))
; Four hash values for the 16 keys: buckets of up to four keys form, grow, and shrink back to
; leaves.
(def internal.colliding : (Keys Int) (KeysOf (fn (x) (bit-and x 3)) (fn (a b) (eq a b))))
(law ht-agrees-under-collisions (fn (xs) (internal.run-ops internal.colliding xs)))
; Mixed hashes that share their top 52 bits (those of -3523014627193176576, which are not all
; zero) and differ in bits 0-5 only (2812876173790338467 is the inverse of golden mod 2^63): a
; chain of one-child branches down to level 11 (an odd number of levels) or 12, buckets of two
; keys there, collapsed on removal.
(def internal.deep : (Keys Int)
  (KeysOf (fn (x) (* (+ -3523014627193176576 (+ (bit-and x 7) (* 8 (bit-and x 4)))) 2812876173790338467)) (fn (a b) (eq a b))))
(law ht-agrees-deep (fn (xs) (internal.run-ops internal.deep xs)))
; A trie's root, and the trie of kvs under keys ks (later wins).
(def internal.root : (forall (k v) (-> (HashTrie k v) (! [] (Option (TrieNode k v))))) (fn (t) (match t ((TrieOf _ r) r))))
(def internal.build : (forall (k v) (-> (Keys k) (List (Pair k v)) (! [] (HashTrie k v)))) (fn (ks kvs)
  (fold (fn (t p) (match p ((Pair x y) (internal.trie-put ks x y t)))) ht-empty kvs)))
; Removing a key gives exactly the trie built without it (shape, buckets' order and all), under
; each of the three key sets: removal collapses to the canonical form.
(law ht-removal-is-canonical (fn (kvs k)
  (let ((j (bit-and k 15)) (kvs (map (fn (p) (match p ((Pair x y) (Pair (bit-and x 15) y)))) kvs)))
    (all (fn (ks) (eq (internal.root (internal.trie-remove ks j (internal.build ks kvs)))
                      (internal.root (internal.build ks (filter (fn (p) (not (eq (internal.key-of p) j))) kvs)))))
         (Cons internal.keys (Cons internal.colliding (Cons internal.deep (Nil))))))))
; Keys equal when equal mod 4, hashed by parity (so two classes share a bucket): a bound key keeps
; the key first stored, with the latest value.
(def internal.coarse : (Keys Int) (KeysOf (fn (x) (bit-and x 1)) (fn (a b) (eq (bit-and a 3) (bit-and b 3)))))
(law ht-keeps-stored-keys (fn (xs)
  (let ((t (fold (fn (t x) (internal.trie-put internal.coarse x x t)) ht-empty xs))
        (m (fold (fn (m x) (map-update (fn (o) (match o ((None) (Some (Pair x x))) ((Some (Pair k _)) (Some (Pair k x))))) (bit-and x 3) m)) map-empty xs)))
    (if (internal.valid internal.coarse t) (eq (sort (ht-to-list t)) (sort (map-values m))) false))))
