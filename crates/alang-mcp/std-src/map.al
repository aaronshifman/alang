; std.map: finite maps as weight-balanced trees (Adams; delta = 3, ratio = 2), keys ordered by
; the builtin `compare`. Every operation is structural recursion, so nothing is assumed total.
; HOFs take the function first (plan A9); everything else takes the map first.
(namespace std.map)
(use std.list)

; A node holds the size of its subtree, so map-size is O(1).
(data (Map k v) (MapLeaf) (MapNode Int k v (Map k v) (Map k v)))

; ---------------------------------------------------------------- models for the properties

; Sorted association lists: the model of a map. Each is plain structural recursion.
(def internal.alist-put (fn (xs k v) (match xs ((Nil) (Cons (Pair k v) (Nil)))
  ((Cons p r) (match p ((Pair j w) (let ((c (compare k j)))
    (if (< c 0) (Cons (Pair k v) xs)
      (if (eq c 0) (Cons (Pair k v) r) (Cons p (internal.alist-put r k v)))))))))))
(def internal.alist-remove (fn (xs k) (match xs ((Nil) xs)
  ((Cons p r) (match p ((Pair j _) (if (eq k j) r (Cons p (internal.alist-remove r k)))))))))
(def internal.alist-get (fn (xs k) (match xs ((Nil) (None))
  ((Cons p r) (match p ((Pair j w) (if (eq k j) (Some w) (internal.alist-get r k))))))))
(def internal.alist-from-list (fn (kvs)
  (fold (fn (xs p) (match p ((Pair k v) (internal.alist-put xs k v)))) (Nil) kvs)))
(def internal.alist-update (fn (f xs k) (match (f (internal.alist-get xs k))
  ((None) (internal.alist-remove xs k))
  ((Some v) (internal.alist-put xs k v)))))

; Whether a tree is a valid map: keys strictly ascending, every stored size right, and every
; node with sl + sr >= 2 balanced (sl <= 3 * sr and sr <= 3 * sl). Written without any
; helper the map operations use, so a broken helper cannot vouch for itself.
(def internal.count (fn (m) (match m ((MapLeaf) 0)
  ((MapNode _ _ _ l r) (+ 1 (+ (internal.count l) (internal.count r)))))))
(def internal.shaped (fn (m) (match m ((MapLeaf) true)
  ((MapNode s _ _ l r) (let ((sl (internal.count l)) (sr (internal.count r)))
    (if (eq s (+ 1 (+ sl sr)))
        (if (if (<= (+ sl sr) 1) true (if (<= sl (* 3 sr)) (<= sr (* 3 sl)) false))
            (if (internal.shaped l) (internal.shaped r) false)
            false)
        false))))))
(def internal.inorder (fn (m acc) (match m ((MapLeaf) acc)
  ((MapNode _ k _ l r) (internal.inorder l (Cons k (internal.inorder r acc)))))))
(def internal.ascending (fn (ks) (match ks ((Nil) true)
  ((Cons k r) (match r ((Nil) true) ((Cons j _) (if (< (compare k j) 0) (internal.ascending r) false)))))))
(def internal.valid (fn (m) (if (internal.shaped m) (internal.ascending (internal.inorder m (Nil))) false)))

; m is valid and holds exactly the bindings xs (a sorted association list).
(def internal.agrees (fn (m xs) (if (internal.valid m) (eq (map-to-list m) xs) false)))
; Keys folded onto -4..4, so generated lists repeat keys.
(def internal.small (fn (kvs) (map (fn (p) (match p ((Pair k v) (Pair (% k 5) v)))) kvs)))
; The keys in preorder: with distinct keys, the tree's exact shape.
(def internal.preorder (fn (m) (match m ((MapLeaf) (Nil))
  ((MapNode _ k _ l r) (Cons k (append (internal.preorder l) (internal.preorder r)))))))
; A map of k -> k for each k, inserted left to right.
(def internal.of-keys (fn (ks) (map-from-list (map (fn (k) (Pair k k)) ks))))
; The map ops make from empty: x > 0 puts x -> x, x <= 0 removes -x.
(def internal.run (fn (ops) (fold (fn (m x) (if (> x 0) (map-put m x x) (map-remove m (- 0 x)))) (MapLeaf) ops)))
; (ops, the keys of (internal.run ops) in preorder): the exact trees Adams' balance builds at
; its boundaries, each with its mirror image (k -> 10 - k). A valid tree of another shape holds
; the same bindings, so only these catch a balance that rotates too early or too late.
(def internal.shapes (fn ()
  ; sl + sr <= 1: no rotation, and its mirror image.
  (Cons (Pair (Cons 1 (Cons 2 (Nil)))
              (Cons 1 (Cons 2 (Nil))))
  (Cons (Pair (Cons 9 (Cons 8 (Nil)))
              (Cons 9 (Cons 8 (Nil))))
  ; sr = 3 * sl: no rotation, and its mirror image.
  (Cons (Pair (Cons 2 (Cons 1 (Cons 3 (Cons 4 (Cons 5 (Nil))))))
              (Cons 2 (Cons 1 (Cons 4 (Cons 3 (Cons 5 (Nil)))))))
  (Cons (Pair (Cons 8 (Cons 9 (Cons 7 (Cons 6 (Cons 5 (Nil))))))
              (Cons 8 (Cons 6 (Cons 5 (Cons 7 (Cons 9 (Nil)))))))
  ; rl = 2 * rr: a double rotation, and its mirror image.
  (Cons (Pair (Cons 2 (Cons 1 (Cons 6 (Cons 7 (Cons 4 (Cons 5 (Nil)))))))
              (Cons 4 (Cons 2 (Cons 1 (Cons 6 (Cons 5 (Cons 7 (Nil))))))))
  (Cons (Pair (Cons 8 (Cons 9 (Cons 4 (Cons 3 (Cons 6 (Cons 5 (Nil)))))))
              (Cons 6 (Cons 4 (Cons 3 (Cons 5 (Cons 8 (Cons 9 (Nil))))))))
  ; rl = rr after a remove: a single rotation, and its mirror image.
  (Cons (Pair (Cons 2 (Cons 1 (Cons 4 (Cons 3 (Cons 5 (Cons -1 (Nil)))))))
              (Cons 4 (Cons 2 (Cons 3 (Cons 5 (Nil))))))
  (Cons (Pair (Cons 8 (Cons 9 (Cons 6 (Cons 7 (Cons 5 (Cons -9 (Nil)))))))
              (Cons 6 (Cons 5 (Cons 8 (Cons 7 (Nil))))))
  (Nil)))))))))))

; ---------------------------------------------------------------- balancing (Adams)

; Adams' single-insert/delete balance with delta = 3, ratio = 2. The rotations take the heavy
; side already taken apart, so every match below has only reachable arms (an arm no input
; reaches would hide its mutants).
(def internal.node (fn (k v l r) (MapNode (+ 1 (+ (map-size l) (map-size r))) k v l r)))
; Whether a side of size a outweighs one of size b: a > 3 * b, unless the sides hold one
; binding between them (a > 3 * b with a + b >= 2 is the same as a > 3 * b with a >= 2).
(def internal.heavy (fn (a b) (if (< a 2) false (> a (* 3 b)))))
; k v l over r = (MapNode _ k2 v2 rl rr), r too heavy: a single rotation when rl is small
; next to rr (rl < 2 * rr), else a double one through rl.
(def internal.rotate-l (fn (k v l k2 v2 rl rr) (match rl
  ((MapNode _ k3 v3 rll rlr)
    (if (< (map-size rl) (* 2 (map-size rr)))
        (internal.node k2 v2 (internal.node k v l rl) rr)
        (internal.node k3 v3 (internal.node k v l rll) (internal.node k2 v2 rlr rr))))
  ; rl is empty only when r holds 2 and l none (r is balanced and outweighs l).
  ((MapLeaf) (internal.node k2 v2 (internal.node k v (MapLeaf) (MapLeaf)) rr)))))
; The mirror image: l = (MapNode _ k2 v2 ll lr) too heavy over k v r.
(def internal.rotate-r (fn (k2 v2 ll lr k v r) (match lr
  ((MapNode _ k3 v3 lrl lrr)
    (if (< (map-size lr) (* 2 (map-size ll)))
        (internal.node k2 v2 ll (internal.node k v lr r))
        (internal.node k3 v3 (internal.node k2 v2 ll lrl) (internal.node k v lrr r))))
  ((MapLeaf) (internal.node k2 v2 ll (internal.node k v (MapLeaf) (MapLeaf)))))))
; The left half of balance: l too heavy rotates right, else a plain node.
(def internal.balance-l (fn (k v l r) (match l
  ((MapNode _ k2 v2 ll lr) (if (internal.heavy (map-size l) (map-size r))
                               (internal.rotate-r k2 v2 ll lr k v r)
                               (internal.node k v l r)))
  ((MapLeaf) (internal.node k v l r)))))
; A node from l and r that were balanced before one of them gained or lost one binding.
(def internal.balance (fn (k v l r) (match r
  ((MapNode _ k2 v2 rl rr) (if (internal.heavy (map-size r) (map-size l))
                               (internal.rotate-l k v l k2 v2 rl rr)
                               (internal.balance-l k v l r)))
  ((MapLeaf) (internal.balance-l k v l r)))))
; The least binding of m and m without it.
(def internal.min-view (fn (m) (match m ((MapLeaf) (None))
  ((MapNode _ k v l r) (match (internal.min-view l)
    ((None) (Some (Pair (Pair k v) r)))
    ((Some (Pair kv l2)) (Some (Pair kv (internal.balance k v l2 r)))))))))
; One map from l and r, every key of l below every key of r, balanced with each other.
(def internal.glue (fn (l r) (match (internal.min-view r)
  ((None) l)
  ((Some (Pair (Pair k v) r2)) (internal.balance k v l r2)))))

; ---------------------------------------------------------------- size, lookup

(spec map-empty : (forall (k v) (Map k v))
  (prop empty (fn () (internal.agrees (the (Map Int Int) map-empty) (Nil))))
  (prop no-key (fn (k) (eq (map-get (the (Map Int Int) map-empty) k) (None)))))
(def map-empty (MapLeaf))

(spec map-size : (forall (k v) (-> (Map k v) (! [] Int)))
  (prop model (fn (kvs) (eq (map-size (map-from-list kvs)) (length (internal.alist-from-list kvs)))))
  (prop example (fn () (eq (map-size (MapNode 2 1 10 (MapLeaf) (MapNode 1 2 20 (MapLeaf) (MapLeaf)))) 2))))
(def map-size (fn (m) (match m ((MapLeaf) 0) ((MapNode s _ _ _ _) s))))

(spec map-get : (forall (k v) (-> (Map k v) k (! [] (Option v))))
  (prop present (fn (as k v bs) (let ((kvs (append as (Cons (Pair k v) bs))))
    (eq (map-get (map-from-list kvs) k) (internal.alist-get (internal.alist-from-list kvs) k)))))
  (prop small (fn (kvs k) (let ((kvs (internal.small kvs)) (k (% k 5)))
    (eq (map-get (map-from-list kvs) k) (internal.alist-get (internal.alist-from-list kvs) k))))))
(def map-get (fn (m k) (match m ((MapLeaf) (None))
  ((MapNode _ k2 v l r) (let ((c (compare k k2)))
    (if (< c 0) (map-get l k) (if (> c 0) (map-get r k) (Some v))))))))

(spec map-has : (forall (k v) (-> (Map k v) k (! [] Bool)))
  (prop present (fn (as k v bs) (map-has (map-from-list (append as (Cons (Pair k v) bs))) k)))
  (prop example (fn () (not (map-has (internal.of-keys (Cons 1 (Cons 3 (Nil)))) 2)))))
(def map-has (fn (m k) (match (map-get m k) ((None) false) ((Some _) true))))

; ---------------------------------------------------------------- update, put, remove

(spec map-update : (forall (k v e) (-> (-> (Option v) (! e (Option v))) (Map k v) k (! e (Map k v))))
  ; f takes Some to Some or None, and None to Some.
  (prop present (fn (as k v bs) (let ((kvs (append as (Cons (Pair k v) bs)))
                                      (f (fn (o) (match o ((Some v) (if (> v 0) (Some (- v 1)) (None))) ((None) (Some 7))))))
    (internal.agrees (map-update f (map-from-list kvs) k)
                     (internal.alist-update f (internal.alist-from-list kvs) k)))))
  ; f takes None to None (and Some to Some).
  (prop keeps (fn (kvs k) (let ((f (fn (o) (match o ((Some v) (Some (+ v 1))) ((None) (None))))))
    (internal.agrees (map-update f (map-from-list kvs) k)
                     (internal.alist-update f (internal.alist-from-list kvs) k)))))
  (prop small (fn (kvs k) (let ((kvs (internal.small kvs)) (k (% k 5))
                                (f (fn (o) (match o ((Some v) (if (> v 0) (Some (- v 1)) (None))) ((None) (Some 7))))))
    (internal.agrees (map-update f (map-from-list kvs) k)
                     (internal.alist-update f (internal.alist-from-list kvs) k))))))
; A missing key is Leaf-level: f sees (None); a present one: f sees its value. f's (None)
; removes the key, (Some v) puts v. Rebalanced on the way up.
(def map-update (fn (f m k) (match m
  ((MapLeaf) (match (f (None)) ((None) m) ((Some v) (internal.node k v m m))))
  ((MapNode s k2 v2 l r) (let ((c (compare k k2)))
    (if (< c 0) (internal.balance k2 v2 (map-update f l k) r)
      (if (> c 0) (internal.balance k2 v2 l (map-update f r k))
        (match (f (Some v2)) ((None) (internal.glue l r)) ((Some v) (MapNode s k2 v l r))))))))))

(spec map-put : (forall (k v) (-> (Map k v) k v (! [] (Map k v))))
  (prop model (fn (kvs k v) (internal.agrees (map-put (map-from-list kvs) k v)
                                             (internal.alist-put (internal.alist-from-list kvs) k v)))))
(def map-put (fn (m k v) (map-update (fn (_) (Some v)) m k)))

(spec map-remove : (forall (k v) (-> (Map k v) k (! [] (Map k v))))
  (prop present (fn (as k v bs) (let ((kvs (append as (Cons (Pair k v) bs))))
    (internal.agrees (map-remove (map-from-list kvs) k) (internal.alist-remove (internal.alist-from-list kvs) k))))))
(def map-remove (fn (m k) (map-update (fn (_) (None)) m k)))

; ---------------------------------------------------------------- traversal, conversion

(spec map-fold : (forall (k v b e) (-> (-> b k v (! e b)) b (Map k v) (! e b)))
  (prop model (fn (z kvs) (eq (map-fold (fn (acc k v) (+ (* acc 7) (- k v))) z (map-from-list kvs))
                              (fold (fn (acc p) (match p ((Pair k v) (+ (* acc 7) (- k v)))))
                                    z (internal.alist-from-list kvs)))))
  (prop example (fn () (eq (map-fold (fn (acc k v) (- (* acc 10) (+ k v))) 0
                                     (MapNode 2 1 10 (MapLeaf) (MapNode 1 2 20 (MapLeaf) (MapLeaf))))
                           -132))))
(def map-fold (fn (f acc m) (match m ((MapLeaf) acc)
  ((MapNode _ k v l r) (map-fold f (f (map-fold f acc l) k v) r)))))

(spec map-to-list : (forall (k v) (-> (Map k v) (! [] (List (Pair k v)))))
  (prop model (fn (kvs) (eq (map-to-list (map-from-list kvs)) (internal.alist-from-list kvs))))
  (prop example (fn () (eq (map-to-list (MapNode 2 1 10 (MapLeaf) (MapNode 1 2 20 (MapLeaf) (MapLeaf))))
                           (Cons (Pair 1 10) (Cons (Pair 2 20) (Nil)))))))
(def map-to-list (fn (m) (reverse (map-fold (fn (acc k v) (Cons (Pair k v) acc)) (Nil) m))))

(spec map-keys : (forall (k v) (-> (Map k v) (! [] (List k))))
  (prop model (fn (kvs) (eq (map-keys (map-from-list kvs))
                            (map (fn (p) (match p ((Pair k _) k))) (internal.alist-from-list kvs))))))
(def map-keys (fn (m) (reverse (map-fold (fn (acc k _) (Cons k acc)) (Nil) m))))

(spec map-values : (forall (k v) (-> (Map k v) (! [] (List v))))
  (prop model (fn (kvs) (eq (map-values (map-from-list kvs))
                            (map (fn (p) (match p ((Pair _ v) v))) (internal.alist-from-list kvs))))))
(def map-values (fn (m) (reverse (map-fold (fn (acc _ v) (Cons v acc)) (Nil) m))))

(spec map-from-list : (forall (k v) (-> (List (Pair k v)) (! [] (Map k v))))
  (prop small (fn (kvs) (let ((kvs (internal.small kvs)))
    (internal.agrees (map-from-list kvs) (internal.alist-from-list kvs)))))
  (prop later-wins (fn () (eq (map-to-list (map-from-list (Cons (Pair 1 1) (Cons (Pair 2 2) (Cons (Pair 1 3) (Nil))))))
                              (Cons (Pair 1 3) (Cons (Pair 2 2) (Nil)))))))
(def map-from-list (fn (kvs) (fold (fn (m p) (match p ((Pair k v) (map-put m k v)))) (MapLeaf) kvs)))
(refines map-from-list-model map-from-list internal.alist-from-list via map-to-list)

; ---------------------------------------------------------------- balancing, under mutation

; The balancing helpers have no specs of their own; the gate mutates each of them under this
; law (LAW_TARGETS). It checks the boundary shapes, then puts the generated bindings (and
; the same keys ascending, which rotates on almost every put), removes about half of them and
; ks, and checks that every map on the way is valid and holds the model's bindings.
(law internal.ops-stay-valid (fn (kvs ks)
  (let ((m (map-from-list kvs))
        (xs (internal.alist-from-list kvs))
        (gone (append ks (map (fn (p) (match p ((Pair k _) k)))
                              (filter (fn (p) (match p ((Pair _ v) (< v 0)))) kvs))))
        (up (map (fn (p) (match p ((Pair k _) (Pair k k)))) xs))
        (n (map-from-list up)))
    (if (all (fn (c) (match c ((Pair ops pre) (eq (internal.preorder (internal.run ops)) pre))))
             (internal.shapes))
    (if (internal.agrees m xs)
    (if (internal.agrees (fold map-remove m gone) (fold internal.alist-remove xs gone))
    (if (internal.agrees n up)
        (internal.agrees (fold map-remove n gone) (fold internal.alist-remove up gone))
        false) false) false) false))))
