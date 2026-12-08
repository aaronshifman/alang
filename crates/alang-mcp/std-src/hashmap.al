; std.hashmap: mutable hash maps: open addressing with linear probing over an Array, the builtin
; hash mixed by an odd multiplication (N5b B12), resized at a load of 3/4. put, get, has, remove
; and update are O(1) on average, amortised over resizes. The map changes in place, so every
; operation has st; every one that reads the table out of the map's Ref has div (the table holds
; keys and values of type variables, and one read from mutable storage could be a function that
; calls back into the map). A key
; already bound keeps the stored key, as in std.map. The map holds its key functions, so
; eq/compare/hash/show at a HashMap are refused; compare hm-to-sorted-list instead (N5b Q1).
; Subject last (S1): keys, values and functions first, the map last.
; Steps are sequenced with (let ((done A)) B), not (do A B): a stored source prints a sequence
; as do, and alang migrate refuses an image older than format 8 whose library sources use do
; (parse.reserved_word; alang-cli's migrate tests failed on it), as std.fs notes.
(namespace std.hashmap)
(use std.list)
(use std.map)
(use std.int)

; How keys are hashed and told apart (N5b B13): the internals call these, never eq or hash on a
; key, so a mutant cannot change their schemes. The equality is curried with both rows (N5a A11).
(data (Keys k) (opaque) (KeysOf (-> k (! [] Int)) (-> k (! [] (-> k (! [] Bool))))))
; A slot: never used, emptied by a removal (a tombstone, which probes pass over), or a binding
; with its key's mixed hash.
(data (HashSlot k v) (opaque) (SlotEmpty) (SlotGone) (SlotFull Int k v))
; Live bindings, tombstones, log2 of the capacity, and the slots.
(data (HashTable k v) (opaque) (TableOf Int Int Int (Array (HashSlot k v))))
(data (HashMap k v) (opaque) (HashMapOf (Keys k) (Ref (HashTable k v))))

; ---------------------------------------------------------------- keys and slots

; std.random's gamma, 2^63/phi made odd: multiplying by it is a bijection on 63 bits whose top
; bits depend on every bit of the hash.
(def internal.golden : Int -3523014627193176565)
(def internal.keys : (forall (k) (Keys k)) (KeysOf (fn (x) (hash x)) (fn (a b) (eq a b))))
(def internal.hash-with : (forall (k) (-> (Keys k) k (! [] Int))) (fn (ks x) (match ks ((KeysOf h _) (* (h x) internal.golden)))))
(def internal.same : (forall (k) (-> (Keys k) k k (! [] Bool))) (fn (ks a b) (match ks ((KeysOf _ e) (e a b)))))
; The table, read out of the map's Ref (div: it holds keys and values of type variables).
(def internal.table : (forall (k v) (-> (HashMap k v) (! [st div] (HashTable k v)))) (fn (m) (match m ((HashMapOf _ r) (ref-get r)))))
; The home slot of mixed hash h in a table of 2^bits slots: h's top bits.
(def internal.home : (-> Int Int (! [exn] Int)) (fn (bits h) (shift-right-logical (- 63 bits) h)))
; The last slot index of a, whose length is a power of two: probes wrap with bit-and.
(def internal.mask : (forall (k v) (-> (Array (HashSlot k v)) (! [st] Int))) (fn (a) (- (array-length a) 1)))
(spec internal.find : (forall (k v) (-> (Keys k) (Array (HashSlot k v)) Int Int k Int (! [st exn div] Int)))
  ; in a map built from kvs (keys repeated), the probe from k's home slot ends at the slot
  ; holding k's binding, or at -1.
  (prop finds (fn (kvs k) (let ((kvs (internal.small kvs)) (k (% k 5)))
    (let ((m (hm-from-list kvs)))
      (match (internal.table m) ((TableOf _ _ bits a)
        (let ((h (internal.hash-with internal.keys k)))
          (let ((i (internal.find internal.keys a (- (array-length a) 1) h k (shift-right-logical (- 63 bits) h))))
            (match (map-get k (map-from-list kvs))
              ((None) (eq i -1))
              ((Some v) (match (array-get i a) ((SlotFull _ k2 v2) (if (eq k2 k) (eq v2 v) false)) (_ false))))))))))))
  ; x matches a stored key only when their mixed hashes agree and (e x stored) holds. Keys hashed
  ; to x times golden's inverse mix to x itself, so 1, 2 and 3 share home slot 0 of 8: under an
  ; equality that accepts every pair they still stay apart, and once 2 is removed, 3 is found
  ; past its tombstone. An ordered equality (<=) is asked as (e x stored).
  (prop examples (fn () (let ((ks (KeysOf (fn (x) (* x 2812876173790338467)) (fn (a b) true)))
                              (ls (KeysOf (fn (x) 0) (fn (a b) (<= a b)))))
    (let ((m (internal.new-with ks)) (n (internal.new-with ls)))
      (let ((done (hm-put 1 10 m))) (let ((done (hm-put 2 20 m)))
      (let ((done (hm-put 3 30 m))) (let ((done (hm-remove 2 m)))
      (let ((done (hm-put 5 50 n))) (let ((done (hm-put 3 30 n))) (let ((done (hm-put 7 70 n)))
        (if (eq (hm-to-sorted-list m) (Cons (Pair 1 10) (Cons (Pair 3 30) (Nil))))
          (if (eq (hm-to-sorted-list n) (Cons (Pair 5 30) (Cons (Pair 7 70) (Nil))))
            (match (internal.table m) ((TableOf _ _ bits a)
              (let ((h3 (internal.hash-with ks 3)) (h4 (internal.hash-with ks 4)) (mask (- (array-length a) 1)))
                (if (eq (internal.find ks a mask h3 3 (shift-right-logical (- 63 bits) h3)) 2)
                    (eq (internal.find ks a mask h4 4 (shift-right-logical (- 63 bits) h4)) -1)
                    false))))
            false)
          false)))))))))))))
; The slot holding x (mixed hash h), or -1: probes from i past tombstones and other keys to an
; empty slot. The load stays at most 3/4, so there is always one.
(def internal.find : (forall (k v) (-> (Keys k) (Array (HashSlot k v)) Int Int k Int (! [st exn div] Int)))
  (fn (ks a mask h x i)
    (match (array-get i a)
      ((SlotEmpty) -1)
      ((SlotGone) (internal.find ks a mask h x (bit-and (+ i 1) mask)))
      ((SlotFull h2 k2 _) (if (if (eq h h2) (internal.same ks x k2) false) i
                            (internal.find ks a mask h x (bit-and (+ i 1) mask)))))))
; The first tombstone or empty slot from i on.
(def internal.free : (forall (k v) (-> (Array (HashSlot k v)) Int Int (! [st exn div] Int)))
  (fn (a mask i)
    (match (array-get i a)
      ((SlotFull _ _ _) (internal.free a mask (bit-and (+ i 1) mask)))
      (_ i))))
; Where x (mixed hash h) is in t, or -1.
(def internal.where : (forall (k v) (-> (Keys k) (HashTable k v) k Int (! [st exn div] Int))) (fn (ks t x h) (match t
  ((TableOf _ _ bits a) (internal.find ks a (internal.mask a) h x (internal.home bits h))))))

; ---------------------------------------------------------------- growing

(def internal.empty-table : (forall (k v) (-> Unit (! [st exn] (HashTable k v)))) (fn () (TableOf 0 0 3 (array-new 8 (SlotEmpty)))))
; Moves a's bindings from slot i on into b (2^bits slots, mask its last index).
(def internal.move : (forall (k v) (-> (Array (HashSlot k v)) Int (Array (HashSlot k v)) Int Int (! [st exn div] Unit))) (fn (a i b bits mask)
  (if (>= i (array-length a)) unit
    (let ((done (match (array-get i a)
          ((SlotFull h x y) (array-set! (internal.free b mask (internal.home bits h)) (SlotFull h x y) b))
          (_ unit))))
        (internal.move a (+ i 1) b bits mask)))))
; A table of 2^bits slots holding a's bindings (live of them), with no tombstones.
(def internal.rebuild : (forall (k v) (-> Int (Array (HashSlot k v)) Int (! [st exn div] (HashTable k v)))) (fn (bits a live)
  (let ((b (array-new (shift-left bits 1) (SlotEmpty))))
    (let ((done (internal.move a 0 b bits (internal.mask b))))
        (TableOf live 0 bits b)))))
; t, or t rebuilt, so that one more binding keeps live + tombstones at most 3/4 of the capacity:
; doubled when the live bindings alone would pass half of it, else at the same size.
(spec internal.reserve : (forall (k v) (-> (HashTable k v) (! [st exn div] (HashTable k v))))
  ; an empty table of 2^bits slots (bits 3..5) that claims live bindings and gone tombstones:
  ; kept when one more binding fits in 3/4 of it, else rebuilt with no tombstones, at twice the
  ; size when live + 1 passes half of it.
  (prop policy (fn (x y z) (let ((live (abs (% x 40))) (gone (abs (% y 40))) (bits (+ 3 (abs (% z 3)))))
    (internal.reserved (internal.reserve (internal.claiming live gone bits)) live gone bits
      (if (<= (* 4 (+ live (+ gone 1))) (* 3 (shift-left bits 1))) -1
          (if (> (* 2 (+ live 1)) (shift-left bits 1)) (+ bits 1) bits))))))
  (prop examples (fn () (let ((r (fn (l g b want) (internal.reserved (internal.reserve (internal.claiming l g b)) l g b want))))
    (all (fn (b) b)
      (Cons (r 5 0 3 -1) (Cons (r 6 0 3 4) (Cons (r 2 3 3 -1) (Cons (r 2 4 3 3) (Cons (r 3 3 3 3) (Cons (r 4 2 3 4)
      (Cons (r 11 0 4 -1) (Cons (r 12 0 4 5) (Cons (r 7 5 4 4) (Cons (r 8 4 4 5) (Cons (r 0 5 3 -1) (Cons (r 0 6 3 3)
      (Nil))))))))))))))))))
(def internal.reserve : (forall (k v) (-> (HashTable k v) (! [st exn div] (HashTable k v)))) (fn (t) (match t
  ((TableOf live gone bits a) (let ((cap (shift-left bits 1)))
    (if (<= (* 4 (+ live (+ gone 1))) (* 3 cap)) t
      (internal.rebuild (if (> (* 2 (+ live 1)) cap) (+ bits 1) bits) a live)))))))
; Puts x -> y (mixed hash h; x absent) into t, which has room, and stores the table in r.
(def internal.insert-fresh : (forall (k v) (-> (Ref (HashTable k v)) (HashTable k v) Int k v (! [st exn div] Unit))) (fn (r t h x y) (match t
  ((TableOf live gone bits a)
    (let ((i (internal.free a (internal.mask a) (internal.home bits h))))
      (let ((was-gone (match (array-get i a) ((SlotGone) true) (_ false))))
        (let ((done (array-set! i (SlotFull h x y) a)))
            (ref-set! (TableOf (+ live 1) (if was-gone (- gone 1) gone) bits a) r))))))))
; Spec helpers for reserve: an empty table of 2^bits slots that claims live bindings and gone
; tombstones, and whether reserve's result t keeps those (want = -1) or is a rebuild at 2^want
; slots with no tombstones.
(def internal.claiming : (-> Int Int Int (! [st exn] (HashTable Int Int))) (fn (live gone bits)
  (TableOf live gone bits (array-new (shift-left bits 1) (SlotEmpty)))))
(def internal.reserved : (-> (HashTable Int Int) Int Int Int Int (! [st exn] Bool)) (fn (t live gone bits want)
  (match t ((TableOf l2 g2 b2 a2)
    (if (eq l2 live)
        (if (< want 0)
            (if (eq g2 gone) (if (eq b2 bits) (eq (array-length a2) (shift-left bits 1)) false) false)
            (if (eq g2 0) (if (eq b2 want) (eq (array-length a2) (shift-left want 1)) false) false))
        false)))))
; A map with keys ks (the laws force collisions with their own).
(def internal.new-with : (forall (k v) (-> (Keys k) (! [st exn] (HashMap k v)))) (fn (ks) (HashMapOf ks (ref (internal.empty-table)))))
(def internal.capacity : (forall (k v) (-> (HashMap k v) (! [st exn div] Int))) (fn (m) (match (internal.table m) ((TableOf _ _ bits _) (shift-left bits 1)))))
; Spec helper: whether slot i is reached from slot j (mask the last index) without crossing an
; empty slot, as linear probing needs.
(def internal.reachable : (forall (k v) (-> (Array (HashSlot k v)) Int Int Int (! [st exn div] Bool))) (fn (a mask j i)
  (if (eq j i) true
    (match (array-get j a) ((SlotEmpty) false) (_ (internal.reachable a mask (bit-and (+ j 1) mask) i))))))
; Spec helper: m's invariants. 2^bits slots (bits >= 3), counts that match the slots, live +
; tombstones at most 3/4 of the slots, and every binding holding its key's mixed hash and
; reachable from its home slot. Written apart from home, mask and find.
(def internal.valid : (forall (k v) (-> (HashMap k v) (! [st exn div] Bool))) (fn (m) (match m ((HashMapOf ks _)
  (match (internal.table m) ((TableOf live gone bits a)
    (let ((n (array-length a)) (is (range 0 (array-length a))))
      (if (if (>= bits 3) (eq n (shift-left bits 1)) false)
        (if (eq live (length (filter (fn (i) (match (array-get i a) ((SlotFull _ _ _) true) (_ false))) is)))
          (if (eq gone (length (filter (fn (i) (match (array-get i a) ((SlotGone) true) (_ false))) is)))
            (if (<= (* 4 (+ live gone)) (* 3 n))
              (all (fn (i) (match (array-get i a)
                     ((SlotFull h x _) (if (eq h (internal.hash-with ks x))
                                           (internal.reachable a (- n 1) (shift-right-logical (- 63 bits) h) i) false))
                     (_ true)))
                   is)
              false)
            false)
          false)
        false))))))))

; ---------------------------------------------------------------- operations

; The model's bindings of kvs (std.map: later wins), for the specs.
(def internal.model : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int)))) (fn (kvs) (map-to-list (map-from-list kvs))))
; Keys folded onto -4..4, so generated lists repeat keys.
(def internal.small : (-> (List (Pair Int Int)) (! [exn] (List (Pair Int Int)))) (fn (kvs) (map (fn (p) (match p ((Pair k v) (Pair (% k 5) v)))) kvs)))

(spec hm-new : (forall (k v) (-> Unit (! [st exn] (HashMap k v))))
  (prop empty (fn () (let ((m (the (HashMap Int Int) (hm-new)))) (if (eq (hm-size m) 0) (eq (hm-to-list m) (Nil)) false))))
  (prop fresh (fn (k v) (let ((a (the (HashMap Int Int) (hm-new))) (b (the (HashMap Int Int) (hm-new))))
    (let ((done (hm-put k v a))) (eq (hm-size b) 0))))))
(def hm-new : (forall (k v) (-> Unit (! [st exn] (HashMap k v)))) (fn () (internal.new-with internal.keys)))

(spec hm-put : (forall (k v) (-> k v (HashMap k v) (! [st exn div] Unit)))
  (prop model (fn (kvs k v) (let ((kvs (the (List (Pair Int Int)) kvs)) (m (hm-from-list kvs)))
    (let ((done (hm-put k v m))) (eq (hm-to-sorted-list m) (map-to-list (map-put k v (map-from-list kvs))))))))
  (prop small (fn (kvs k v) (let ((kvs (internal.small kvs)) (k (% k 5)))
    (let ((m (hm-from-list kvs))) (let ((done (hm-put k v m))) (if (internal.valid m) (eq (hm-to-sorted-list m) (map-to-list (map-put k v (map-from-list kvs)))) false))))))
  (prop examples (fn () (let ((m (the (HashMap Int Int) (hm-new))))
    (let ((done (hm-put -4611686018427387904 1 m))) (let ((done (hm-put 4611686018427387903 2 m)))
    (let ((done (hm-put 0 3 m))) (let ((done (hm-put 0 4 m)))
        (eq (hm-to-sorted-list m)
            (Cons (Pair -4611686018427387904 1) (Cons (Pair 0 4) (Cons (Pair 4611686018427387903 2) (Nil))))))))))))
  ; a key already bound keeps the stored key: under keys equal modulo 4, putting 5 over 1 keeps 1.
  (prop stored-key (fn (v w) (let ((m (internal.new-with (KeysOf (fn (x) (bit-and x 3)) (fn (a b) (eq (bit-and a 3) (bit-and b 3)))))))
    (let ((done (hm-put 1 v m))) (let ((done (hm-put 5 w m))) (let ((done (hm-put 2 v m)))
        (eq (hm-to-sorted-list m) (Cons (Pair 1 w) (Cons (Pair 2 v) (Nil)))))))))))
(def hm-put : (forall (k v) (-> k v (HashMap k v) (! [st exn div] Unit))) (fn (k v m) (match m ((HashMapOf ks r)
  (let ((t (internal.table m)) (h (internal.hash-with ks k)))
    (match t ((TableOf _ _ _ a)
      (let ((i (internal.where ks t k h)))
        (if (>= i 0)
            ; the stored key stays
            (match (array-get i a) ((SlotFull _ k2 _) (array-set! i (SlotFull h k2 v) a)) (_ unit))
            (internal.insert-fresh r (internal.reserve t) h k v))))))))))

(spec hm-get : (forall (k v) (-> k (HashMap k v) (! [st exn div] (Option v))))
  (prop present (fn (as k v bs) (let ((kvs (the (List (Pair Int Int)) (append as (Cons (Pair k v) bs)))))
    (eq (hm-get k (hm-from-list kvs)) (map-get k (map-from-list kvs))))))
  (prop small (fn (kvs k) (let ((kvs (internal.small kvs)) (k (% k 5)))
    (eq (hm-get k (hm-from-list kvs)) (map-get k (map-from-list kvs))))))
  (prop examples (fn () (let ((m (hm-from-list (Cons (Pair -4611686018427387904 1) (Cons (Pair 4611686018427387903 2) (Nil))))))
    (if (eq (hm-get -4611686018427387904 m) (Some 1)) (if (eq (hm-get 4611686018427387903 m) (Some 2)) (eq (hm-get 0 m) (None)) false) false)))))
(def hm-get : (forall (k v) (-> k (HashMap k v) (! [st exn div] (Option v)))) (fn (k m) (match m ((HashMapOf ks _)
  (let ((t (internal.table m))) (match t ((TableOf _ _ _ a) (let ((i (internal.where ks t k (internal.hash-with ks k))))
    (if (< i 0) (None) (match (array-get i a) ((SlotFull _ _ v) (Some v)) (_ (None))))))))))))

(spec hm-has : (forall (k v) (-> k (HashMap k v) (! [st exn div] Bool)))
  (prop is-get (fn (kvs k) (let ((kvs (internal.small kvs)) (k (% k 5)))
    (let ((m (hm-from-list kvs))) (eq (hm-has k m) (match (hm-get k m) ((Some _) true) ((None) false))))))))
(def hm-has : (forall (k v) (-> k (HashMap k v) (! [st exn div] Bool))) (fn (k m) (match m ((HashMapOf ks _) (>= (internal.where ks (internal.table m) k (internal.hash-with ks k)) 0)))))

(spec hm-remove : (forall (k v) (-> k (HashMap k v) (! [st exn div] Unit)))
  (prop model (fn (kvs k) (let ((kvs (internal.small kvs)) (k (% k 5)))
    (let ((m (hm-from-list kvs)) (model (map-remove k (map-from-list kvs))))
      (let ((done (hm-remove k m)))
          (if (eq (hm-to-sorted-list m) (map-to-list model))
              (if (eq (hm-get k m) (None)) (if (eq (hm-size m) (map-size model)) (internal.valid m) false) false)
              false)))))))
(def hm-remove : (forall (k v) (-> k (HashMap k v) (! [st exn div] Unit))) (fn (k m) (match m ((HashMapOf ks r)
  (let ((t (internal.table m))) (match t ((TableOf live gone bits a) (let ((i (internal.where ks t k (internal.hash-with ks k))))
    (if (< i 0) unit
      (let ((done (array-set! i (SlotGone) a))) (ref-set! (TableOf (- live 1) (+ gone 1) bits a) r)))))))))))

(spec hm-size : (forall (k v) (-> (HashMap k v) (! [st exn div] Int)))
  (prop model (fn (kvs) (eq (hm-size (hm-from-list kvs)) (length (internal.model kvs))))))
(def hm-size : (forall (k v) (-> (HashMap k v) (! [st exn div] Int))) (fn (m) (match (internal.table m) ((TableOf live _ _ _) live))))

(spec hm-update : (forall (k v e) (-> (-> (Option v) (! e (Option v))) k (HashMap k v) (! [st exn div | e] Unit)))
  (prop model (fn (kvs k) (let ((kvs (internal.small kvs)) (k (% k 5))
                                (f (fn (o) (match o ((Some v) (if (> v 0) (Some (- v 1)) (None))) ((None) (Some 7))))))
    (let ((m (hm-from-list kvs))) (let ((done (hm-update f k m))) (eq (hm-to-sorted-list m) (map-to-list (map-update f k (map-from-list kvs))))))))))
(def hm-update : (forall (k v e) (-> (-> (Option v) (! e (Option v))) k (HashMap k v) (! [st exn div | e] Unit))) (fn (f k m)
  (match (f (hm-get k m)) ((None) (hm-remove k m)) ((Some v) (hm-put k v m)))))

(spec hm-to-list : (forall (k v) (-> (HashMap k v) (! [st exn div] (List (Pair k v)))))
  (prop model (fn (kvs) (eq (sort (hm-to-list (hm-from-list kvs))) (internal.model kvs)))))
(def hm-to-list : (forall (k v) (-> (HashMap k v) (! [st exn div] (List (Pair k v))))) (fn (m) (match (internal.table m) ((TableOf _ _ _ a)
  (let ((n (array-length a)))
    (fold (fn (acc i) (match (array-get (- (- n 1) i) a) ((SlotFull _ k v) (Cons (Pair k v) acc)) (_ acc))) (Nil) (range 0 n)))))))

(spec hm-to-sorted-list : (forall (k v) (-> (HashMap k v) (! [st exn div] (List (Pair k v)))))
  (prop model (fn (kvs) (eq (hm-to-sorted-list (hm-from-list kvs)) (internal.model kvs)))))
(def hm-to-sorted-list : (forall (k v) (-> (HashMap k v) (! [st exn div] (List (Pair k v))))) (fn (m)
  (sort-by (fn (p) (match p ((Pair k _) k))) (hm-to-list m))))

(spec hm-fold : (forall (k v b e) (-> (-> b k v (! e b)) b (HashMap k v) (! [st exn div | e] b)))
  (prop sum (fn (z kvs) (eq (hm-fold (fn (acc k v) (+ acc (- (* 3 k) v))) z (hm-from-list kvs))
                            (fold (fn (acc p) (match p ((Pair k v) (+ acc (- (* 3 k) v))))) z (internal.model kvs))))))
(def hm-fold : (forall (k v b e) (-> (-> b k v (! e b)) b (HashMap k v) (! [st exn div | e] b))) (fn (f acc m)
  (fold (fn (b p) (match p ((Pair k v) (f b k v)))) acc (hm-to-list m))))

(spec hm-from-list : (forall (k v) (-> (List (Pair k v)) (! [st exn div] (HashMap k v))))
  (prop later-wins (fn () (eq (hm-to-sorted-list (hm-from-list (Cons (Pair 1 1) (Cons (Pair 2 2) (Cons (Pair 1 3) (Nil))))))
                              (Cons (Pair 1 3) (Cons (Pair 2 2) (Nil))))))
  (prop model (fn (kvs) (eq (hm-to-sorted-list (hm-from-list kvs)) (internal.model kvs)))))
(def hm-from-list : (forall (k v) (-> (List (Pair k v)) (! [st exn div] (HashMap k v)))) (fn (kvs)
  (let ((m (hm-new))) (let ((done (fold (fn (u p) (match p ((Pair k v) (hm-put k v m)))) unit kvs))) m))))

(spec hm-clear : (forall (k v) (-> (HashMap k v) (! [st exn] Unit)))
  (prop empties (fn (kvs k v) (let ((m (hm-from-list (the (List (Pair Int Int)) kvs))))
    (let ((done (hm-clear m)))
      (if (if (eq (hm-size m) 0) (if (eq (internal.capacity m) 8) (internal.valid m) false) false)
          (let ((done (hm-put k v m))) (eq (hm-to-list m) (Cons (Pair k v) (Nil))))
          false))))))
(def hm-clear : (forall (k v) (-> (HashMap k v) (! [st exn] Unit))) (fn (m) (match m ((HashMapOf _ r) (ref-set! (internal.empty-table) r)))))

; ---------------------------------------------------------------- laws

; Runs generated operations on a map with keys ks and on a std.map in step (keys folded onto
; -7..7, so they repeat, tombstones pile up and get reused): after every operation the get of
; that key, the size and the sorted bindings agree.
(def internal.run-ops : (-> (Keys Int) (List Int) (! [st exn div] Bool)) (fn (ks xs)
  (let ((m (internal.new-with ks)))
    (match (fold (fn (acc x) (match acc ((Pair ok model)
              (let ((k (% x 8)) (c (% (abs x) 10)))
                (let ((model2 (cond
                         ((< c 5) (let ((done (hm-put k x m))) (map-put k x model)))
                         ((< c 8) (let ((done (hm-remove k m))) (map-remove k model)))
                         ((< c 9) model)
                         (else (let ((done (hm-clear m))) map-empty)))))
                  (Pair (if ok (if (if (eq (hm-get k m) (map-get k model2)) (internal.valid m) false)
                                   (if (eq (hm-size m) (map-size model2)) (eq (hm-to-sorted-list m) (map-to-list model2)) false)
                                   false) false)
                        model2))))))
            (Pair true map-empty) xs)
      ((Pair ok _) ok)))))
(law hm-agrees-with-map (fn (xs) (internal.run-ops internal.keys xs)))
; Every key hashes to one of two values: long probe chains through tombstones.
(law hm-agrees-under-collisions (fn (xs) (internal.run-ops (KeysOf (fn (x) (bit-and x 1)) (fn (a b) (eq a b))) xs)))
; n keys (up to 600) put, then every other one removed and put back: all found, the size right,
; the table valid.
(law hm-survives-resizing (fn (n) (let ((k (abs (% n 600))) (m (hm-new)))
  (let ((done (fold (fn (u i) (hm-put i (- 0 i) m)) unit (range 0 k))))
      (let ((done (fold (fn (u i) (hm-remove (* 2 i) m)) unit (range 0 (+ 1 (/ k 2))))))
      (let ((done (fold (fn (u i) (hm-put (* 2 i) i m)) unit (range 0 (+ 1 (/ k 2))))))
      (if (eq (hm-size m) (max k (+ 1 (* 2 (/ k 2)))))
          (if (internal.valid m)
              (all (fn (i) (eq (hm-get i m) (Some (if (eq (% i 2) 0) (/ i 2) (- 0 i))))) (range 0 k))
              false)
          false)))))))
; hm-fold folds a snapshot: f may change the map (here it removes every key) and still sees every
; binding once (its spec's f is pure).
(law hm-fold-folds-a-snapshot (fn (kvs) (let ((m (hm-from-list kvs)))
  (if (eq (hm-fold (fn (acc k v) (let ((done (hm-remove k m))) (+ acc 1))) 0 m) (length (internal.model kvs)))
      (eq (hm-size m) 0) false))))
; Keys of another type: Strings, which share no structure with the specs' Ints.
(law hm-string-keys (fn (s t) (let ((m (hm-from-list (Cons (Pair (the String s) 1) (Cons (Pair t 2) (Nil))))))
  (if (eq (hm-get s m) (Some (if (eq s t) 2 1)))
      (if (eq (hm-get t m) (Some 2)) (eq (hm-size m) (if (eq s t) 1 2)) false)
      false))))
