; std.heap: priority queues as leftist heaps. A heap holds its own order: heap-empty and
; heap-from-list order by compare, heap-empty-by and heap-from-list-by by a given comparison, and
; every other operation uses the heap's stored order (heap-merge the first heap's, except that
; merging into an empty heap gives the other heap's order). Insert and pop are O(log n), and
; merge too when both heaps order by compare (else it is linear in the second heap); peek and
; size are O(1) worst case. Subject last (S1): the element first, the heap last; heap-merge takes
; two heaps of the same type and keeps its natural order.
(namespace std.heap)
(use std.list)
(use std.option)

; Opaque (L1): only std.heap builds or takes apart a heap. Generated heaps come from
; heap-from-list (so they are compare-ordered), and eq/compare/hash/show see heap-to-sorted, the
; elements in the heap's own pop order (a heap shows as (heap-from-list …); N5a A19).
; A tree node: rank (1 + the right child's rank), element, left, right; rank left >= rank right.
(data (HeapTree a) (opaque) (HeapLeaf) (HeapNode Int a (HeapTree a) (HeapTree a)))
; A heap's order: compare, or a given comparison ((cmp x y) < 0: x pops first). The tag tells
; heap-merge when two heaps share an order (closures cannot be compared; N5a A29).
(data (HeapOrder a) (opaque) (ByCompare) (ByFn (-> a (! [] (-> a (! [] Int))))))
; The order, the size and the tree.
(data (Heap a) (opaque) (generate-via heap-from-list) (canonical-via heap-to-sorted)
  (HeapOf (HeapOrder a) Int (HeapTree a)))

; ---------------------------------------------------------------- the tree

; The length of a tree's right spine: 0 for a leaf, else the stored rank.
(def internal.rank : (forall (a) (-> (HeapTree a) (! [] Int))) (fn (t) (match t ((HeapLeaf) 0) ((HeapNode r _ _ _) r))))

; A node with root x over a and b, the higher-ranked on the left (the leftist smart constructor).
(spec internal.node : (forall (a) (-> a (HeapTree a) (HeapTree a) (! [] (HeapTree a))))
  ; the stored rank is 1 + the right child's, and the right child is the lower-ranked; a stays
  ; on the left unless b outranks it.
  (prop ranks (fn (xs ys) (let ((a (internal.tree (heap-from-list xs))) (b (internal.tree (heap-from-list ys))))
    (match (internal.node 0 a b) ((HeapLeaf) false) ((HeapNode r _ l rt)
      (if (eq r (+ 1 (internal.rank rt)))
        (if (>= (internal.rank l) (internal.rank rt))
          (if (>= (internal.rank a) (internal.rank b))
            (if (eq (internal.shape l) (internal.shape a)) (eq (internal.shape rt) (internal.shape b)) false)
            (if (eq (internal.shape l) (internal.shape b)) (eq (internal.shape rt) (internal.shape a)) false))
          false)
        false))))))
  (prop examples (fn () (let ((one (internal.node 5 (HeapLeaf) (HeapLeaf))))
    (if (eq (internal.rank one) 1)
      (if (eq (internal.rank (internal.node 3 one (HeapLeaf))) 1)
        (match (internal.node 3 (HeapLeaf) one) ((HeapLeaf) false) ((HeapNode r x l rt)
          (if (eq r 1) (if (eq x 3) (if (eq (internal.count l) 1) (eq (internal.count rt) 0) false) false) false)))
        false)
      false)))))
(def internal.node : (forall (a) (-> a (HeapTree a) (HeapTree a) (! [] (HeapTree a)))) (fn (x a b)
  (if (>= (internal.rank a) (internal.rank b))
    (HeapNode (+ (internal.rank b) 1) x a b)
    (HeapNode (+ (internal.rank a) 1) x b a))))

; The two trees as one, under cmp: the smaller root stays on top and the merge goes down its right
; spine, which is O(log n) long in a leftist tree.
; total: each call drops the root of one of the two trees, so the sum of their sizes shrinks.
(def internal.merge : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (HeapTree a) (HeapTree a) (! [div] (HeapTree a)))) (fn (cmp s t)
  (match s ((HeapLeaf) t)
    ((HeapNode _ x sl sr) (match t ((HeapLeaf) s)
      ((HeapNode _ y tl tr) (if (<= (cmp x y) 0)
        (internal.node x sl (internal.merge cmp sr t))
        (internal.node y tl (internal.merge cmp s tr)))))))))
(assume-total internal.merge)

; The tree's elements, pre-order, onto acc.
(def internal.elements : (forall (a) (-> (HeapTree a) (List a) (! [] (List a)))) (fn (t acc)
  (match t ((HeapLeaf) acc) ((HeapNode _ x l r) (Cons x (internal.elements l (internal.elements r acc)))))))
; One level of a bottom-up build: (a b c d e) -> (ab cd e), each pair merged under cmp.
(spec internal.pairs : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (List (HeapTree a)) (! [] (List (HeapTree a)))))
  (prop half (fn (xs) (let ((n (length xs)) (m (length (internal.pairs internal.by-compare (map internal.single xs)))))
    (if (eq (+ m m) n) true (eq (- (+ m m) 1) n)))))
  (prop keeps (fn (xs ys) (let ((ts (internal.pairs internal.by-compare (Cons (internal.tree (heap-from-list xs)) (map internal.single ys)))))
    (if (all (fn (t) (internal.tree-ok internal.by-compare t)) ts)
      (eq (sort (fold (fn (acc t) (internal.elements t acc)) (Nil) ts)) (sort (append xs ys)))
      false)))))
(def internal.pairs : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (List (HeapTree a)) (! [] (List (HeapTree a))))) (fn (cmp ts)
  (match ts ((Nil) ts)
    ((Cons a r) (match r ((Nil) ts) ((Cons b rest) (Cons (internal.merge cmp a b) (internal.pairs cmp rest))))))))
; The trees as one: pairs until one is left. Level k merges trees of about 2^k elements, so the
; whole build is O(m) for m elements (the sum of k m / 2^k).
; total: pairs maps a list of two or more to one of ceil(n/2) < n.
(def internal.merge-all : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (List (HeapTree a)) (! [div] (HeapTree a)))) (fn (cmp ts)
  (match ts ((Nil) (HeapLeaf))
    ((Cons t r) (match r ((Nil) t) ((Cons _ _) (internal.merge-all cmp (internal.pairs cmp ts))))))))
(assume-total internal.merge-all)
; A one-element tree.
(def internal.single : (forall (a) (-> a (! [] (HeapTree a)))) (fn (x) (HeapNode 1 x (HeapLeaf) (HeapLeaf))))
; t's elements as a tree ordered by cmp, in O(m): the elements as one-element trees, merged
; bottom-up.
(spec internal.rebuild : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (HeapTree a) (! [] (HeapTree a))))
  (prop valid (fn (xs) (let ((t (internal.rebuild (fn (a b) (compare b a)) (internal.tree (heap-from-list xs)))))
    (if (internal.tree-ok (fn (a b) (compare b a)) t)
      (eq (sort (internal.elements t (Nil))) (sort xs))
      false))))
  (prop empty (fn () (eq (internal.count (internal.rebuild internal.by-compare (the (HeapTree Int) (HeapLeaf)))) 0))))
(def internal.rebuild : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (HeapTree a) (! [] (HeapTree a)))) (fn (cmp t)
  (internal.merge-all cmp (map internal.single (internal.elements t (Nil))))))

; ---------------------------------------------------------------- the invariant

; The number of elements in a tree.
(def internal.count : (forall (a) (-> (HeapTree a) (! [] Int))) (fn (t)
  (match t ((HeapLeaf) 0) ((HeapNode _ _ l r) (+ 1 (+ (internal.count l) (internal.count r)))))))
; Whether t is empty or its root does not come before x under cmp.
(def internal.below : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) a (HeapTree a) (! [] Bool))) (fn (cmp x t)
  (match t ((HeapLeaf) true) ((HeapNode _ y _ _) (<= (cmp x y) 0)))))
; Every node's rank is 1 + its right child's, its left child's rank is at least its right
; child's, and no child's root comes before its parent under cmp.
(def internal.tree-ok : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (HeapTree a) (! [] Bool))) (fn (cmp t)
  (match t ((HeapLeaf) true)
    ((HeapNode r x l rt)
      (if (eq r (+ 1 (internal.rank rt)))
        (if (>= (internal.rank l) (internal.rank rt))
          (if (internal.below cmp x l)
            (if (internal.below cmp x rt) (if (internal.tree-ok cmp l) (internal.tree-ok cmp rt) false) false)
            false)
          false)
        false)))))
; The tree is leftist with the right ranks and heap-ordered under the stored order, and the
; stored size is its node count.
(def internal.valid : (forall (a) (-> (Heap a) (! [] Bool))) (fn (h)
  (match h ((HeapOf o n t) (if (eq n (internal.count t)) (internal.tree-ok (internal.cmp-of o) t) false)))))
; The tree's ranks and elements, pre-order: two trees with the same shape are equal.
(def internal.shape : (forall (a) (-> (HeapTree a) (! [] (List (Pair Int a))))) (fn (t)
  (match t ((HeapLeaf) (Nil)) ((HeapNode r x l rt) (Cons (Pair r x) (append (internal.shape l) (internal.shape rt)))))))
; The tree, for the properties.
(def internal.tree : (forall (a) (-> (Heap a) (! [] (HeapTree a)))) (fn (h) (match h ((HeapOf _ _ t) t))))

; ---------------------------------------------------------------- building

(spec heap-empty : (forall (a) (Heap a))
  (prop empty (fn () (if (eq (heap-size (the (Heap Int) heap-empty)) 0) (eq (heap-peek-min (the (Heap Int) heap-empty)) (None)) false)))
  (prop valid (fn () (internal.valid (the (Heap Int) heap-empty))))
  (prop ascending (fn (xs) (eq (heap-to-sorted (fold internal.inserted (the (Heap Int) heap-empty) xs)) (sort xs)))))
; compare, in the order's curried type.
(spec internal.by-compare : (forall (a) (-> a (! [] (-> a (! [] Int)))))
  ; smaller first: negative when x < y, positive when x > y, 0 when equal.
  (prop ascending (fn (x y) (let ((c (internal.by-compare x y)))
    (if (< x y) (< c 0) (if (> x y) (> c 0) (eq c 0)))))))
(def internal.by-compare : (forall (a) (-> a (! [] (-> a (! [] Int))))) (fn (x y) (compare x y)))
; The comparison an order stands for.
(spec internal.cmp-of : (forall (a) (-> (HeapOrder a) (! [] (-> a (! [] (-> a (! [] Int)))))))
  (prop compare (fn (x y) (eq ((internal.cmp-of (ByCompare)) x y) (compare x y))))
  (prop given (fn (x y) (eq ((internal.cmp-of (ByFn (fn (a b) (compare b a)))) x y) (compare y x)))))
(def internal.cmp-of : (forall (a) (-> (HeapOrder a) (! [] (-> a (! [] (-> a (! [] Int))))))) (fn (o)
  (match o ((ByCompare) internal.by-compare) ((ByFn f) f))))
; Whether both orders are compare, so the trees can be merged as they are.
(spec internal.same-order : (forall (a) (-> (HeapOrder a) (HeapOrder a) (! [] Bool)))
  (prop examples (fn () (let ((c (the (HeapOrder Int) (ByCompare))) (f (the (HeapOrder Int) (ByFn internal.by-compare))))
    (if (internal.same-order c c)
      (if (internal.same-order c f) false (if (internal.same-order f c) false (not (internal.same-order f f))))
      false)))))
(def internal.same-order : (forall (a) (-> (HeapOrder a) (HeapOrder a) (! [] Bool))) (fn (o p)
  (match o ((ByFn _) false) ((ByCompare) (match p ((ByCompare) true) ((ByFn _) false))))))
(def heap-empty : (forall (a) (Heap a)) (HeapOf (ByCompare) 0 (HeapLeaf)))

(spec heap-empty-by : (forall (a) (-> (-> a a (! [] Int)) (! [] (Heap a))))
  (prop uses-the-order (fn (xs) (eq (heap-to-sorted (fold internal.inserted (heap-empty-by (fn (a b) (compare b a))) xs)) (reverse (sort xs)))))
  (prop empty (fn () (let ((h (heap-empty-by (fn (a b) (compare b a)))))
    (if (eq (heap-size h) 0) (if (eq (heap-peek-min h) (None)) (internal.valid h) false) false)))))
(def heap-empty-by : (forall (a) (-> (-> a a (! [] Int)) (! [] (Heap a)))) (fn (cmp) (HeapOf (ByFn cmp) 0 (HeapLeaf))))

(spec heap-insert : (forall (a) (-> a (Heap a) (! [] (Heap a))))
  (prop adds (fn (xs x) (eq (heap-to-sorted (heap-insert x (heap-from-list xs))) (sort (Cons x xs)))))
  (prop valid (fn (h x) (internal.valid (heap-insert x h))))     ; h generated via heap-from-list (A18)
  ; into merged and popped shapes too, which heap-from-list does not build.
  (prop valid-built (fn (xs ys k x) (internal.valid (heap-insert x (internal.built xs ys k)))))
  (prop adds-built (fn (xs ys k x) (eq (heap-to-sorted (heap-insert x (internal.built xs ys k)))
                                       (sort (Cons x (drop (bit-and k 7) (sort (append xs ys))))))))
  (prop size (fn (h x) (eq (heap-size (heap-insert x h)) (+ 1 (heap-size h)))))
  (prop by-order (fn (xs x) (eq (heap-to-sorted (heap-insert x (heap-from-list-by (fn (a b) (compare b a)) xs))) (reverse (sort (Cons x xs)))))))
(def heap-insert : (forall (a) (-> a (Heap a) (! [] (Heap a)))) (fn (x h)
  (match h ((HeapOf o n t) (HeapOf o (+ n 1) (internal.merge (internal.cmp-of o) (HeapNode 1 x (HeapLeaf) (HeapLeaf)) t))))))

; The fold callback (fold keeps its (acc x) callback, S1 J11).
(def internal.inserted : (forall (a) (-> (Heap a) a (! [] (Heap a)))) (fn (h x) (heap-insert x h)))

(spec heap-from-list : (forall (a) (-> (List a) (! [] (Heap a))))
  (prop size (fn (xs) (eq (heap-size (heap-from-list xs)) (length xs))))
  (prop valid (fn (xs) (internal.valid (heap-from-list xs))))
  (prop sorts (fn (xs) (eq (heap-to-sorted (heap-from-list xs)) (sort xs))))
  ; descending inserts build a left chain: every new element becomes the root, over the old tree.
  (prop left-chain (fn () (let ((h (heap-from-list (Cons 3 (Cons 2 (Cons 1 (Nil)))))))
    (if (internal.valid h)
      (eq (internal.shape (internal.tree h)) (Cons (Pair 1 1) (Cons (Pair 1 2) (Cons (Pair 1 3) (Nil)))))
      false)))))
(def heap-from-list : (forall (a) (-> (List a) (! [] (Heap a)))) (fn (xs) (fold internal.inserted heap-empty xs)))

(spec heap-from-list-by : (forall (a) (-> (-> a a (! [] Int)) (List a) (! [] (Heap a))))
  ; ordered by a key, ties in any order: the keys come out sorted, and the elements are xs's.
  (prop by-key (fn (xs) (let ((key (fn (x) (bit-and x 7))) (out (heap-to-sorted (heap-from-list-by (fn (a b) (compare (bit-and a 7) (bit-and b 7))) xs))))
    (if (eq (map key out) (sort (map key xs))) (eq (sort out) (sort xs)) false))))
  (prop valid (fn (xs) (internal.valid (heap-from-list-by (fn (a b) (compare b a)) xs))))
  (prop size (fn (xs) (eq (heap-size (heap-from-list-by (fn (a b) (compare b a)) xs)) (length xs)))))
(def heap-from-list-by : (forall (a) (-> (-> a a (! [] Int)) (List a) (! [] (Heap a)))) (fn (cmp xs)
  (fold internal.inserted (heap-empty-by cmp) xs)))

(spec heap-merge : (forall (a) (-> (Heap a) (Heap a) (! [] (Heap a))))
  (prop multiset (fn (xs ys) (eq (heap-to-sorted (heap-merge (heap-from-list xs) (heap-from-list ys))) (sort (append xs ys)))))
  (prop size (fn (xs ys) (eq (heap-size (heap-merge (heap-from-list xs) (heap-from-list ys))) (+ (length xs) (length ys)))))
  (prop first-order (fn (xs ys) (eq (heap-to-sorted (heap-merge (heap-from-list-by (fn (a b) (compare b a)) xs) (heap-from-list-by (fn (a b) (compare b a)) ys)))
                                    (reverse (sort (append xs ys))))))
  ; merged and popped shapes, both ways round.
  (prop valid (fn (xs ys k zs) (let ((h (internal.built xs ys k)) (g (heap-from-list zs)))
    (if (internal.valid (heap-merge h g)) (internal.valid (heap-merge g h)) false))))
  (prop sizes (fn (xs ys k zs) (let ((h (internal.built xs ys k)) (g (heap-from-list zs)))
    (eq (heap-size (heap-merge g h)) (+ (heap-size g) (heap-size h))))))
  ; different orders, both ways round: the result is valid, has both heaps' elements and pops
  ; in the first heap's order (the second heap's when the first is empty).
  (prop mixed-orders (fn (xs ys k) (let ((up (heap-from-list xs)) (down (internal.popped (bit-and k 3) (heap-from-list-by (fn (a b) (compare b a)) ys)))
      (all-up (sort (append xs (drop (bit-and k 3) (reverse (sort ys)))))))
    (let ((a (heap-merge down up)) (b (heap-merge up down)))
      (if (if (internal.valid a) (internal.valid b) false)
        (if (eq (heap-to-sorted a) (if (eq (heap-size down) 0) all-up (reverse all-up)))
          (eq (heap-to-sorted b) (if (eq xs (Nil)) (reverse all-up) all-up))
          false)
        false)))))
  ; an empty first heap gives the second heap back, order and all.
  (prop empty-first (fn (xs) (eq (heap-to-sorted (heap-merge (the (Heap Int) heap-empty) (heap-from-list-by (fn (a b) (compare b a)) xs)))
                                 (reverse (sort xs)))))
  ; compare-ordered heaps merge their trees as they are (the O(log n) path).
  (prop fast (fn (xs ys) (let ((h (heap-from-list xs)) (g (heap-from-list ys)))
    (eq (internal.shape (internal.tree (heap-merge h g)))
        (internal.shape (internal.merge internal.by-compare (internal.tree h) (internal.tree g))))))))
; An empty first heap gives back the second. Two compare-ordered heaps merge in O(log n);
; otherwise the second heap's elements are rebuilt under the first heap's order (O(m)) first.
(def heap-merge : (forall (a) (-> (Heap a) (Heap a) (! [] (Heap a)))) (fn (h1 h2)
  (match h1 ((HeapOf o n t) (match h2 ((HeapOf p m u)
    (match t ((HeapLeaf) h2)
      ((HeapNode _ _ _ _) (let ((c (internal.cmp-of o)))
        (HeapOf o (+ n m) (internal.merge c t (if (internal.same-order o p) u (internal.rebuild c u)))))))))))))

; ---------------------------------------------------------------- viewing and popping

(spec heap-peek-min : (forall (a) (-> (Heap a) (! [] (Option a))))
  (prop is-first (fn (xs) (eq (heap-peek-min (heap-from-list xs)) (match (sort xs) ((Nil) (None)) ((Cons m _) (Some m))))))
  (prop is-pop (fn (xs ys k) (let ((h (internal.built xs ys k)))
    (eq (heap-peek-min h) (option-map (fn (p) (match p ((Pair x _) x))) (heap-pop-min h))))))
  (prop by-order (fn (xs) (eq (heap-peek-min (heap-from-list-by (fn (a b) (compare b a)) xs)) (match (reverse (sort xs)) ((Nil) (None)) ((Cons m _) (Some m)))))))
; O(1) worst case: the root.
(def heap-peek-min : (forall (a) (-> (Heap a) (! [] (Option a)))) (fn (h)
  (match h ((HeapOf _ _ t) (match t ((HeapLeaf) (None)) ((HeapNode _ x _ _) (Some x)))))))

(spec heap-pop-min : (forall (a) (-> (Heap a) (! [] (Option (Pair a (Heap a))))))
  (prop is-min (fn (xs) (match (heap-pop-min (heap-from-list xs))
    ((None) (eq xs (Nil)))
    ((Some (Pair m h)) (if (all (fn (x) (<= m x)) xs) (eq (heap-to-sorted h) (drop 1 (sort xs))) false)))))
  ; from merged and popped shapes too.
  (prop valid (fn (xs ys k) (match (heap-pop-min (internal.built xs ys k)) ((None) true) ((Some (Pair _ h)) (internal.valid h)))))
  (prop rest (fn (xs ys k) (let ((s (drop (bit-and k 7) (sort (append xs ys)))))
    (eq (option-map (fn (p) (match p ((Pair x h) (Pair x (heap-to-sorted h))))) (heap-pop-min (internal.built xs ys k)))
        (match s ((Nil) (None)) ((Cons x r) (Some (Pair x r))))))))
  (prop size (fn (xs ys k) (let ((h (internal.built xs ys k)))
    (match (heap-pop-min h) ((None) (eq (heap-size h) 0)) ((Some (Pair _ g)) (eq (heap-size g) (- (heap-size h) 1)))))))
  (prop by-order (fn (xs) (match (heap-pop-min (heap-from-list-by (fn (a b) (compare b a)) xs))
    ((None) (eq xs (Nil)))
    ((Some (Pair m h)) (if (all (fn (x) (>= m x)) xs) (eq (heap-to-sorted h) (drop 1 (reverse (sort xs)))) false))))))
(def heap-pop-min : (forall (a) (-> (Heap a) (! [] (Option (Pair a (Heap a)))))) (fn (h)
  (match h ((HeapOf c n t) (match t ((HeapLeaf) (None))
    ((HeapNode _ x l r) (Some (Pair x (HeapOf c (- n 1) (internal.merge (internal.cmp-of c) l r))))))))))

(spec heap-size : (forall (a) (-> (Heap a) (! [] Int)))
  (prop built (fn (xs ys k) (eq (heap-size (internal.built xs ys k)) (length (drop (bit-and k 7) (append xs ys))))))
  (prop is-count (fn (h) (eq (heap-size h) (length (heap-to-sorted h))))))
; O(1) worst case: the stored size.
(def heap-size : (forall (a) (-> (Heap a) (! [] Int))) (fn (h) (match h ((HeapOf _ n _) n))))

(spec heap-to-sorted : (forall (a) (-> (Heap a) (! [] (List a))))
  (prop built (fn (xs ys k) (eq (heap-to-sorted (internal.built xs ys k)) (drop (bit-and k 7) (sort (append xs ys))))))
  (prop empty (fn () (eq (heap-to-sorted (the (Heap Int) heap-empty)) (Nil)))))
; The pops in order: a fold over (range 0 (heap-size h)). O(n log n).
(def heap-to-sorted : (forall (a) (-> (Heap a) (! [] (List a)))) (fn (h)
  (match (fold (fn (acc _) (match acc ((Pair out g) (match (heap-pop-min g)
      ((Some (Pair x g2)) (Pair (Cons x out) g2))
      ; unreachable: the fold runs (heap-size h) times and each pop removes one element.
      ((None) acc)))))
    (Pair (Nil) h) (range 0 (heap-size h)))
    ((Pair out _) (reverse out)))))

; ---------------------------------------------------------------- laws

; h popped k times (fewer if it runs out).
(def internal.popped : (forall (a) (-> Int (Heap a) (! [] (Heap a)))) (fn (k h)
  (fold (fn (g _) (match (heap-pop-min g) ((None) g) ((Some (Pair _ g2)) g2))) h (range 0 k))))
; A heap for the properties: xs's heap merged with a left chain of ys (inserted largest first),
; then popped (bit-and k 7) times, so it reaches shapes that heap-from-list's inserts of
; generated lists rarely build. Its elements: (drop (bit-and k 7) (sort (append xs ys))).
(def internal.built : (forall (a) (-> (List a) (List a) Int (! [] (Heap a)))) (fn (xs ys k)
  (internal.popped (bit-and k 7) (heap-merge (heap-from-list xs) (heap-from-list (reverse (sort ys)))))))

; Inserts xs one at a time into e, merges in ys inserted into f, then pops k times; true if the
; heap is valid after every step and the pops of what is left are want.
(def internal.valid-all : (-> (Heap Int) (Heap Int) (List Int) (List Int) Int (List Int) (! [] Bool)) (fn (e f xs ys k want)
  (match (fold (fn (acc x) (match acc ((Pair ok h) (let ((h2 (heap-insert x h))) (Pair (if ok (internal.valid h2) false) h2)))))
           (Pair true e) xs)
    ((Pair ok h) (let ((m (heap-merge h (fold internal.inserted f ys))))
      (if (if ok (internal.valid m) false)
        (match (fold (fn (acc _) (match acc ((Pair ok2 g) (match (heap-pop-min g) ((None) acc)
                 ((Some (Pair _ g2)) (Pair (if ok2 (internal.valid g2) false) g2))))))
               (Pair true m) (range 0 k))
          ((Pair ok2 g) (if ok2 (eq (heap-to-sorted g) want) false)))
        false))))))
; Inserts, a merge and up to 7 pops keep the heap valid and its elements right, under compare,
; under its reverse, and merging either into the other (an empty first heap gives the second's
; order).
(law ops-stay-valid (fn (xs ys k) (let ((j (bit-and k 7)) (up (sort (append xs ys))) (down (reverse (sort (append xs ys))))
    (asc (the (Heap Int) heap-empty)) (desc (heap-empty-by (fn (a b) (compare b a)))))
  (if (internal.valid-all asc asc xs ys j (drop j up))
    (if (internal.valid-all desc desc xs ys j (drop j down))
      (if (internal.valid-all desc asc xs ys j (drop j (if (eq xs (Nil)) up down)))
        (internal.valid-all asc desc xs ys j (drop j (if (eq xs (Nil)) down up)))
        false)
      false)
    false))))
