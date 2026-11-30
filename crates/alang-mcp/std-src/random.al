; std.random: pure, splittable pseudo-random generators: SplitMix64 (Steele, Lea, Flood 2014)
; with every constant reduced to 63 bits, so all the arithmetic is alang's wrapping 63-bit Int.
; A Gen is a state; each draw returns a value and the next Gen, which the caller threads on.
; The state steps by gamma (odd, so the period is 2^63) and each output is mix(state), a
; bijection of 63-bit values: within 2^63 draws a stream never repeats an output. Not for
; cryptography, and this 63-bit variant has not been through PractRand or BigCrush (SplitMix64
; itself passes BigCrush). Subject last (S1): bounds and lists first, the Gen last.
(namespace std.random)
(use std.list)
(use std.int)

; Opaque (L1): only std.random builds or takes apart a Gen; generated Gens come from
; random-from-seed, and eq/compare/hash/show see the state (a Gen shows as (random-from-seed N)).
(data Gen (opaque) (generate-via random-from-seed) (canonical-via internal.state) (GenState Int))

; ---------------------------------------------------------------- the generator

; The canonical view: the state.
(def internal.state : (-> Gen (! [] Int)) (fn (g) (match g ((GenState s) s))))
; 0x4F1BBCDCBFA53E0B: SplitMix64's 0x9E3779B97F4A7C15 >> 1, made odd (2^63 / phi).
(def internal.gamma : Int -3523014627193176565)
; 0xBF58476D1CE4E5B9 and 0x94D049BB133111EB with the top bit dropped (both odd).
(def internal.m1 : Int 4564476756301768121)
(def internal.m2 : Int 1499779743744070123)
; 2^62 - 1, the largest Int.
(def internal.int-max : Int 4611686018427387903)

; SplitMix64's finaliser on 63 bits: xor-shifts and odd multiplications, each a bijection.
(spec internal.mix : (-> Int (! [exn] Int))
  (prop zero (fn () (eq (internal.mix 0) 0)))
  (prop vectors (fn () (eq (map internal.mix (Cons 1 (Cons -1 (Cons -3523014627193176565 (Cons 4611686018427387903
      (Cons -4611686018427387904 (Cons 123456789 (Nil))))))))
    (Cons 2558316640067307269 (Cons -2708867903416574275 (Cons -3770609173976601753 (Cons 3257252066719100766
      (Cons 1360429390938723525 (Cons 2678980445887905728 (Nil)))))))))))
(def internal.mix : (-> Int (! [exn] Int)) (fn (z0)
  (let ((z1 (* (bit-xor z0 (shift-right-logical 30 z0)) internal.m1)))
    (let ((z2 (* (bit-xor z1 (shift-right-logical 27 z1)) internal.m2)))
      (bit-xor z2 (shift-right-logical 31 z2))))))

; One raw 63-bit draw and the next generator.
(spec internal.next : (-> Gen (! [exn] (Pair Int Gen)))
  (prop steps-by-gamma (fn (g) (match (internal.next g) ((Pair _ h)
    (eq (- (internal.state h) (internal.state g)) -3523014627193176565)))))
  (prop vector (fn () (eq (internal.next (random-from-seed 0))
    (Pair -3770609173976601753 (random-from-seed -3523014627193176565))))))
(def internal.next : (-> Gen (! [exn] (Pair Int Gen))) (fn (g)
  (match g ((GenState s) (let ((t (+ s internal.gamma))) (Pair (internal.mix t) (GenState t)))))))

(spec random-from-seed : (-> Int (! [] Gen))
  (prop seed-0 (fn () (eq (internal.ints (random-from-seed 0) 4)
    (Cons -3770609173976601753 (Cons 1097491722282735498 (Cons 2562381205351989919 (Cons 916244348587400354 (Nil))))))))
  (prop seed-1 (fn () (eq (internal.ints (random-from-seed 1) 4)
    (Cons 3979477524527301989 (Cons -2284564543842837636 (Cons 519671533888935843 (Cons 15007075787069225 (Nil))))))))
  (prop seed-minus-1 (fn () (eq (internal.ints (random-from-seed -1) 4)
    (Cons -1076267828525472041 (Cons 1517046713075839355 (Cons -3729580412784137833 (Cons 4533873169916685415 (Nil))))))))
  (prop seed-42 (fn () (eq (internal.ints (random-from-seed 42) 4)
    (Cons 2250502375109241728 (Cons -1188225225203281150 (Cons 1685061366284591978 (Cons 1222792136034574626 (Nil))))))))
  (prop seeds-differ (fn (s) (not (eq (internal.ints (random-from-seed s) 1) (internal.ints (random-from-seed (+ s 1)) 1))))))
(def random-from-seed : (-> Int (! [] Gen)) (fn (seed) (GenState seed)))

; ---------------------------------------------------------------- uniform ints

; The largest u in [0, 2^62) such that u + 1 is a multiple of n (for n in 1..=2^62-1): draws
; whose top 62 bits are at most this are taken mod n with no bias.
(spec internal.limit : (-> Int (! [exn] Int))
  (prop multiple (fn (k) (let ((x (bit-and k 4611686018427387903)))
    (let ((n (if (< x 4611686018427387903) (+ x 1) x)))
      (let ((l (internal.limit n)))
      (if (if (<= 0 (- 4611686018427387903 l)) (< (- 4611686018427387903 l) n) false)
          (eq (% (- l (- n 1)) n) 0) false))))))
  (prop examples (fn () (eq (map internal.limit (Cons 1 (Cons 2 (Cons 3 (Cons 10 (Cons 2305843009213693953
      (Cons 3458764513820540928 (Cons 4611686018427387903 (Nil)))))))))
    (Cons 4611686018427387903 (Cons 4611686018427387903 (Cons 4611686018427387902 (Cons 4611686018427387899
      (Cons 2305843009213693952 (Cons 3458764513820540927 (Cons 4611686018427387902 (Nil))))))))))))
(def internal.limit : (-> Int (! [exn] Int)) (fn (n)
  (- internal.int-max (% (+ (% internal.int-max n) 1) n))))

; Uniform in lo..lo+n-1 from the draw's top 62 bits u in [0, 2^62), accepting u <= limit.
(spec internal.draw-below : (-> Gen Int Int Int (! [exn] (Pair Int Gen)))
  (prop in-range (fn (g lo k) (let ((n (+ 1 (bit-and k 1023))) (a (bit-and lo 1048575)))
    (match (internal.draw-below g a n (internal.limit n)) ((Pair x _) (if (<= a x) (< x (+ a n)) false))))))
  (prop vector (fn () (match (internal.draw-below (random-from-seed 0) 0 10 (internal.limit 10)) ((Pair x _) (eq x 7)))))
  ; seed 0's first draw has u = 2726381431439087027: accepted at that limit, refused just below.
  (prop at-limit (fn () (if (eq (internal.draw-below (random-from-seed 0) 0 10 2726381431439087027)
                                (Pair 7 (random-from-seed -3523014627193176565)))
    (eq (internal.draw-below (random-from-seed 0) 0 10 2726381431439087026)
        (Pair 9 (random-from-seed 2177342782468422678))) false)))
  ; its draws have u = 2726381431439087027, 548745861141367749, 1281190602675994959 and
  ; 458122174293700177: at a limit just below the second, the fourth is the first accepted.
  (prop redraws-keep-the-limit (fn () (match (internal.draw-below (random-from-seed 0) 0 10 548745861141367748)
    ((Pair x h) (if (eq x 7) (eq h (random-from-seed 4354685564936845356)) false))))))
(def internal.draw-below : (-> Gen Int Int Int (! [exn div] (Pair Int Gen))) (fn (g lo n limit)
  (match (internal.next g) ((Pair v g2)
    (let ((u (shift-right-logical 1 v)))
      (if (<= u limit) (Pair (+ lo (% u n)) g2) (internal.draw-below g2 lo n limit)))))))
(assume-total internal.draw-below)

; A whole 63-bit draw, accepted when it lies in [lo, hi] (used when hi - lo >= 2^62 - 1, so
; at least half of all draws are accepted).
(spec internal.draw-within : (-> Gen Int Int (! [exn] (Pair Int Gen)))
  (prop in-range (fn (g a) (let ((lo (- 0 (bit-and a 4611686018427387903))))
    (match (internal.draw-within g lo (+ lo 4611686018427387903)) ((Pair x _)
      (if (<= lo x) (<= x (+ lo 4611686018427387903)) false))))))
  ; seed 0's first draw is -3770609173976601753 and seed 1's 3979477524527301989: each is
  ; accepted at a bound equal to it and refused at a bound one past it.
  (prop at-lo (fn () (if (eq (internal.draw-within (random-from-seed 0) -3770609173976601753 4611686018427387903)
                             (Pair -3770609173976601753 (random-from-seed -3523014627193176565)))
    (match (internal.draw-within (random-from-seed 0) -3770609173976601752 4611686018427387903)
      ((Pair x _) (eq x 1097491722282735498))) false)))
  (prop at-hi (fn () (if (match (internal.draw-within (random-from-seed 1) -4611686018427387904 3979477524527301989)
                              ((Pair x _) (eq x 3979477524527301989)))
    (match (internal.draw-within (random-from-seed 1) -4611686018427387904 3979477524527301988)
      ((Pair x _) (eq x -2284564543842837636))) false))))
(def internal.draw-within : (-> Gen Int Int (! [exn div] (Pair Int Gen))) (fn (g lo hi)
  (match (internal.next g) ((Pair v g2)
    (if (if (<= lo v) (<= v hi) false) (Pair v g2) (internal.draw-within g2 lo hi))))))
(assume-total internal.draw-within)

; k successive draws by draw, threading the Gen through.
(def internal.draws : (forall (a) (-> (-> Gen (! [exn] (Pair a Gen))) Gen Int (! [exn] (List a)))) (fn (draw g k)
  (match (fold (fn (acc _) (match acc ((Pair out h) (match (draw h) ((Pair v h2) (Pair (Cons v out) h2))))))
    (Pair (Nil) g) (range 0 k))
    ((Pair out _) (reverse out)))))
; k raw draws through random-int's full range (draw-within accepts every value).
(def internal.ints : (-> Gen Int (! [exn] (List Int))) (fn (g k)
  (internal.draws (fn (h) (random-int -4611686018427387904 4611686018427387903 h)) g k)))

; Counts of 0, 1, 2 and 3 among draws of (random-int 0 3), and the Gen after them.
(data internal.Tally (internal.Tally Int Int Int Int Gen))
(def internal.bump : (-> internal.Tally Int Gen (! [] internal.Tally)) (fn (t x g) (match t ((internal.Tally a b c d _)
  (if (< x 2) (if (eq x 0) (internal.Tally (+ a 1) b c d g) (internal.Tally a (+ b 1) c d g))
              (if (eq x 2) (internal.Tally a b (+ c 1) d g) (internal.Tally a b c (+ d 1) g)))))))
(def internal.tally : (-> Gen Int (! [exn] internal.Tally)) (fn (g k)
  (fold (fn (t _) (match t ((internal.Tally _ _ _ _ h)
    (match (random-int 0 3 h) ((Pair x h2) (internal.bump t x h2))))))
    (internal.Tally 0 0 0 0 g) (range 0 k))))

(spec random-int : (-> Int Int Gen (! [exn] (Pair Int Gen)))
  ; spans of 2^62 - 1 or more, which generated bounds rarely make: the draw-within branch.
  (prop wide-in-range (fn (g a b) (let ((lo (- -4611686018427387904 (- 0 (bit-and a 1023)))) (hi (- 4611686018427387903 (bit-and b 1023))))
    (match (random-int lo hi g) ((Pair x _) (if (<= lo x) (<= x hi) false))))))
  (prop in-range (fn (g a b) (match (random-int a b g) ((Pair x _)
    (if (<= a b) (if (<= a x) (<= x b) false) (if (<= b x) (<= x a) false))))))
  (prop singleton (fn (g a) (match (random-int a a g) ((Pair x _) (eq x a)))))
  (prop swapped (fn (g a b) (eq (random-int a b g) (random-int b a g))))
  (prop small-range-vector (fn () (eq (internal.draws (fn (h) (random-int 0 9 h)) (random-from-seed 0) 5) (Cons 7 (Cons 9 (Cons 9 (Cons 7 (Cons 1 (Nil)))))))))
  (prop wide-vector (fn () (match (random-int -4611686018427387904 0 (random-from-seed 5)) ((Pair x _) (eq x -3882106184627435647)))))
  (prop swapped-vector (fn () (match (random-int 9 3 (random-from-seed 5)) ((Pair x _) (eq x 6)))))
  ; spans 2^62 - 2 and 2^62 - 1: the last one drawn below a limit, the first drawn within.
  (prop widest-vectors (fn () (if (match (random-int 0 4611686018427387902 (random-from-seed 0)) ((Pair x _) (eq x 2726381431439087027)))
    (match (random-int 0 4611686018427387903 (random-from-seed 0)) ((Pair x _) (eq x 1097491722282735498))) false)))
  ; span 2^62 - 2 with hi the largest Int: drawn below a limit (the first draw is accepted).
  (prop top-vector (fn () (match (random-int 1 4611686018427387903 (random-from-seed 0)) ((Pair x _) (eq x 2726381431439087028)))))
  ; the whole Int range: every raw draw is accepted. (random-from-seed's seed-0 says the same,
  ; but only random-int's own props run against its mutants: this one takes span = -1.)
  (prop full-range-vector (fn () (eq (internal.draws (fn (h) (random-int -4611686018427387904 4611686018427387903 h)) (random-from-seed 0) 2)
    (Cons -3770609173976601753 (Cons 1097491722282735498 (Nil)))))))
(def random-int : (-> Int Int Gen (! [exn] (Pair Int Gen))) (fn (lo hi g)
  (let ((a (min lo hi)) (b (max lo hi)))
    (let ((span (- b a)))                       ; wraps negative when b - a >= 2^62
      (if (if (<= 0 span) (< span internal.int-max) false)
          (let ((n (+ span 1))) (internal.draw-below g a n (internal.limit n)))
          (internal.draw-within g a b))))))
; 1000 draws into 4 buckets: each within ±6 sigma of 250.
(law buckets-are-even (fn (s) (match (internal.tally (random-from-seed s) 1000) ((internal.Tally a b c d _)
  (all (fn (n) (if (<= 168 n) (<= n 332) false)) (Cons a (Cons b (Cons c (Cons d (Nil))))))))))

; ---------------------------------------------------------------- floats, bools, split

(spec random-float : (-> Gen (! [exn] (Pair Float Gen)))
  (prop in-unit (fn (g) (match (random-float g) ((Pair x _) (if (<=. 0.0 x) (<. x 1.0) false)))))
  ; on the 2^-53 grid: x * 2^53 is a whole number below 2^53.
  (prop on-grid (fn (g) (match (random-float g) ((Pair x _) (let ((y (*. x 9007199254740992.0)))
    (eq (int->float (float->int y)) y))))))
  (prop vector (fn () (match (random-float (random-from-seed 0)) ((Pair x g) (if (eq x 0.5911897341980794)
    (match (random-float g) ((Pair y _) (eq y 0.11899029095837987))) false))))))
(def random-float : (-> Gen (! [exn] (Pair Float Gen))) (fn (g) (match (internal.next g) ((Pair v g2)
  (Pair (*. (int->float (shift-right-logical 10 v)) 1.1102230246251565e-16) g2)))))   ; top 53 bits × 2^-53

(spec random-bool : (-> Gen (! [exn] (Pair Bool Gen)))
  (prop vector (fn () (eq (internal.draws random-bool (random-from-seed 0) 4) (Cons true (Cons false (Cons false (Cons false (Nil))))))))
  (prop vector-1000 (fn () (let ((n (length (filter (fn (b) b) (internal.draws random-bool (random-from-seed 7) 1000))))) (eq n 468))))
  ; this seed's first state is 0, whose draw is 0: the top bit is clear.
  (prop zero-draw (fn () (match (random-bool (random-from-seed 3523014627193176565)) ((Pair b _) (not b)))))
  ; and this seed's first draw is -1: the top bit is set.
  (prop minus-one-draw (fn () (match (random-bool (random-from-seed 2848644961086802187)) ((Pair b _) b)))))
(def random-bool : (-> Gen (! [exn] (Pair Bool Gen))) (fn (g) (match (internal.next g) ((Pair v g2) (Pair (< v 0) g2)))))
; 1000 draws: the trues within ±6 sigma of 500.
(law bools-are-even (fn (s) (let ((n (length (filter (fn (b) b) (internal.draws random-bool (random-from-seed s) 1000)))))
  (if (<= 406 n) (<= n 594) false))))

(spec random-split : (-> Gen (! [exn] (Pair Gen Gen)))
  (prop halves-differ (fn (g) (match (random-split g) ((Pair l r)
    (not (eq (internal.ints l 4) (internal.ints r 4)))))))
  (prop vector (fn () (match (random-split (random-from-seed 42)) ((Pair l r)
    (if (eq (internal.ints l 2) (Cons 2961275550508151346 (Cons -2720037558160454624 (Nil))))
        (eq (internal.ints r 2) (Cons -4343290088784473352 (Cons 4300050658072484965 (Nil)))) false))))))
; The children are Gens whose states are g's next two raw outputs; they keep the one gamma
; (unlike SplitMix64's split, which also mixes a new gamma for the child).
(def random-split : (-> Gen (! [exn] (Pair Gen Gen))) (fn (g) (match (internal.next g) ((Pair a g2) (match (internal.next g2) ((Pair b _)
  (Pair (GenState a) (GenState b))))))))

; ---------------------------------------------------------------- lists

(spec random-shuffle : (forall (a) (-> (List a) Gen (! [exn] (Pair (List a) Gen))))
  (prop permutation (fn (g xs) (match (random-shuffle xs g) ((Pair ys _) (eq (sort ys) (sort xs))))))
  (prop one-draw-each (fn (g xs) (match (random-shuffle xs g) ((Pair _ h)
    (eq (- (internal.state h) (internal.state g)) (* (length xs) -3523014627193176565))))))
  (prop vector (fn () (match (random-shuffle (range 0 8) (random-from-seed 1)) ((Pair ys _)
    (eq ys (Cons 5 (Cons 1 (Cons 6 (Cons 3 (Cons 2 (Cons 4 (Cons 7 (Cons 0 (Nil)))))))))))))))
; Keys are successive raw draws: distinct (mix is a bijection), so after sorting by them every
; order is equally likely (as far as the generator is uniform), whatever order ks was built in.
(def random-shuffle : (forall (a) (-> (List a) Gen (! [exn] (Pair (List a) Gen)))) (fn (xs g)
  (match (fold (fn (acc x) (match acc ((Pair ks h) (match (internal.next h) ((Pair k h2) (Pair (Cons (Pair k x) ks) h2))))))
               (Pair (Nil) g) xs)
    ((Pair ks g2) (Pair (map (fn (p) (match p ((Pair _ x) x))) (sort-by (fn (p) (match p ((Pair k _) k))) ks)) g2)))))

(spec random-choose : (forall (a) (-> (List a) Gen (! [exn] (Pair (Option a) Gen))))
  (prop nil (fn (g) (match (random-choose (the (List Int) (Nil)) g) ((Pair o g2) (if (eq o (None)) (eq g2 g) false)))))
  (prop member (fn (g x xs) (match (random-choose (Cons x xs) g)
    ((Pair (Some y) _) (any (fn (z) (eq z y)) (Cons x xs))) ((Pair (None) _) false))))
  (prop moves-on (fn (g x xs) (match (random-choose (Cons x xs) g) ((Pair _ h) (not (eq h g))))))
  (prop vector (fn () (eq (random-choose (Cons 10 (Cons 20 (Cons 30 (Nil)))) (random-from-seed 3))
    (Pair (Some 20) (random-from-seed -3523014627193176562))))))
(def random-choose : (forall (a) (-> (List a) Gen (! [exn] (Pair (Option a) Gen)))) (fn (xs g) (match xs ((Nil) (Pair (None) g))
  ((Cons _ _) (match (random-int 0 (- (length xs) 1) g) ((Pair i g2) (Pair (nth i xs) g2)))))))
